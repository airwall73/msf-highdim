module

public import Insertion.StripTen

@[expose] public section


/-! M14 (1558–1569). At the nearest shell close the longer arm by
one edge. Its first direction differs from the prescribed endpoint. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

theorem close_dir {f : Test} (hf : 0 ≤ f) (p : unitInterval) (n : ℕ) :
    ∑ i, ∑ a ∈ univ.erase i, (p:ℝ)*piece p n i f (edge a) ≤
      (p:ℝ)^(n+3)*nb (n+3) f 0 := by
  have he (s : Finset Point) (y : Point) : ∑ x ∈ s, atom x * f (x+y) ≤ f y :=
    fold_atom hf s y
  have ht := joined atom_nn hf he shell 0 (n+1)
  rw [cross_swap,zero_add,show n+1+2 = n+3 from rfl] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (pow_nonneg p.property.1 _))
  rw [shell,sum_image edge_inj.injOn]
  simp only [cross,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ)]
  refine sum_le_sum fun i _ => ?_
  have hk (a : Dir) : run 1 (rev i) atom (edge a) = if a = i then 0 else 1 := by
    simp only [run,twice]
    by_cases ha : a = i
    · subst a
      rw [ite_eq_left rfl]
      exact sum_eq_zero fun k hk => by simp [atom,sub_eq_zero,edge_inj.eq_iff,
        Ne.symm (mem_erase.mp hk).1]
    rw [ite_eq_right ha,sum_eq_single_of_mem a (mem_erase.mpr ⟨ha,mem_univ _⟩)
      (fun k _ h => by simp [atom,sub_eq_zero,edge_inj.eq_iff,Ne.symm h])]
    simp [atom]
  simp only [hk]
  rw [← sum_erase_add univ _ (mem_univ i)]
  simp only [ite_true,mul_zero,add_zero]
  refine le_of_eq (sum_congr rfl fun a ha => ?_)
  rw [ite_eq_right (mem_erase.mp ha).1,mul_one,piece,show n+3 = n+2+1 from rfl,pow_succ']
  ring

def loopCap (j : Fin 6) : ℝ :=
  let z := Numeric.endpoint j
  360*z^4 + 30600*z^6 + 3539160*z^8 + z^10*atTen j

theorem closed_sum (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hb : (p:ℝ) ≤ 1/2) :
    ∑ i, ∑ a ∈ univ.erase i, (p:ℝ)*roll p 7 i (edge a) ≤ loopCap j := by
  simp only [roll,mul_add,sum_add_distrib,mul_sum]
  have hs : (∑ i, ∑ a ∈ univ.erase i, ∑ n ∈ range 7, (p:ℝ)*piece p n i atom (edge a)) ≤
      ∑ n ∈ range 7, (p:ℝ)^(n+3)*nb (n+3) atom 0 := by
    simp_rw [sum_comm (t:=range 7)]
    exact sum_le_sum fun n _ => close_dir atom_nn _ _
  apply (add_le_add hs (close_dir (T_nn p) _ _)).trans
  obtain ⟨_,h4,h5,h6,h7,h8,h9⟩ := returns
  have h3 : nb 3 atom 0 = 0 := by
    rw [nb3,show atom = coeff 0 0 from funext fun x => (Triangle.delta x).symm]
    norm_num [walk_coeff (by decide : 0 ≤ 4),ReturnCertificate.odd_rate 1 (by decide),
      ReturnCertificate.odd_rate 3 (by decide)]
  simp only [sum_range_succ,range_zero,sum_empty,Nat.reduceAdd,h3,h4,h5,h6,h7,h8,h9,mul_zero,
    add_zero,zero_add]
  have hv (n : ℕ) := pow_le_pow_left₀ p.property.1 hu n
  unfold loopCap
  apply add_le_add
  · linarith only [hv 4,hv 6,hv 8]
  exact mul_le_mul (hv 10) (ten hp h hu hf hb).1 (nb_nn (T_nn p) _ _) (pow_nonneg
    (p.property.1.trans hu) _)
end C710.NoBLE.Directed.Spatial.Cut.Strip
