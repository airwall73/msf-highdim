module

public import Insertion.CutDebit

@[expose] public section


/-! M23L (1584). The denominator at conversion order zero. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

open Plaquette

theorem point_inverse (f : K) (p : unitInterval) (i : Dir) (x : Point) :
    (f.prod (inverse p sourceVector i)).fn x =
      (1-mu p^2)⁻¹*(f.fn (x-edge (rev i))-mu p*f.fn x) := by
  change (∑' y, f.fn y * (inverse p sourceVector i).fn (x-y)) = _
  have H (y) : f.fn y * (inverse p sourceVector i).fn (x-y) =
      (1-mu p^2)⁻¹ * ((if y = x-edge (rev i) then f.fn (x-edge (rev i)) else 0) -
        mu p * (if y = x then f.fn x else 0)) := by
    have hi : x - y - edge (rev i) = 0 ↔ y = x-edge (rev i) := by
      constructor <;> intro h <;> linear_combination (norm:=abel) -h
    simp only [inverse,sourceVector,K.scale,K.sub,K.delta,K.push,atom,hi,
      show x-y = 0 ↔ y = x by rw [sub_eq_zero,eq_comm]]
    split_ifs <;> grind
  rw [tsum_congr H,tsum_mul_left,((hasSum_ite_eq _ _).sub ((hasSum_ite_eq _ _).mul_left (mu p))).tsum_eq]

theorem edge_atoms (x : Point) :
    (∑ i, atom 1 (x-edge (rev i))) = 20 * stepKernel nnSteps x := by
  let r : Equiv.Perm Dir := ⟨rev,rev,twice,twice⟩
  have he := Equiv.sum_comp r (fun i => atom 1 (x-edge i))
  change (∑ i, atom 1 (x-edge (rev i))) = ∑ i, atom 1 (x-edge i) at he
  rw [he]
  have hd : degree nnSteps = 20 := by rw [nnSteps,degree_eq_count,radius_one_count]
  by_cases hx : x ∈ nnSteps
  · rw [stepKernel,Set.indicator_of_mem hx,hd]
    obtain ⟨a,rfl⟩ := Motion.edge_range hx
    norm_num [atom,sub_eq_zero,edge_inj.eq_iff]
  have hn (i : Dir) : x ≠ edge i := by rintro rfl; exact hx (edge_mem i)
  simp [stepKernel,hx,atom,sub_eq_zero,hn]

variable (z : Bounds p (actual hp) (3/500))

theorem den_zero (x : Point) (hx : x ≠ 0) :
    correction (V z) (linear p) 0 x = (1-mu p^2)⁻¹ *
      (mu p * (∑ i, (psiP z i).fn x) + ∑ i, -(psiP z i).fn (x-edge (rev i))) := by
  have he (i : Dir) (y : Point) :
      (lead p z.full i).fn y = mu p * atom 1 y + (psiP z i).fn y := by
    simp only [lead,psiP,K.scale,K.add,K.delta,mul_add]
  simp only [correction,V,linear,denominator,ite_true,K.sub,K.delta,output,
    Function.iterate_zero_apply,tensor,K.collect,point_inverse,he,← mul_sum,sum_sub_distrib,
    sum_add_distrib,sum_neg_distrib]
  rw [edge_atoms]
  simp only [atom,ite_eq_right hx,sum_const_zero]
  ring

def mainDen (a b : Figures) (p : unitInterval) :=
  (1-mu p^2)⁻¹*(mu p * (20*((p:ℝ)*a.X')) + ((p:ℝ)*(20*(b.X'+b.X)) - 69/10^4))

theorem den_cost (h : Window p) (s : Finset Point) {a b : Figures} {full : Bool}
    {f g : K} (hc : Charge f a.X a.X') (hd : Charge g b.X b.X')
    (hu : ∀ i x, cost full ((psiP z i).fn x) ≤ (p:ℝ)*f.fn x)
    (hl : ∀ i x, max 0 (cost full (-(psiP z i).fn x)) + used hp i x ≤ (p:ℝ)*g.fn x) :
    ∑ x ∈ s, cost full (correction (V z) (linear p) 0 x) * euclidean x^2 ≤ mainDen a b p := by
  let r := fun i x => max 0 (cost full (-(psiP z i).fn x))
  have hs := shifted_price hd h r (fun _ _ => le_max_left _ _) hl s
  have ht : (∑ x ∈ s, (∑ i, cost full ((psiP z i).fn x)) * euclidean x^2) ≤ 20*((p:ℝ)*a.X') := by
    simp only [sum_mul]
    rw [sum_comm]
    have H (i : Dir) : (∑ x ∈ s, cost full ((psiP z i).fn x)*euclidean x^2) ≤ (p:ℝ)*a.X' := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (hc.trace s) p.property.1)
      rw [mul_sum]
      exact sum_le_sum fun x _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((hu i x).trans
          (mul_le_mul_of_nonneg_left (le_abs_self _) p.property.1)) (sq_nonneg _)
    exact (sum_le_sum (s:=univ) fun i _ => H i).trans_eq (by norm_num [Dir])
  have hm := (mu_range hp).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht hm) hs) (vpos hp).le)
  rw [mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc,← add_mul,← mul_assoc]
  by_cases hx : x = 0
  · simp [hx,euclidean]
  rw [den_zero z x hx,cost_mul _ (vpos hp).le]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (vpos hp).le
  apply (cost_add _ _ _).trans
  rw [cost_mul _ hm]
  exact add_le_add (mul_le_mul_of_nonneg_left (cost_sum _ _) hm)
    ((cost_sum _ _).trans (sum_le_sum fun i _ => le_max_right _ _))

theorem den_zero_abs (t : FiveTests hp j) (h : Window p) (s : Finset Point) :
    ∑ x ∈ s, |correction (V z) (linear p) 0 x| * euclidean x^2 ≤
      mainDen (figures j) (figures j) p := by
  apply den_cost z h s (full:=true) (root_abs t) (root_abs t)
  · exact fun i x => (le_add_of_nonneg_right (show 0 ≤ used hp i x by
      unfold used; split; exact le_rfl; exact offset_nn _ _ _)).trans (psi_abs t z (h.mu hp).1 i x)
  intro i x
  simp only [cost,ite_true,abs_neg,max_eq_right (abs_nonneg ((psiP z i).fn x))]
  exact psi_abs t z (h.mu hp).1 i x

theorem den_zero_signed (t : FiveTests hp j) (h : Window p) (s : Finset Point) :
    ∑ x ∈ s, correction (V z) (linear p) 0 x * euclidean x^2 ≤
      mainDen (sideCost j true) (sideCost j false) p := by
  apply den_cost z h s (full:=false) (root_charge t true) (root_charge t false)
  · exact fun i x => (psi_sides z t (h.mu hp).1 i x).1
  intro i x
  change max 0 (-(psiP z i).fn x) + _ ≤ (p:ℝ)*odd hp x
  rw [← max_add_add_right]
  apply max_le
  · rw [zero_add]
    have hh : |(rootF hp 1).fn x| ≤ odd hp x := by
      apply le_trans _ ((part_sum t.root.sample.mass x false).le_tsum 1
        (fun _ _ => (parity_nn (abs_nonneg _) _ _).1))
      simp [parity,rootF]
    apply le_trans _ (mul_le_mul_of_nonneg_left hh p.property.1)
    unfold used; split; exact mul_nonneg p.property.1 (abs_nonneg _)
    exact min_le_left _ _
  linarith only [(psi_sides z t (h.mu hp).1 i x).2]

end C710.NoBLE.Directed.Spatial.Cut
