module

public import Insertion.StripBond
public import Insertion.StripJoin

@[expose] public section


/-! C02, PEEL (1058–1069 and 1091–1108). The terms before a
cutoff count exact stops. At the cutoff the connection continues
without the deleted-edge constraint. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

def atom (x : Point) : ℝ := if x = 0 then 1 else 0
abbrev T (p : unitInterval) := tau nnSteps p

theorem atom_nn : 0 ≤ atom := by intro x; simp [atom]; split <;> norm_num
theorem T_nn (p : unitInterval) : 0 ≤ T p := fun _ => measureReal_nonneg
theorem cost_nn (p : unitInterval) (F G : Witness.Family) : 0 ≤ cost p F G := measureReal_nonneg
theorem hit_nn (p : unitInterval) (F : Witness.Family) : 0 ≤ hit p F := measureReal_nonneg

theorem short_step (hp : (p:ℝ) ≤ 1/2) (a : Point) (i : Dir) (x : Point) (F : Witness.Family) :
    cost p (leg a i x) F ≤ atom (x-a)*hit p F +
      (p:ℝ)*∑ k ∈ univ.erase (rev i), cost p (leg (a+edge k) k x) F := by
  by_cases h : a = x
  · subst a
    rw [sub_self,show atom 0 = 1 by simp [atom],one_mul]
    apply le_add_of_le_of_nonneg _ (mul_nonneg p.property.1 (sum_nonneg fun _ _ => cost_nn _ _ _))
    refine measureReal_mono ?_
    intro w hw
    obtain ⟨_,_,b,hb,_,_,ht⟩ := joined_mem.mp hw
    exact ⟨b,hb,fun _ h => ⟨ht h,Set.mem_univ _⟩⟩
  exact le_add_of_nonneg_of_le (mul_nonneg (atom_nn _) (hit_nn _ _)) (advance hp h i F)

def partialSum (p : unitInterval) (i : Dir) (n : ℕ) (x : Point) :=
  (∑ k ∈ range n, (p:ℝ)^k * run k i atom x) + (p:ℝ)^n * run n i (T p) x

theorem expand_succ (p : unitInterval) (n : ℕ) (i : Dir) (x : Point) :
    partialSum p i (n+1) x =
      atom x + (p:ℝ)*∑ k ∈ univ.erase (rev i), partialSum p k n (x-edge k) := by
  unfold partialSum
  rw [sum_range_succ',sum_add_distrib (s:=univ.erase (rev i)),sum_comm (s:=univ.erase (rev i))]
  simp only [pow_succ,run,pow_zero,one_mul,← mul_sum]
  rw [mul_add,mul_sum (s:=range n)]
  simp only [mul_assoc,mul_left_comm (p:ℝ)]
  ring

theorem expand (hp : (p:ℝ) ≤ 1/2) (F : Witness.Family) (n : ℕ) (i : Dir) (a x : Point) :
    cost p (leg a i x) F ≤ partialSum p i n (x-a)*hit p F := by
  induction n generalizing i a with
  | zero =>
    simp only [partialSum,range_zero,sum_empty,pow_zero,run,one_mul,zero_add]
    exact (bk hp _ _).trans (mul_le_mul_of_nonneg_right (leg_le p a i x) (hit_nn _ _))
  | succ n ih =>
    rw [expand_succ,add_mul,mul_assoc,sum_mul]
    apply (short_step hp a i x F).trans
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) p.property.1)
    rw [← sub_add_eq_sub_sub]
    exact ih _ _

theorem single (hp : (p:ℝ) ≤ 1/2) (n : ℕ) (i : Dir) (a x : Point) :
    hit p (leg a i x) ≤ partialSum p i n (x-a) := by
  let F : Witness.Family := {∅}
  have hh : hit p F = 1 := by
    have he : occurs F = Set.univ := Set.eq_univ_of_forall fun _ => ⟨∅,rfl,by simp⟩
    rw [hit,he,probReal_univ]
  have hm : hit p (leg a i x) ≤ cost p (leg a i x) F := by
    refine measureReal_mono ?_
    rintro w ⟨b,hb,ht⟩
    exact joined_mem.mpr ⟨b,hb,∅,rfl,by simp,fun _ h => (ht h).1,by simp⟩
  simpa only [hh,mul_one] using hm.trans (expand hp F n i a x)

end C710.NoBLE.Directed.Spatial.Cut.Strip
