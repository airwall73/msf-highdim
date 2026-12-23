module

public import Insertion.TollBridge

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Sum marks on the second arm after fixing the gap to the attachment. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

namespace Toll
variable {A : Finset Point} {H : Feed} {k l : ℝ}
variable (q : SpreadCost p A H k l)

def detour (g a u z : Point) :=
  puncture p (z-a) * T p (u-a) * T p (u-z) * (R (z-g) * q.slope (u-z))

def branchPrice (k l : ℝ) (g a : Point) :=
  (k+l) * (2*(91/1000)*R (a-g) + 2*(14/100))

theorem detour_total (h : Zone p j) (Z : Finset Point) (g a : Point) :
    ∑ u ∈ A, ∑ z ∈ Z, detour q g a u z ≤ branchPrice k l g a := by
  let D := differences A Z
  let f := fun z y => T p (z-(a-y)) * puncture p (z-a) * R (z-g) * (T p y*q.slope y)
  have hf (z y) : 0 ≤ f z y := mul_nonneg
    (mul_nonneg (mul_nonneg (T_nn _ _) (puncture_nn _ _)) (R_nn _))
    (mul_nonneg (T_nn _ _) (q.pos _))
  have hh (y : Point) :
      ∑ z ∈ Z, f z y ≤ (T p y*q.slope y) * (2*(91/1000)*R (a-g)+2*(14/100)) := by
    let L := fun z => T p (z-(a-y))*puncture p (z-a)
    have hl (z) : 0 ≤ L z := mul_nonneg (T_nn _ _) (puncture_nn _ _)
    rw [mul_comm]
    simp only [f,← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (T_nn _ _) (q.pos _))
    have he (z) : R (z-g) ≤ 2*(R (z-a)+R (a-g)) := by
      simpa only [sub_add_sub_cancel] using R_twice (z-a) (a-g)
    apply (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (he z) (hl z)).trans
    simp only [L,mul_left_comm (T _ _ * puncture _ _) (2:ℝ),← mul_sum,mul_add,
      sum_add_distrib,← sum_mul]
    linarith only [mixed_trace h Z (a-y) a,
      mul_le_mul_of_nonneg_right (mixed h Z (a-y) a) (R_nn (a-g))]
  have hs := sum_le_sum (s:=D) fun y _ => hh y
  rw [← sum_mul,sum_comm] at hs
  rw [sum_comm]
  apply le_trans _ (hs.trans (mul_le_mul_of_nonneg_right (q.overlap D)
    (add_nonneg (mul_nonneg (by norm_num) (R_nn _)) (by norm_num))))
  refine sum_le_sum fun z hz => sum_difference A hz (hf z) ?_
  intro u
  unfold detour f
  rw [show z-(a-(u-z)) = u-a by abel]
  exact le_of_eq (by ring)

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
