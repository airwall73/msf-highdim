module

public import Insertion.ArcWeight

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). At an intermediate mark reflect the two possible shorter displacements together. Treat the unpunctured endpoint as a separate atom. -/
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

namespace Arc
open Toll

def crossing (p : unitInterval) (g a y z : Point) :=
  puncture p (z-a) * T p (z-(a-y)) * shiftFee g (z+y) z

theorem crossing_nn (p : unitInterval) (g a y z : Point) : 0 ≤ crossing p g a y z :=
  mul_nonneg (mul_nonneg (puncture_nn _ _) (T_nn _ _)) (shiftFee_nn _ _ _)

theorem reflect_fee (g a y z : Point) :
    shiftFee g (z+y) z + shiftFee g (a+a-y-z+y) (a+a-y-z) ≤
      (R (z-a) + R (a-g)) + (R (a+a-y-z-a) + R (a-g)) := by
  let w := a+a-y-z
  have hh (x) : R (x-g) + R (a+a-x-g) = 2*(R (x-a)+R (a-g)) := by
    have ht := parallelogram (x-a) (a-g)
    rw [show x-a+(a-g)=x-g by abel,show -(x-a)+(a-g)=a+a-x-g by abel] at ht
    exact ht
  have hl (u v) : 2*shiftFee g u v ≤ R (u-g)+R (v-g) := by
    unfold shiftFee
    linarith only [min_le_left (R (u-g)) (R (v-g)),min_le_right (R (u-g)) (R (v-g))]
  have hx := hh z
  rw [show a+a-z-g = w+y-g by unfold w; abel] at hx
  have hy := hh w
  rw [show a+a-w-g = z+y-g by unfold w; abel] at hy
  change shiftFee g (z+y) z + shiftFee g (w+y) w ≤ _ + (R (w-a)+_)
  linarith only [hl (z+y) z,hl (w+y) w,hx,hy]

def budget (j : Fin 6) (g a y : Point) :=
  (if y = 0 then fullCap j else slim j) + 91/1000*R (a-g)

theorem cross_sum (h : Zone p j) (ha : avgBound p j) (Z : Finset Point) (g a y : Point) :
    ∑ z ∈ Z, crossing p g a y z ≤ budget j g a y := by
  let f := fun z => puncture p (z-a) * puncture p (z-(a-y))
  have hf (z) : 0 ≤ f z := mul_nonneg (puncture_nn _ _) (puncture_nn _ _)
  let L := fun z => f z * shiftFee g (z+y) z
  let G := fun z => f z * (R (z-a)+R (a-g))
  have hs : ∑ z ∈ Z, L z ≤ ∑ z ∈ mirror Z (a+a-y), G z := by
    refine reflect_bound _ _ _ _ (fun z => mul_nonneg (hf _) (shiftFee_nn _ _ _)) fun z => ?_
    have he : f (a+a-y-z) = f z := by
      unfold f
      rw [show a+a-y-z-a= -(z-(a-y)) by abel,show a+a-y-z-(a-y)= -(z-a) by abel,
        puncture_neg,puncture_neg,mul_comm]
    unfold G L
    rw [he,← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (reflect_fee _ _ _ _) (hf _)
  let M := mirror Z (a+a-y)
  have hu : ∑ z ∈ M, f z * R (z-a) ≤ if y = 0 then fullCap j else slim j := by
    split
    · exact Local.weighed h M a (a-y)
    next hy => exact shifted h ha M a (a-y) (by simpa using hy)
  have hv : ∑ z ∈ M, f z ≤ reduced p 2 (-y) := by
    simpa only [show a-y-a= -y by abel] using open_join h M a (a-y)
  let F := fun z => puncture p (z-a) * R (a-g)
  have hc (z) : crossing p g a y z ≤ L z + F z * atom (z-(a-y)) := by
    rw [crossing,K_delta]
    by_cases hz : z = a-y
    · have he : z+y = a := by rw [hz]; abel
      unfold L F f
      rw [he]
      have hw := mul_le_mul_of_nonneg_left (show shiftFee g a z ≤ R (a-g) from min_le_left _ _)
        (puncture_nn p (z-a))
      rw [show atom (z-(a-y)) = 1 by simp [atom,hz]]
      linarith only [hw]
    simp [atom,sub_ne_zero.mpr hz,L,F,f]
  have ht := trace_atom (f:=F) (fun _ => mul_nonneg (puncture_nn _ _) (R_nn _)) Z (a-y)
  have he : F (a-y) = puncture p (-y)*R (a-g) := by unfold F; rw [show a-y-a= -y by abel]
  rw [he] at ht
  have hx : puncture p (-y) + reduced p 2 (-y) ≤ 91/1000 := by
    by_cases hy : -y = 0
    · rw [hy,show puncture p 0 = 0 by simp [puncture]]
      linarith only [bubble_zero h]
    linarith only [(small h (-y)).1,price_two_out h hy]
  apply (sum_le_sum fun z _ => hc z).trans
  rw [sum_add_distrib]
  change _ ≤ ∑ z ∈ M, G z at hs
  simp only [G,mul_add,sum_add_distrib,← sum_mul] at hs
  unfold budget
  linarith only [hs,ht,hu,mul_le_mul_of_nonneg_right hv (R_nn (a-g)),
    mul_le_mul_of_nonneg_right hx (R_nn (a-g))]

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
