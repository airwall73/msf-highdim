module

public import Insertion.TollPair

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The mark at the common endpoint can be paid by the first line, removing the atom on the other line. -/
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

def straight (p : unitInterval) (x a u z : Point) :=
  T p (z-x)*T p (z-a)*X p root (u-a)

def leftOver (p : unitInterval) (a u z : Point) :=
  puncture p (z-a)*T p (u-a)*T p (u-z)

theorem leftOver_nn (p : unitInterval) (a u z : Point) : 0 ≤ leftOver p a u z :=
  mul_nonneg (mul_nonneg (puncture_nn _ _) (T_nn _ _)) (T_nn _ _)

theorem twin_mark (h : Zone p j) (o : Node) (a u z : Point) :
    pointPrice (commonLine p o a u) o.origin z ≤
      straight p o.origin a u z + restricted p o.block o.origin a * leftOver p a u z := by
  have he : commonWeight p o a u ≤ T p (a-o.origin)*X p root (u-a) :=
    mul_le_mul_of_nonneg_right (reach_T _ _ _ _) measureReal_nonneg
  have ht : T p 0 = 1 := by simp [K_delta,atom,puncture]
  by_cases hh : z = a ∨ z = o.origin
  · apply (common_cap _ _ _ _ _).trans
    apply he.trans
    apply le_trans _ (le_add_of_nonneg_right
      (mul_nonneg (res_nn _ _ _ _) (leftOver_nn _ _ _ _)))
    rcases hh with ha|ha <;> rw [ha]
    · simp [straight,ht]
    simp [straight,ht,show T p (o.origin-a) = T p (a-o.origin) by
      rw [← neg_sub a o.origin,even_T]]
  obtain ⟨ha,hz⟩ := not_or.mp hh
  rw [pointPrice,ite_eq_right hz]
  apply (min_le_right _ _).trans
  apply (min_le_right _ _).trans
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (res_nn _ _ _ _))
  · rw [straight,← neg_sub a z,even_T]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (reach_T _ _ _ _) (reach_T _ _ _ _) (res_nn _ _ _ _) (T_nn _ _))
      measureReal_nonneg
  apply ((PriceCap.twin h a u).ml z).trans_eq
  rw [leftOver,puncture,ite_eq_right (sub_ne_zero.mpr ha)]
  ring

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
