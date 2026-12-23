module

public import Insertion.TollPath
public import Insertion.TollTwin
public import Insertion.TollLoop

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Separate the two contributions of a mark using the smaller of the two displacements. -/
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

theorem common_mark (h : Zone p j) (hn : 0 ≤ H) (o : Node) (w g a u z : Point) :
    T p (a-w)*(pointPrice (commonLine p o a u) o.origin z * toll p A H g o.block u z) ≤
      path q w o.origin g a (u-a) (z-a) +
      (T p (a-w)*restricted p o.block o.origin a) * detour q g a u z := by
  have hd := mul_le_mul_of_nonneg_left (q.any o.block u z) (shiftFee_nn g u z)
  have hs : 0 ≤ straight p o.origin a u z :=
    mul_nonneg (mul_nonneg (T_nn _ _) (T_nn _ _)) measureReal_nonneg
  have hx : 0 ≤ restricted p o.block o.origin a * leftOver p a u z :=
    mul_nonneg (res_nn _ _ _ _) (leftOver_nn _ _ _ _)
  have ht := mul_le_mul (twin_mark h o a u z) hd
    (mul_nonneg (shiftFee_nn _ _ _) (visit_nn hn _ _ _ _ _)) (add_nonneg hs hx)
  apply (mul_le_mul_of_nonneg_left ht (T_nn p (a-w))).trans
  rw [add_mul,mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [straight,path,costAt,show a+(z-a)=z by abel,show a+(u-a)=u by abel,
      sub_sub_sub_cancel_right]
    ring
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show shiftFee g u z ≤ R (z-g) from min_le_right _ _) (q.pos (u-z))) hx) (T_nn _ _)).trans_eq
  unfold detour leftOver
  ring

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
