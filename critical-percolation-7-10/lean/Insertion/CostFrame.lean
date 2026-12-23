module

public import Insertion.CostMark

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Use a common bound for both ways of meeting the two marks. -/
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

def frame (p : unitInterval) (x a t u : Point) :=
  T p (t-x)*(T p (a-t)*T p (u-a)*T p (u-t))

def frameMark (p : unitInterval) (x a t u z : Point) :=
  T p (z-x)*T p (t-z)*(T p (a-t)*T p (u-a)*T p (u-t)) +
  T p (t-x)*((T p (z-t)*T p (a-z)*T p (u-a)+T p (a-t)*(T p (z-a)*T p (u-z)))*T p (u-t) +
    (T p (a-t)*T p (u-a))*(T p (z-t)*T p (u-z)))

theorem frame_entry (p : unitInterval) (x a t u : Point) :
    frame p x a t u ≤ frameMark p x a t u x := by
  simp only [frame,frameMark,sub_self,show T p 0 = 1 by simp [K_delta,atom,puncture],one_mul]
  apply le_add_of_nonneg_right
  have hf : ∀ y, 0 ≤ T p y := T_nn p
  repeat' first | apply mul_nonneg | apply add_nonneg | exact hf _

theorem split_frame (p : unitInterval) (q : Node) (a t u : Point) :
    PriceCap (splitLine p q u a t) (frame p q.origin a t u)
      (frameMark p q.origin a t u) :=
  (PriceCap.single p q.block q.origin t).join
    (((PriceCap.single p q.block t a).join (PriceCap.single p q.block a u)).join
      (PriceCap.single p q.block t u))

theorem common_frame (h : Zone p j) (q : Node) (a u : Point) :
    PriceCap (commonLine p q a u) (frame p q.origin a a u)
      (frameMark p q.origin a a u) := by
  have he := (PriceCap.single p q.block q.origin a).join (PriceCap.twin h a u)
  refine ⟨he.pn,he.mn,he.pl.trans_eq ?_,fun z => (he.ml z).trans ?_⟩
  · simp [frame,show T p 0 = 1 by simp [K_delta,atom,puncture]]
  simp only [frameMark,sub_self,show T p 0 = 1 by simp [K_delta,atom,puncture],one_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (T_nn _ _))
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (T_nn _ _)
    (mul_nonneg (T_nn _ _) (T_nn _ _))))
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (mul_nonneg (mul_nonneg (T_nn _ _) (T_nn _ _)) (T_nn _ _))) (T_nn _ _)

end C710.NoBLE.Directed.Spatial.Cut.Strip
