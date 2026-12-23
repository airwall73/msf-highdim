module

public import Insertion.CostTotal
public import Insertion.CostFrame

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Move from the actual charged line to a bound in relative coordinates. -/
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

variable {A : Finset Point} {H : Feed} {k l : ℝ} (q : SpreadCost p A H k l)

theorem old_positive (p : unitInterval) (hn : 0 ≤ H) (A : Finset Point) (u r : Point) :
    0 ≤ previous p A H u r :=
  mul_nonneg p.property.1 (sum_nonneg fun i _ => sum_nonneg fun b _ =>
    ite_nonneg (hn i u b) le_rfl)

include q in
theorem old_cost (hn : 0 ≤ H) (g u r : Point) :
    oldToll p A H g u r ≤ R (u-g)*k := by
  have ht := (previous_le hn p A u r).trans ((q.any ∅ u r).trans (q.ceiling _))
  exact mul_le_mul (min_le_left _ _) ht (old_positive _ hn _ _ _) (R_nn _)

include q in
theorem frame_old (hn : 0 ≤ H) {a t u : Point} {o : Node}
    {e : MarkPrice} (he : PriceCap e (frame p o.origin a t u) (frameMark p o.origin a t u))
    (w g r : Point) :
    T p (a-w) * (e.plain * oldToll p A H g u r) ≤ stay p k w o.origin g a (t-a) (u-a) := by
  have ht := mul_le_mul he.pl (old_cost q hn g u r)
    (mul_nonneg (shiftFee_nn _ _ _) (old_positive _ hn _ _ _)) (he.pn.trans he.pl)
  apply (mul_le_mul_of_nonneg_left ht (T_nn _ _)).trans_eq
  simp only [frame,stay,costAt,show a+(t-a)=t by abel,show a+(u-a)=u by abel,sub_sub_sub_cancel_right,shiftFee,min_self,
    show T p (a-t) = T p (t-a) by rw [← neg_sub t a,even_T]]
  ring

theorem pay_extra (q : SpreadCost p A H k l) (w x g a b c v : Point) :
    T p (a-w) * (frameMark p x a (a+b) (a+c) (a+v) *
      (shiftFee g (a+c) (a+v)*q.slope (c-v))) ≤ passMark q w x g a b c v := by
  have hm : 0 ≤ T p v := T_nn _ _
  have hv : 0 ≤ T p (v-b) := T_nn _ _
  have hc : 0 ≤ T p c := T_nn _ _
  have hd : 0 ≤ T p (c-b) := T_nn _ _
  have ht : 0 ≤ T p (a-w) := T_nn _ _
  have hh : 0 ≤ T p (a+b-x) := T_nn _ _
  have hf := shiftFee_nn g (a+c) (a+v)
  have he := mul_le_mul_of_nonneg_right (q.ceiling (c-v))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm hv) hc) hd)
      (mul_nonneg (mul_nonneg ht hh) hf))
  simp only [frameMark,passMark,costAt,add_sub_cancel_left,add_sub_add_left_eq_sub,
    show a-(a+b) = -b by abel,show a-(a+v) = -v by abel,even_T,
    show T p (b-v) = T p (v-b) by rw [← neg_sub v b,even_T]]
  linarith only [he]

theorem frame_new (q : SpreadCost p A H k l) (hn : 0 ≤ H) {a t u : Point} {o : Node}
    {e : MarkPrice} (he : PriceCap e (frame p o.origin a t u) (frameMark p o.origin a t u))
    (w g z : Point) :
    T p (a-w) * (pointPrice e o.origin z * toll p A H g o.block u z) ≤
      passMark q w o.origin g a (t-a) (u-a) (z-a) := by
  have hm := he.point o.origin z (frame_entry _ _ _ _ _)
  have hp : 0 ≤ pointPrice e o.origin z := le_min zero_le_one
    (ite_nonneg he.pn (he.mn _))
  have hv := mul_le_mul hm (mul_le_mul_of_nonneg_left (q.any o.block u z) (shiftFee_nn g u z))
    (mul_nonneg (shiftFee_nn _ _ _) (visit_nn hn _ _ _ _ _)) (hp.trans hm)
  apply (mul_le_mul_of_nonneg_left hv (T_nn p (a-w))).trans
  have hh := pay_extra q w o.origin g a (t-a) (u-a) (z-a)
  simpa only [show a+(t-a)=t by abel,show a+(u-a)=u by abel,show a+(z-a)=z by abel,
    sub_sub_sub_cancel_right] using hh

theorem frame_cost (hn : 0 ≤ H) {a t u : Point} {o : Node}
    {e : MarkPrice} (he : PriceCap e (frame p o.origin a t u) (frameMark p o.origin a t u))
    (w g r : Point) (Z D : Finset Point) (ha : a ∈ D) :
    T p (a-w) * lineToll p A H g o r u e Z ≤
      fullCostRow q w o.origin g a (t-a) (u-a) (differences Z D) := by
  rw [lineToll,mul_add,mul_sum]
  refine add_le_add (frame_old q hn he w g r) ?_
  exact sum_difference Z ha (passMark_nn q _ _ _ _ _ _) (frame_new q hn he w g)

end C710.NoBLE.Directed.Spatial.Cut.Strip
