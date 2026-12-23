module

public import Insertion.TollSplit

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Pay once for the old site, then once per vertex of the triangle. A mark on the incoming bond endpoint can stay in the first line. -/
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

theorem cover_line (hn : 0 ≤ H) {a t u : Point} {o : Node}
    (ht : u ≠ a ∧ t ≠ a ∧ t ≠ u) (w g r : Point) (Z D : Finset Point) (ha : a ∈ D) :
    T p (a-w) * lineToll p A H g o r u (splitLine p o u a t) Z ≤
      ticket q w o.origin g a (t-a) (u-a) (differences Z D) := by
  let e := splitLine p o u a t
  let f := fun z => T p (a-w) * (pointPrice e o.origin z * toll p A H g o.block u z)
  let m := fixed p k w o.origin g a (t-a) (u-a)
  let F := marked q w o.origin g a (t-a) (u-a)
  have hm : 0 ≤ m := fixed_nn q.k0 _ _ _ _ _ _ _
  have he := split_frame p o a t u
  have hu : T p (a-w) * (e.plain * oldToll p A H g u r) ≤ m :=
    (frame_old q hn he w g r).trans_eq (fixed_eq ht _ _ _ _ _).symm
  have hf (z) : f z ≤ m := by
    have hv : pointPrice e o.origin z ≤ frame p o.origin a t u := by
      apply (min_le_right _ _).trans
      split
      · exact he.pl
      exact (min_le_left _ _).trans he.pl
    have hq : toll p A H g o.block u z ≤ R (u-g)*k :=
      mul_le_mul (min_le_left _ _) ((q.any _ _ _).trans (q.ceiling _))
        (visit_nn hn _ _ _ _ _) (R_nn _)
    apply le_trans _ (fixed_eq ht p k w o.origin g).ge
    apply (mul_le_mul_of_nonneg_left (mul_le_mul hv hq
      (mul_nonneg (shiftFee_nn _ _ _) (visit_nn hn _ _ _ _ _)) (he.pn.trans he.pl)) (T_nn _ _)).trans_eq
    simp only [frame,stay,costAt,show a+(t-a)=t by abel,show a+(u-a)=u by abel,
      sub_sub_sub_cancel_right,shiftFee,min_self,show T p (a-t) = T p (t-a) by
        rw [← neg_sub t a,even_T]]
    ring
  have hE := mark_erase (Z:=Z) hm hf a
  have hF := mark_erase (Z:=Z.erase a) hm hf t
  have hG := mark_erase (Z:=(Z.erase a).erase t) hm hf u
  have hc : ∑ z ∈ ((Z.erase a).erase t).erase u, f z ≤ ∑ v ∈ differences Z D, F v := by
    apply le_trans _ (sum_difference Z ha (F:=fun z => F (z-a))
      (marked_nn q w o.origin g a (t-a) (u-a)) (fun _ => le_rfl))
    have hs := (erase_subset u ((Z.erase a).erase t)).trans
      ((erase_subset t (Z.erase a)).trans (erase_subset a Z))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs fun z _ _ =>
      marked_nn q w o.origin g a (t-a) (u-a) (z-a))
    refine sum_le_sum fun z hz => ?_
    simp only [mem_erase] at hz
    exact (frame_new q hn he w g z).trans_eq (marked_eq q ht w o.origin g
      hz.2.2.1 hz.2.1 hz.1).symm
  rw [lineToll,mul_add,mul_sum]
  change T p (a-w) * (e.plain * oldToll p A H g u r) + ∑ z ∈ Z, f z ≤
    4*m + ∑ v ∈ differences Z D, F v
  linarith only [hu,hE,hF,hG,hc]

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
