module

public import Insertion.QuotaStep

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Positivity of the marked prices permits a direct comparison against two fixed unweighted profiles. -/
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

variable {A : Finset Point} {F H : Feed} {t a : ℝ}

theorem toll_le_scaled {o : Node} {e : MarkPrice} {m : ℝ} {f : Test}
    (he : PriceCap e m f) (g r u : Point) (Z : Finset Point) (hf : F ≤ scaled t H) :
    lineToll p A F g o r u e Z ≤ t * lineToll p A H g o r u e Z := by
  have hv (B u z) : visit p A F B u z ≤ t * visit p A H B u z := by
    apply (visit_dom p A B u z hf).trans
    unfold scaled
    simp only [visit,arrive_scale,← mul_sum,mul_left_comm (p:ℝ) t,le_refl]
  have hp : previous p A F u r ≤ t * previous p A H u r := by
    apply (previous_dom p A u r hf).trans
    simp only [scaled,previous,mul_left_comm t (p:ℝ),mul_sum,mul_ite,mul_zero,le_refl]
  rw [lineToll,lineToll,mul_add,mul_sum]
  refine add_le_add ?_ (sum_le_sum fun z _ => ?_)
  · simp only [oldToll,mul_left_comm t e.plain,mul_left_comm t (shiftFee _ _ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (shiftFee_nn _ _ _)) he.pn
  rw [toll,toll,mul_left_comm t,mul_left_comm t]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv _ _ _) (shiftFee_nn _ _ _))
    (le_min zero_le_one (ite_nonneg he.pn (he.mn z)))

theorem impulse_le_scaled (h : Zone p j) (hf : F ≤ scaled t H) (g : Point)
    (K Z : Finset Point) : impulse p A F g K Z ≤ scaled t (impulse p A H g K Z) := by
  intro i r b
  simp only [impulse,scaled]
  split
  · exact (mul_zero _).symm.le
  rw [mul_add,← mul_div_assoc]
  simp only [jointToll,branchToll,mul_sum]
  refine add_le_add (sum_le_sum fun u _ =>
    toll_le_scaled (common_frame h _ _ _) _ _ _ _ hf) (div_le_div_of_nonneg_right
      (sum_le_sum fun k _ => sum_le_sum fun u _ => ?_) (by norm_num))
  rw [forkToll,forkToll]
  split
  · exact toll_le_scaled (split_frame _ _ _ _ _) _ _ _ _ hf
  exact (mul_zero _).symm.le

theorem Charges.reduce (hc : Charges p A H a a a) (h : Zone p j) (ht : 0 ≤ t)
    (hf : F ≤ scaled t H) : Charges p A F (t*a) (t*a) (t*a) := by
  have hr (K Z B u z g i) : (p:ℝ)*arrive p A (impulse p A F g K Z) B u z i ≤
      t*((p:ℝ)*arrive p A (impulse p A H g K Z) B u z i) := by
    have hh := impulse_le_scaled (A:=A) h hf g K Z
    rw [mul_left_comm t,leg_unfold,leg_unfold]
    apply mul_le_mul_of_nonneg_left _ p.property.1
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [mul_left_comm t]
    exact mul_le_mul_of_nonneg_left (hh i u b) (res_nn _ _ _ _)
  refine ⟨fun K Z B u i => ?_,fun K Z B u z g hu hg => ?_,fun K Z u z g hg => ?_⟩
  · rw [mul_div_assoc]
    exact (hr _ _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (hc.same _ _ _ _ _) ht)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (hc.apart K Z B u z g hu hg) ht)
    simp only [visit,mul_sum]
    exact sum_le_sum fun i _ => hr _ _ _ _ _ _ _
  apply (previous_dom p A u z (impulse_le_scaled h hf g K Z)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hc.past K Z u z g hg) ht)
  simp only [scaled,previous,mul_left_comm t (p:ℝ),mul_sum,mul_ite,mul_zero,le_refl]

end C710.NoBLE.Directed.Spatial.Cut.Strip
