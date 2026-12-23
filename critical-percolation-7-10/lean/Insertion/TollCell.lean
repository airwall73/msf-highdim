module

public import Insertion.TollKernel

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Sum the two open internal arms with the cost on the selected end only. -/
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

theorem weighed (h : Zone p j) (S : Finset Point) (x y : Point) :
    ∑ b ∈ S, puncture p (b-x)*puncture p (b-y)*R (b-x) ≤ 14/100 := by
  have ht := legs_cap h (S.map (Equiv.subRight x).toEmbedding) (y-x)
  simp only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply,legs,sub_sub_sub_cancel_right] at ht
  apply le_trans _ (ht.trans (quote_prices j).2.2.1)
  exact sum_le_sum fun b _ => by rw [← neg_sub b y,puncture_neg]

def cell (p : unitInterval) (w g s b c r z : Point) :=
  puncture p (c-r)*puncture p (c-(b+z))*sideCap p w g s b (c-r) (c-z)

theorem cell_nn (p : unitInterval) (w g s b c r z : Point) : 0 ≤ cell p w g s b c r z :=
  mul_nonneg (mul_nonneg (puncture_nn _ _) (puncture_nn _ _))
    (add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num)
      (side_pos _ _ _ _ _)) (fb_nn _ _)))

theorem cell_sum (h : Zone p j) (C : Finset Point) (w g s b r z : Point) :
    ∑ c ∈ C, cell p w g s b c r z ≤
      28/100*reduced p 2 (b-(r-z)) + 28/100*fullBubble p (b-s) := by
  let f := fun c => puncture p (c-r)*puncture p (c-(b+z))
  let L := fun c => chargeSide g w b (c-r) (c-z)
  have he (c) : cell p w g s b c r z = 28/100 * f c +
      2*(f c*L c)*fullBubble p (b-s) := by
    unfold cell sideCap f L
    ring
  have hu : ∑ c ∈ C, f c*L c ≤ 14/100 := by
    by_cases ha : g = w
    · simpa only [f,L,chargeSide,ha,ite_true] using weighed h C r (b+z)
    apply le_trans _ (weighed h C (b+z) r)
    refine sum_le_sum fun c _ => ?_
    simp only [f,L,chargeSide,ite_eq_right ha,show c-z-b=c-(b+z) by abel]
    exact le_of_eq (by ring)
  have hv : ∑ c ∈ C, f c ≤ reduced p 2 (b-(r-z)) := by
    rw [show b-(r-z) = b+z-r by abel]
    exact open_join h C r (b+z)
  simp only [he,sum_add_distrib,← sum_mul,← mul_sum]
  linarith only [hv,mul_le_mul_of_nonneg_right hu (fb_nn p (b-s))]

theorem band1 (h : Zone p j) (B C : Finset Point) (w g s r z : Point) :
    ∑ b ∈ B, ∑ c ∈ C, puncture p b * cell p w g s b c r z ≤ 116/1000 := by
  simp only [← mul_sum]
  apply (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (cell_sum h C w g s b r z) (puncture_nn p b)).trans
  simp only [mul_add,mul_left_comm (puncture p _) ((28:ℝ)/100),sum_add_distrib,← mul_sum]
  linarith only [(fold_at h.sub 2 B (r-z)).trans (small h _).2.2,exit_one h B s]

theorem band2 (h : Zone p j) (B C : Finset Point) (w g s r z : Point) :
    ∑ b ∈ B, ∑ c ∈ C, reduced p 2 b * cell p w g s b c r z ≤ 306/1000 := by
  simp only [← mul_sum]
  apply (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (cell_sum h C w g s b r z) (reduced_nn p 2 b)).trans
  simp only [mul_add,mul_left_comm (reduced p 2 _) ((28:ℝ)/100),sum_add_distrib,← mul_sum]
  linarith only [slide h B (r-z),exit_two h B s]

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
