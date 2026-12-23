module

public import Insertion.CostExterior

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). An integrated upper bound for a triangle with one shifted edge. -/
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

def bandCell (p : unitInterval) (s b c r z : Point) :=
  T p (c-r)*T p (c-(b+z))*swapCap p s b (c-r) (c-z)

theorem sc_nn (p : unitInterval) (s b r z : Point) : 0 ≤ swapCap p s b r z :=
  add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num)
    (add_nonneg (R_nn _) (R_nn _))) (fb_nn _ _))

theorem bandCell_nn (p : unitInterval) (s b c r z : Point) : 0 ≤ bandCell p s b c r z :=
  mul_nonneg (mul_nonneg (T_nn _ _) (T_nn _ _)) (sc_nn _ _ _ _ _)

theorem bandCell_sum (h : Zone p j) (C : Finset Point) (s b r z : Point) :
    ∑ c ∈ C, bandCell p s b c r z ≤
      9*fullBubble p (b-(r-z)) + 6*fullBubble p (b-s) := by
  let f := fun c => T p (c-r)*T p (c-(b+z))
  have he (c) : bandCell p s b c r z = 9 * f c +
      3*(f c*R (c-r)+f c*R (c-(b+z)))*fullBubble p (b-s) := by
    unfold bandCell swapCap f
    rw [show c-z-b=c-(b+z) by abel]
    ring
  have hx := weighted_join h C r (b+z)
  have hy : ∑ c ∈ C, f c*R (c-(b+z)) ≤ 1 := by
    apply le_trans _ (weighted_join h C (b+z) r)
    exact sum_le_sum fun c _ => le_of_eq (by dsimp [f]; ring)
  have hu : ∑ c ∈ C, f c*R (c-r) ≤ 1 := hx
  have hv : ∑ c ∈ C, f c ≤ fullBubble p (b-(r-z)) := by
    rw [show b-(r-z) = b+z-r by abel]
    exact fb_pair h C r (b+z)
  simp only [he,sum_add_distrib,← sum_mul,← mul_sum]
  linarith only [hv,mul_le_mul_of_nonneg_right (add_le_add hu hy) (fb_nn p (b-s))]

theorem band_full (h : Zone p j) (B C : Finset Point) (s r z : Point) :
    ∑ b ∈ B, ∑ c ∈ C, fullBubble p b * bandCell p s b c r z ≤ 60 := by
  simp only [← mul_sum]
  apply (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (bandCell_sum h C s b r z) (fb_nn p b)).trans
  have hu := fb_join h B 0 (r-z)
  have hv := fb_join h B 0 s
  simp only [sub_zero,mul_add,mul_left_comm (fullBubble p _) (9:ℝ),
    mul_left_comm (fullBubble p _) (6:ℝ),sum_add_distrib,← mul_sum] at hu hv ⊢
  linarith only [hu,hv]

theorem band_short (h : Zone p j) (B C : Finset Point) (s r z : Point) :
    ∑ b ∈ B, ∑ c ∈ C, T p b * bandCell p s b c r z ≤ 60 := by
  apply le_trans _ (band_full h B C s r z)
  exact sum_le_sum fun b _ => sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_right (fb_large p b) (bandCell_nn _ _ _ _ _ _)

end C710.NoBLE.Directed.Spatial.Cut.Strip
