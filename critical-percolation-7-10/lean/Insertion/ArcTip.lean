module

public import Insertion.ArcWeight

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). A nonzero gap forces a punctured arch. Average its weighted leg first, including when the other leg has zero shift. -/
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
open Filter Topology

theorem arch_tip (h : Zone p j) (hw : avgBound p j) (D : Finset Point) (g l e : Point) (hg : g ≠ 0) (he : R e ≤ 1) :
    arch p D (l+e) g ≤ 3*(slim j + (∑ w ∈ D, legs p g w) * (R l + 1)) := by
  have he' (w : Point) : R (l+e+w) ≤ 3*(R w+(R l+1)) := by
    linarith only [three_vectors l e w,he]
  have hh := sum_le_sum (s:=D) fun w _ =>
    mul_le_mul_of_nonneg_left (he' w) (legs_nn p g w)
  have hl := cheaper h hw D hg
  simp only [mul_left_comm (legs p g _) (3:ℝ),mul_add,sum_add_distrib,← sum_mul,← mul_sum] at hh
  unfold arch
  linarith only [hh,hl]

def tipCost (p : unitInterval) (j : Fin 6) (q g l : Point) :=
  3*(sides p q g l * (slim j+21/1000) +
     R l * T p l * T p (q-g-l) * gapCost p g)

theorem tip_price (h : Zone p j) (hw : avgBound p j) (D : Finset Point) (q g l e : Point) (he : R e ≤ 1) :
    sides p q g l * arch p D (l+e) g ≤ tipCost p j q g l := by
  by_cases hg : g = 0
  · subst g
    simp only [sides,tipCost,show puncture p 0 = 0 by simp [puncture],mul_zero,zero_mul,zero_add]
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (R_nn _) (T_nn _ _))
      (T_nn _ _)) (gap_nn _ _))
  apply (mul_le_mul_of_nonneg_left (arch_tip h hw D g l e hg he) (sides_nn p q g l)).trans
  have hh := mul_nonneg (T_nn p l) (T_nn p (q-g-l))
  have hn : ∑ t ∈ D, legs p g t ≤ 21/1000 := by
    apply le_trans _ (price_two_out h hg)
    exact sum_legs h.sub D g
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (puncture_nn p g)) hh
  have h₂ := mul_le_mul_of_nonneg_left (gap_sum h.sub h.hi h.ir g D) (mul_nonneg (R_nn l) hh)
  change R l * _ * ((∑ t ∈ D, legs p g t) * puncture p g) ≤ _ at h₂
  unfold tipCost sides
  linarith only [h₁,h₂]

theorem tip_sum (h : Zone p j) (G A : Finset Point) (q : Point) :
    ∑ g ∈ G, ∑ l ∈ A, tipCost p j q g l ≤
      3*(sidesCost p q * (slim j+21/1000) + fullCap j * closedPrice j) := by
  have ht (g : Point) := mul_le_mul_of_nonneg_right
    (weighted_pair h.sub h.hi h.weight A (q-g)) (gap_nn p g)
  have he := sum_le_sum (s:=G) fun g _ => ht g
  simp only [← mul_sum] at he
  simp only [tipCost,← mul_sum,sum_add_distrib,← sum_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (sum_sides h.sub G A q)
    (add_nonneg (slim_nn j) (by norm_num))) (he.trans
    (mul_le_mul_of_nonneg_left (sharp_gaps h G) (full_nn j)))) (by norm_num)

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
