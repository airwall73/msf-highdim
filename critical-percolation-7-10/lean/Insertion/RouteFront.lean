module

public import Insertion.GapRoutes

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Entering-leg prices and the maximum column entry. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends
variable {D : PositiveKernel d}

theorem w_flip (k : Frequency d) (a b : Site d) : w k (a-b) = w k (b-a) := by
  simpa using w_neg k (b-a)

def maxEntry := (Ordinary.U + Ordinary.U) * r

theorem Lines.follow_bound (h : Lines T X D k G) (q i : Site d) :
    follow T X q i ≤ maxEntry := by
  have hu (x) : T x ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx,h.origin]
    apply ((h.first _ hx).trans (h.line _)).trans
    unfold l
    norm_num
  have hb (i) : conv T (bubble T) i ≤ Ordinary.U := by
    rw [conv_comm]
    apply (ENNReal.tsum_le_tsum fun t => mul_le_mul_right (hu (i-t)) (bubble T t)).trans
    simpa [bubble_sum h.flipT] using h.triangle 0
  have he := step_eq (T := T) (atGap i) (fun y => conv T X (y-q))
  rw [show sep (atGap i) = i by simp [sep,atGap]] at he
  unfold follow
  rw [← he]
  apply (ENNReal.tsum_le_tsum fun c =>
    mul_le_mul_right (h.pair (sep c-q)) (Blocks.second T (atGap i) c)).trans
  simp only [ENNReal.tsum_mul_right,Blocks.second,ENNReal.tsum_add,
    square_sum h.flipT,identified_sum h.flipT]
  apply mul_le_mul_left
  apply add_le_add _ (hb _)
  simpa [atGap] using mul_le_mul' (hu (i-0)) (h.triangle (i-0))

def front (T X : PositiveKernel d) (k : Frequency d) (q : Site d)
    (a : Pair d) (m : Pair d → Site d) :=
  ∑' b, first T X a b * w k (m b) * follow T X q (sep b)

def enterT (G : ℝ≥0∞) := rate * V G
def enterX (G : ℝ≥0∞) := zcap * G * maxEntry + rate * (remCap * G + V G)

theorem Lines.enterT_price (h : Lines T X D k G) (a : Pair d) (q : Site d) :
    front T X k q a (fun b => b.1-a.1) ≤ enterT G := by
  have ht (i) : lost k T (-i) = lost k T i := by
    change T (-i) * w k (-i) = T i * w k i
    rw [h.flipT,w_neg]
  have he (b : Pair d) : first T X a b * w k (b.1-a.1) = first (lost k T) X a b := by
    rw [w_flip]
    exact mul_right_comm _ _ _
  simp only [front,he,enter_gap ht]
  apply (ENNReal.tsum_le_tsum fun t => mul_le_mul_right (h.marked (sep a-t))
    (follow T X q t)).trans
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (h.follow_mass q) _

theorem Lines.enterX_price (h : Lines T X D k G) (a : Pair d) (q : Site d) :
    front T X k q a (fun b => b.2-a.2) ≤ enterX G := by
  have he (b : Pair d) : first T X a b * w k (b.2-a.2) = first T (lost k X) a b := by
    rw [w_flip]
    exact mul_assoc _ _ _
  simp only [front,he,enter_gap h.flipT]
  rw [conv_comm T]
  have hu (s) : conv (lost k X) T s ≤ D s + (remCap * G + V G) := by
    rw [← add_assoc]
    exact (h.markedX s).trans (add_le_add (h.excess s) le_rfl)
  apply (ENNReal.tsum_le_tsum fun t => mul_le_mul_right (hu (sep a-t))
    (follow T X q t)).trans
  simp only [mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right]
  rw [← mul_add]
  apply add_le_add _ (mul_le_mul_left (h.follow_mass q) _)
  change conv (follow T X q) D (sep a) ≤ _
  rw [conv_comm]
  apply (ENNReal.tsum_le_tsum fun t => mul_le_mul_right (h.follow_bound q (sep a-t)) (D t)).trans
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left h.step _

end C710.HKS.Gap
