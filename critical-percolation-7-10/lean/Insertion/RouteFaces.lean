module

public import Insertion.RouteId

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Prices when one of the three free displacements vanishes. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends
variable {D : PositiveKernel d}

theorem Lines.mark_sq (h : Lines T X D k G) : (∑' i, T i * (T i * w k i)) ≤ v G := by
  apply le_trans _ h.square_cost
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases he : i = 0
  · simp [he,w_zero]
  rw [← mul_assoc,← sq]
  exact mul_le_mul_left (pow_le_pow_left' (h.first i he) _) _

theorem Lines.left_cross (h : Lines T X D k G) (a : Site d) :
    (∑' u, T u * conv T X (a+u)) ≤ triCap := by
  rw [← (Equiv.neg _).tsum_eq]
  simp only [Equiv.neg_apply,h.flipT,← sub_eq_add_neg]
  exact h.crossed a

theorem Lines.right_cross (h : Lines T X D k G) (q : Site d) :
    (∑' u, T u * conv T X (u-q)) ≤ triCap := by
  simp_rw [fun u => h.mirror u q]
  exact h.crossed q

def sidePrice (G : ℝ≥0∞) := triCap * (v G * r)
def basePrice (G : ℝ≥0∞) := triCap * (triCap * (lineCap * G))

theorem Lines.face_i (h : Lines T X D k G) (a q : Site d) :
    (∑' u, ∑' j, kernel3 T X k a q u 0 j) ≤ sidePrice G := by
  apply le_trans _ (mul_le_mul_left (h.left_cross a) _)
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun u => ?_
  apply le_trans _ (mul_le_mul_right (mul_le_mul_left h.mark_sq r) _)
  rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [kernel3,zero_add,sub_zero,h.origin,mul_one]
  apply (mul_le_mul_right (h.pair _) _).trans_eq
  ac_rfl

theorem Lines.face_j (h : Lines T X D k G) (a q : Site d) :
    (∑' u, ∑' i, kernel3 T X k a q u i 0) ≤ sidePrice G := by
  apply le_trans _ (mul_le_mul_left (h.right_cross q) _)
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun u => ?_
  apply le_trans _ (mul_le_mul_right (mul_le_mul_left h.mark_sq r) _)
  rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [kernel3,add_zero,zero_add,h.origin,mul_one]
  apply (mul_le_mul_left (mul_le_mul_right (h.pair _) _) _).trans_eq
  ac_rfl

theorem Lines.face_u (h : Lines T X D k G) (a q : Site d) :
    (∑' i, ∑' j, kernel3 T X k a q 0 i j) ≤ basePrice G := by
  apply le_trans _ (mul_le_mul_left (h.crossed a) _)
  rw [conv,← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun i => ?_
  apply le_trans _ (mul_le_mul_right (mul_le_mul_left (h.right_cross q) _) _)
  rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  have hw : T (i+j) * w k (i+j) ≤ lineCap * G := (h.dom _).trans (h.bound _)
  simp only [kernel3,h.origin,one_mul,add_zero]
  apply (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right hw _) _) _).trans_eq
  ac_rfl

end C710.HKS.Gap
