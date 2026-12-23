module

public import Insertion.GapRoutes

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Cauchy–Schwarz for positive kernels without finiteness conditions. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

theorem le_square {x y : ℝ≥0∞} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  rw [← ENNReal.rpow_two,← ENNReal.rpow_two] at h
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp h

theorem gap_am {x a b : ℝ≥0∞} (h : x^2 ≤ a*b) : 2*x ≤ a+b := by
  apply le_square
  rw [mul_pow]
  apply (mul_le_mul_right h _).trans
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_add ha hb]
  norm_num
  nlinarith [sq_nonneg (a.toReal-b.toReal)]

theorem schwarz {ι : Type*} (f g h : ι → ℝ≥0∞) (hh : ∀ i, h i ^ 2 ≤ f i * g i) :
    (∑' i, h i)^2 ≤ (∑' i, f i) * (∑' i, g i) := by
  have ha (i j) : 2*(h i * h j) ≤ f i*g j + g i*f j := by
    apply gap_am
    rw [mul_pow]
    apply (mul_le_mul' (hh i) (hh j)).trans_eq
    ac_rfl
  have ht := ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum (ha i)
  simp only [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right] at ht
  rw [mul_comm (∑' i, g i),← two_mul,← sq] at ht
  have hu := mul_le_mul_right ht ((2:ℝ≥0∞)⁻¹)
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by finiteness),one_mul] using hu

end C710.HKS.Gap
