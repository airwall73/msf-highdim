module

public import C710.Proofs.OuterError

@[expose] public section


/-! Perturbation of a quotient with a quadratic denominator gap. -/

noncomputable section
namespace C710.TailError

open MeasureTheory Filter Lace Deconvolution Finset
open scoped ENNReal Topology

variable {d : ℕ} {f : Site d → ℝ} {t s L M : ℝ}

/-- D03, lines 342–346. The real-part gap suffices even for a complex
truncation. Use the box norm for both inverse powers. -/
theorem inverse_bound {z : ℂ} {c : ℝ} (hc : 0 < c) {k : Frequency d} (hk : k ≠ 0)
    (h : c * frequencyNorm k ^ 2 ≤ z.re) :
    z ≠ 0 ∧ ‖z⁻¹‖ ≤ c⁻¹ * (‖k‖^2)⁻¹ := by
  have hp := norm_pos_iff.mpr hk
  have hb : c * ‖k‖^2 ≤ ‖z‖ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (Marked.norm_le k) _) hc.le).trans
      (h.trans (Complex.re_le_norm _))
  exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hb),
    by rw [norm_inv,← mul_inv]; exact inv_anti₀ (by positivity) hb⟩

/-- D03, lines 343–346. Expand the error about the full ratio. Only
the untruncated numerator needs a uniform bound. -/
theorem perturb {n u v z : ℂ} {r A B : ℝ} (hr : 0 < r) (hr' : r ≤ 4)
    (hu : u ≠ 0) (hz : z ≠ 0) (ha : ‖n/u‖ ≤ A * (r^2)⁻¹)
    (hb : ‖z⁻¹‖ ≤ B * (r^2)⁻¹) :
    ‖n/u - v/z‖ ≤ 16*B * (‖n-v‖ * (r^4)⁻¹) + A*B * (‖u-z‖ * (r^4)⁻¹) := by
  have he : n/u - v/z = (n-v)*z⁻¹ - (n/u)*(u-z)*z⁻¹ := by field_simp; ring
  rw [he]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul]
  apply add_le_add
  · have hB := (norm_nonneg _).trans hb
    calc
      _ ≤ ‖n-v‖ * (B*(r^2)⁻¹) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = r^2 * (‖n-v‖ * (B * (r^2)⁻¹) * (r^2)⁻¹) := by field_simp
      _ ≤ 16 * (‖n-v‖ * (B * (r^2)⁻¹) * (r^2)⁻¹) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ A*(r^2)⁻¹ * ‖u-z‖ * (B*(r^2)⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) hb (norm_nonneg _)
        (mul_nonneg ((norm_nonneg _).trans ha) (norm_nonneg _))
    _ = _ := by ring

end C710.TailError
