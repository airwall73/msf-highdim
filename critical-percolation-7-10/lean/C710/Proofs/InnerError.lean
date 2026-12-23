module

public import C710.Proofs.PeakCharge

@[expose] public section


/-! Scaling the inner ball for D03 using the integrable T03 profile. -/

noncomputable section
namespace C710.TailError

open MeasureTheory Filter Lace Deconvolution Finset
open scoped ENNReal Topology

variable {d : ℕ} {f : Site d → ℝ} {t s L M : ℝ}

open Tails

def inner (L : ℝ) (k : Frequency d) := L^2 * profile (L • k)

theorem inner_pos (L : ℝ) (k : Frequency d) : 0 ≤ inner L k :=
  mul_nonneg (sq_nonneg _) (profile_nonneg _)

/-- D03, lines 342–343. On the transition and inner regions, the
singular inverse quadratic is bounded by four times the scaled profile. -/
theorem inner_le (hL : 1 ≤ L) {k : Frequency d} (hk : k ≠ 0)
    (h : frequencyNorm k ≤ 2/L) : (‖k‖^2)⁻¹ ≤ 4 * inner L k := by
  have hp := zero_lt_one.trans_le hL
  have h₀ := norm_pos_iff.mpr hk
  have hb : L*‖k‖ ≤ 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp ((Marked.norm_le k).trans h)
  have he := peak_four hp (hb.trans (by norm_num : (2:ℝ) ≤ 4))
  rw [peak,add_zero] at he
  calc
    _ = ‖k‖^2 * (‖k‖^4)⁻¹ := by field_simp
    _ ≤ ‖k‖^2 * (L^4 * profile (L • k)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = (L*‖k‖)^2 * inner L k := by unfold inner; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by nlinarith [mul_pos hp h₀]) (inner_pos L k)

/-- D03, lines 342–343. Exact L^(2-d) scaling of the integrated
majorant on the normalized frequency box. -/
theorem inner_integral (hd : 7 ≤ d) (hL : 1 ≤ L) :
    Integrable (inner L) (torusMeasure d) ∧
    (∫ k, inner L k ∂torusMeasure d) ≤ peakMass d * L^(2-(d:ℝ)) := by
  have hp := zero_lt_one.trans_le hL
  have hi := (profile_integrable hd).comp_smul hp.ne'
  refine ⟨(hi.restrict.smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')).const_mul _,?_⟩
  unfold inner
  rw [integral_const_mul,torusMeasure,integral_smul_measure,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => profile_nonneg _))
    ENNReal.toReal_nonneg) (by positivity : 0 ≤ L^2)).trans
  rw [Measure.integral_comp_smul_of_nonneg volume profile L (hR := hp.le), smul_eq_mul,
    show Module.finrank ℝ (Frequency d) = d by simp [Frequency],
    Real.rpow_sub hp,Real.rpow_two,Real.rpow_natCast,peakMass]
  exact le_of_eq (by ring)

end C710.TailError
