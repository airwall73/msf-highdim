module

public import C710.Proofs.BoxMass
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section


/-! Integration of the inner and outer majorants in §2.1. -/

noncomputable section
namespace C710.Tails

open MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ} {L : ℝ}

/-- T03, lines 136–142. A local fourth-order singularity for all d and
an integrable eighth-order tail in the borderline dimension seven. -/
def profile (k : Frequency d) : ℝ :=
  (Metric.ball 0 6).indicator (fun u => (‖u‖^4)⁻¹) k +
    if d = 7 then ((1+‖k‖)^8)⁻¹ else 0

/-- T03, lines 136–142. In d ≥ 8 a seventh-order singularity is integrable
on the fixed torus, absorbing one factor of L from the outer estimate. -/
def outer (k : Frequency d) : ℝ := if d = 7 then 0 else (‖k‖^7)⁻¹

/-- T03, lines 136–142. Both terms of the scaled profile are nonnegative. -/
theorem profile_nonneg (k : Frequency d) : 0 ≤ profile k := by
  unfold profile
  exact add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) (by split <;> positivity)

/-- T03, lines 136–142. Nonnegativity of the fixed outer majorant. -/
theorem outer_nonneg (k : Frequency d) : 0 ≤ outer k := by unfold outer; split <;> positivity

/-- T03, lines 136–142. The scaled profile is integrable on the entire
frequency space, without a loss at d = 7. -/
theorem profile_integrable (hd : 7 ≤ d) : Integrable (profile (d := d)) volume := by
  have hb : IntegrableOn (fun k : Frequency d => (‖k‖^4)⁻¹) (Metric.ball 0 6) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := (4 : ℝ))
      (by simp [Frequency]; omega) ?_ ?_ ?_
    · rw [show Module.finrank ℝ (Frequency d) = d by simp [Frequency]]
      exact_mod_cast (show 4 < d by omega)
    · exact Eventually.of_forall fun k => by
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat, one_mul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  unfold profile
  refine (hb.integrable_indicator measurableSet_ball).add ?_
  by_cases he : d = 7
  · have hi := integrable_one_add_norm (μ := (volume : Measure (Frequency d))) (r := 8)
      (by norm_num [Frequency,he])
    simp only [he, ↓reduceIte]
    simpa only [fun k : Frequency d => Real.rpow_neg (by positivity : 0 ≤ 1+‖k‖), Real.rpow_ofNat] using hi
  simp [he]

/-- T03, lines 136–142. On the fixed torus the residual majorant is
integrable, including at d = 8. -/
theorem outer_integrable (hd : 7 ≤ d) : Integrable (outer (d := d)) (torusMeasure d) := by
  by_cases he : d = 7
  · unfold outer; simp [he]
  have hi : IntegrableOn (fun k : Frequency d => (‖k‖^7)⁻¹)
      (Metric.ball 0 (Real.pi+1)) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := (7 : ℝ))
      (by simp [Frequency]; omega) ?_ ?_ ?_
    · rw [show Module.finrank ℝ (Frequency d) = d by simp [Frequency]]
      exact_mod_cast (show 7 < d by omega)
    · exact Eventually.of_forall fun k => by
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat, one_mul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  have hbox : torusBox d ⊆ Metric.ball 0 (Real.pi+1) := by
    intro k hk
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr
      fun i => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hk.1 i,hk.2 i⟩) (by linarith)
  unfold outer
  simp only [he, ↓reduceIte]
  exact (hi.mono_set hbox).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')

/-- T03, line 139. A translated and rescaled profile with the squared
infrared prefactor. -/
def peak (L : ℝ) (v k : Frequency d) := L^4 * profile (L • (k+v))

def peakMass (d : ℕ) :=
  ((ENNReal.ofReal ((2 * Real.pi)^d))⁻¹).toReal * ∫ k : Frequency d, profile k

/-- T03, lines 136–142. Translation and fourth-power rescaling preserve nonnegativity. -/
theorem peak_nonneg (L : ℝ) (v k : Frequency d) : 0 ≤ peak L v k :=
  mul_nonneg (by positivity) (profile_nonneg _)

/-- T03, lines 136–142. Translation invariance and scaling give L^(4−d)
even for the shifted singularities. This is at most L⁻³. -/
theorem peak_integral (hd : 7 ≤ d) (hL : 1 ≤ L) (v : Frequency d) :
    Integrable (peak L v) (torusMeasure d) ∧
      (∫ k, peak L v k ∂torusMeasure d) ≤ peakMass d / L^3 := by
  have hp := zero_lt_one.trans_le hL
  have hi := ((profile_integrable hd).comp_smul hp.ne').comp_add_right v
  constructor
  · exact (hi.restrict.smul_measure
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')).const_mul _
  unfold peak
  rw [integral_const_mul, torusMeasure, integral_smul_measure, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => profile_nonneg _))
    ENNReal.toReal_nonneg) (by positivity)).trans ?_
  rw [integral_add_right_eq_self (fun k => profile (L • k)) v,
    Measure.integral_comp_smul_of_nonneg volume profile L (hR := hp.le), smul_eq_mul,
    show Module.finrank ℝ (Frequency d) = d by simp [Frequency]]
  have hj : 0 ≤ peakMass d := mul_nonneg ENNReal.toReal_nonneg
    (integral_nonneg profile_nonneg)
  refine le_trans (b := peakMass d * L^4 / L^d) (le_of_eq (by unfold peakMass; ring)) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hd) hj

end C710.Tails
