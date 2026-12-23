module

public import C710.Proofs.Symbol
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section


/-! The normalized torus, character orthogonality and the quadratic symbol gap. -/

noncomputable section
namespace C710.Torus

open MeasureTheory Set Symbol Numeric
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)}

theorem mass_pos (d : ℕ) : ENNReal.ofReal ((2 * Real.pi) ^ d) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- Line 108. The normalized box has probability mass one. -/
instance probability (d : ℕ) : IsProbabilityMeasure (torusMeasure d) where
  measure_univ := by
    rw [torusMeasure, Measure.smul_apply, Measure.restrict_apply_univ, torusBox,
      ← pi_univ_Icc, volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.inv_mul_cancel]
    · exact (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    · finiteness

theorem integrable_continuous {E : Type*} [NormedAddCommGroup E] {f : Frequency d → E}
    (h : Continuous f) : Integrable f (torusMeasure d) := by
  have ht : IntegrableOn f (torusBox d) :=
    h.continuousOn.integrableOn_compact isCompact_Icc
  exact ht.smul_measure (ENNReal.inv_ne_top.mpr (mass_pos d))

theorem integral_mode (n : ℤ) (hn : n ≠ 0) :
    (∫ t in Icc (-Real.pi) Real.pi, Complex.exp ((Complex.I * n) * (t : ℂ))) = 0 := by
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn))]
  have he : Complex.exp ((Complex.I * n) * (Real.pi : ℂ)) =
      Complex.exp ((Complex.I * n) * ((-Real.pi : ℝ) : ℂ)) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    exact ⟨n, by push_cast; ring⟩
  rw [he, sub_self, zero_div]

/-- Lines 108 and 492–493. Nonconstant lattice characters have zero torus average. -/
theorem integral_character {x : Site d} (hx : x ≠ 0) :
    (∫ k, character k x ∂torusMeasure d) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  let f := fun j (t : ℝ) => Complex.exp ((Complex.I * x j) * (t : ℂ))
  have he : (fun k => character k x) = fun k : Frequency d => ∏ j, f j (k j) := by
    funext k
    unfold character f
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [he, torusMeasure, integral_smul_measure, torusBox, ← pi_univ_Icc, volume_pi,
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
    Finset.prod_eq_zero (Finset.mem_univ i) (integral_mode (x i) hi), smul_zero]

theorem step_continuous (hf : S.Finite) : Continuous (stepSymbol S) := by
  simp_rw [show stepSymbol S = _ from funext (step_eq hf)]
  unfold phase
  fun_prop

/-- S10, line 493. Puncturing removes the constant character, so the symbol integrates to zero. -/
theorem integral_step (hf : S.Finite) (hn : 0 ∉ S) :
    (∫ k, stepSymbol S k ∂torusMeasure d) = 0 := by
  have hc (x : Site d) : Continuous fun k => character k x := by unfold character; fun_prop
  have hcos (x : Site d) :
      (∫ k, Real.cos (phase k x) ∂torusMeasure d) = (∫ k, character k x ∂torusMeasure d).re := by
    have h := integral_re (integrable_continuous (hc x))
    change (∫ k, (character k x).re ∂torusMeasure d) = _ at h
    simpa [character, phase, Complex.exp_re] using h
  simp_rw [step_eq hf, div_eq_mul_inv]
  rw [integral_mul_const, integral_finsetSum]
  · have hz : ∀ x ∈ hf.toFinset, (∫ k, Real.cos (phase k x) ∂torusMeasure d) = 0 := by
      intro x hx
      rw [hcos, integral_character (by rintro rfl; exact hn (hf.mem_toFinset.mp hx)),
        Complex.zero_re]
    rw [Finset.sum_eq_zero hz, zero_mul]
  · intro x _
    exact integrable_continuous (by unfold phase; fun_prop)

theorem quadratic_cos {t : ℝ} (ht : |t| ≤ Real.pi) :
    2 * (|t| / Real.pi) ^ 2 ≤ 1 - Real.cos t := by
  have hs := Real.mul_le_sin (x := |t| / 2) (by positivity) (by linarith)
  rw [show 2 / Real.pi * (|t| / 2) = |t| / Real.pi by ring] at hs
  have h := pow_le_pow_left₀ (by positivity) hs 2
  rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.cos_abs] at h
  linarith

/-- Lines 502–503. One unit direction maximizing |kᵢ| gives the global quadratic gap. -/
theorem quadratic_gap (hf : S.Finite) (hu : ∀ i, Pi.single i 1 ∈ S)
    {k : Frequency d} (hk : k ∈ torusBox d) (hn : k ≠ 0) :
    ‖k‖ ^ 2 ≤ (Real.pi ^ 2 * (degree S : ℝ)) * (1 - stepSymbol S k) := by
  obtain ⟨j, _⟩ : ∃ j, k j ≠ 0 := Function.ne_iff.mp hn
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |k i|)
    ⟨j, Finset.mem_univ _⟩
  have hnorm : ‖k‖ ≤ |k i| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    fun j => by simpa only [Real.norm_eq_abs] using hmax j (Finset.mem_univ _)
  have hle := quadratic_cos (abs_le.mpr ⟨hk.1 i, hk.2 i⟩)
  have hsum : 1 - Real.cos (k i) ≤
      ∑ x ∈ hf.toFinset, (1 - Real.cos (phase k x)) := by
    rw [← phase_unit k i]
    exact Finset.single_le_sum (f := fun x => 1 - Real.cos (phase k x))
      (fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)) (hf.mem_toFinset.mpr (hu i))
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card _ hf] at hsum
  have hdeg := card_pos hf ⟨_, hu i⟩
  rw [step_eq hf, mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hdeg.ne']
  have hh : (|k i| / Real.pi) ^ 2 ≤
      (degree S : ℝ) - ∑ x ∈ hf.toFinset, Real.cos (phase k x) := by
    change _ ≤ (degree S : ℝ) - _ at hsum
    linarith [sq_nonneg (|k i| / Real.pi)]
  rw [div_pow, div_le_iff₀ (by positivity)] at hh
  rw [mul_comm (Real.pi ^ 2)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hh

/-- Lines 108 and 520. The punctured box has full normalized torus measure. -/
theorem almost_everywhere_box (d : ℕ) (hd : 0 < d) :
    ∀ᵐ k ∂torusMeasure d, k ∈ torusBox d ∧ k ≠ 0 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hn : ∀ᵐ k : Frequency d, k ≠ 0 := by
    rw [ae_iff]
    simp
  exact Measure.ae_smul_measure
    ((ae_restrict_mem (show MeasurableSet (torusBox d) from measurableSet_Icc)).and
      (ae_restrict_of_ae hn)) _

/-- L04 and N25, lines 195 and 740. Integrability of the singular
power in the supremum norm for 2h < d. -/
theorem inverse_power_integrable {h : ℕ} (hd : 2 * h < d) :
    Integrable (fun k : Frequency d => (‖k‖ ^ (2 * h))⁻¹) (torusMeasure d) := by
  have dim : Module.finrank ℝ (Frequency d) = d := by simp [Frequency]
  have hbox : torusBox d ⊆ Metric.ball 0 (Real.pi + 1) := by
    intro k hk
    rw [Metric.mem_ball, dist_zero_right]
    apply lt_of_le_of_lt _ (by linarith : Real.pi < Real.pi + 1)
    exact (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr fun j =>
      by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hk.1 j, hk.2 j⟩
  have hi : IntegrableOn (fun k : Frequency d => (‖k‖ ^ (2 * h))⁻¹)
      (Metric.ball 0 (Real.pi + 1)) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := ((2 * h : ℕ) : ℝ))
      (by omega) ?_ ?_ ?_
    · rw [dim]; exact_mod_cast hd
    · exact Filter.Eventually.of_forall fun k => by
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, one_mul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  exact (hi.mono_set hbox).smul_measure (ENNReal.inv_ne_top.mpr (mass_pos d))

/-- N25, line 740. Integrability of the bare Green power without marked steps. -/
theorem green_integrable (hf : S.Finite) (hu : ∀ i, Pi.single i 1 ∈ S)
    {h : ℕ} (hd : 2 * h < d) :
    Integrable (fun k => ((1 - stepSymbol S k)⁻¹) ^ h) (torusMeasure d) := by
  let C := Real.pi ^ 2 * (degree S : ℝ)
  have hm := (step_continuous hf).measurable
  refine ((inverse_power_integrable hd).const_mul (C ^ h)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [almost_everywhere_box d (by omega)] with k hk
  have hp := gap_pos hf hu hk.1 hk.2
  have hnorm := norm_pos_iff.mpr hk.2
  have hi : (1 - stepSymbol S k)⁻¹ ≤ C / ‖k‖ ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hp (by positivity), one_mul]
    exact quadratic_gap hf hu hk.1 hk.2
  rw [Real.norm_eq_abs, abs_pow, abs_of_pos (inv_pos.mpr hp), pow_mul, ← inv_pow, ← mul_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (by simpa [div_eq_mul_inv] using hi) h

/-- Lines 422–424, 502–503 and 916. The walk integrands are integrable for 2h < d.
The dominating singularity in the supremum norm has order 2h. -/
theorem walk_integrable (hf : S.Finite) (hu : ∀ i, Pi.single i 1 ∈ S)
    {h : ℕ} (hd : 2 * h < d) :
    Integrable (fun k => stepSymbol S k ^ 2 * ((1 - stepSymbol S k)⁻¹) ^ h) (torusMeasure d) := by
  let C := Real.pi ^ 2 * (degree S : ℝ)
  have hm := (step_continuous hf).measurable
  refine ((inverse_power_integrable hd).const_mul (C ^ h)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [almost_everywhere_box d (by omega)] with k hk
  have hp := gap_pos hf hu hk.1 hk.2
  have hnorm := norm_pos_iff.mpr hk.2
  have hi : (1 - stepSymbol S k)⁻¹ ≤ C / ‖k‖ ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hp (by positivity), one_mul]
    exact quadratic_gap hf hu hk.1 hk.2
  have hj := step_abs_le hf ⟨_, hu ⟨0, by omega⟩⟩ k
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos (inv_pos.mpr hp),
    pow_mul, ← inv_pow, ← mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hj) |>.trans
    (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (by simpa [div_eq_mul_inv] using hi) h)

/-- S10, lines 492–493. On any of the listed step sets in d ≥ 7, the walk cube
integrates to 1 + 3e₁ + 2e₂ + e₃ with the normalized torus measure. -/
theorem walk_cube_integral (hf : S.Finite) (hn : 0 ∉ S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (hd : 7 ≤ d) :
    (∫ k, ((1 - stepSymbol S k)⁻¹) ^ 3 ∂torusMeasure d) =
      1 + 3 * walkIntegral S 1 + 2 * walkIntegral S 2 + walkIntegral S 3 := by
  let j := stepSymbol S
  let E := fun (h : ℕ) k => j k ^ 2 * ((1 - j k)⁻¹) ^ h
  have he : (fun k => ((1 - j k)⁻¹) ^ 3) =ᵐ[torusMeasure d]
      (fun k => 1 + 3 * j k + 3 * E 1 k + 2 * E 2 k + E 3 k) := by
    filter_upwards [almost_everywhere_box d (by omega)] with k hk
    have h0 : 0 < 1 - j k := gap_pos hf hu hk.1 hk.2
    dsimp only [E]
    field_simp
    ring
  have hi (n : ℕ) (h : 2 * n < d) : Integrable (E n) (torusMeasure d) :=
    walk_integrable hf hu h
  have h0 := (integrable_const (μ := torusMeasure d) (1 : ℝ)).add
    ((integrable_continuous (step_continuous hf)).const_mul (3 : ℝ))
  have h1 := (hi 1 (by omega)).const_mul (3 : ℝ)
  have h2 := (hi 2 (by omega)).const_mul (2 : ℝ)
  erw [integral_congr_ae he, integral_add ((h0.add h1).add h2) (hi 3 (by omega)),
    integral_add (h0.add h1) h2, integral_add h0 h1,
    integral_add (integrable_const _) ((integrable_continuous (step_continuous hf)).const_mul _)]
  simp only [integral_const_mul, integral_const, integral_step hf hn, mul_zero, add_zero,
    probReal_univ, one_smul, j, E, walkIntegral]

end C710.Torus
