module

public import C710.Proofs.TailScale

@[expose] public section


/-! Integrability and logarithmic loss of the low terms in §2.4. -/

noncomputable section
namespace C710.Deconvolution

open MeasureTheory Filter Set Asymptotics
open scoped ENNReal Topology

variable {d m : ℕ} {a L : ℝ}

/-- D09, lines 379–388. Low multiplier outside the cutoff ball. -/
def low (m : ℕ) (L : ℝ) (k : Frequency d) : ℝ :=
  if 1/L ≤ frequencyNorm k then (frequencyNorm k ^ (m+2))⁻¹ else 0

/-- D09, line 388. Below the last order the low singularity has a
single integrable majorant independent of the cutoff. -/
theorem low_integrable (hm : m+2 < d) :
    Integrable (fun k : Frequency d => (‖k‖ ^ (m+2))⁻¹) (torusMeasure d) := by
  have hi : IntegrableOn (fun k : Frequency d => (‖k‖^(m+2))⁻¹)
      (Metric.ball 0 (Real.pi+1)) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := ((m+2 : ℕ) : ℝ))
      (by simp [Frequency]; omega) ?_ ?_ ?_
    · rw [show Module.finrank ℝ (Frequency d) = d by simp [Frequency]]
      exact_mod_cast hm
    · exact Eventually.of_forall fun k => by
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, one_mul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  have hbox : torusBox d ⊆ Metric.ball 0 (Real.pi+1) := by
    intro k hk
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr
      fun i => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hk.1 i,hk.2 i⟩) (by linarith)
  exact (hi.mono_set hbox).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')

/-- D09, line 388. Estimate a low term with the Euclidean cutoff by
the same power of the box norm. -/
theorem low_le (m : ℕ) (L : ℝ) {k : Frequency d} (hk : k ≠ 0) :
    0 ≤ low m L k ∧ low m L k ≤ (‖k‖^(m+2))⁻¹ := by
  unfold low
  split
  · have hpos := (norm_nonneg k).trans (Marked.norm_le k)
    exact ⟨by positivity, inv_anti₀ (pow_pos (norm_pos_iff.mpr hk) _)
      (pow_le_pow_left₀ (norm_nonneg _) (Marked.norm_le k) _)⟩
  exact ⟨le_rfl, by positivity⟩

/-- D09, line 388. The cutoff keeps the low multiplier measurable. -/
theorem low_measurable (d m : ℕ) (L : ℝ) : Measurable (low (d := d) m L) := by
  have hc : Continuous (frequencyNorm (d := d)) := by unfold frequencyNorm; fun_prop
  exact Measurable.ite (measurableSet_le measurable_const hc.measurable)
    (by fun_prop) measurable_const

/-- D09, line 388. The lower orders have bounded L¹ costs. -/
theorem subcritical_low (hm : m+2 < d) (L : ℝ) :
    Integrable (low m L) (torusMeasure d) ∧
    (∫ k, low m L k ∂torusMeasure d) ≤ ∫ k, (‖k‖^(m+2))⁻¹ ∂torusMeasure d := by
  have hb := (Torus.almost_everywhere_box d (by omega)).mono fun _ hk => low_le m L hk.2
  have hi := (low_integrable hm).mono' (low_measurable d m L).aestronglyMeasurable
    (hb.mono fun _ h => by rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  exact ⟨hi,integral_mono_ae hi (low_integrable hm) (hb.mono fun _ h => h.2)⟩

/-- D09, line 388. Radial majorant in supremum-norm polar coordinates. -/
def annulus (d : ℕ) (a r : ℝ) : ℝ :=
  (Ioc a Real.pi).indicator (fun t => (t^d)⁻¹) r

/-- D09, line 388. The critical power on a bounded annulus is integrable. -/
theorem annulus_integrable (ha : 0 < a) (d : ℕ) :
    Integrable (fun k : Frequency d => annulus d a ‖k‖) volume := by
  let A : Set (Frequency d) := {k | ‖k‖ ∈ Ioc a Real.pi}
  have hm : MeasurableSet A := measurable_norm measurableSet_Ioc
  have hA : A ⊆ Metric.closedBall 0 Real.pi := fun k hk => by
    rw [Metric.mem_closedBall,dist_zero_right]; exact hk.2
  have hi : IntegrableOn (fun k : Frequency d => (‖k‖^d)⁻¹) A := by
    apply ((integrableOn_const (C := (a^d)⁻¹)
      ((measure_mono hA).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne)).mono'
      (by exact (show Measurable fun k : Frequency d => (‖k‖^d)⁻¹ by fun_prop).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hm] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_anti₀ (pow_pos ha d) (pow_le_pow_left₀ ha.le hk.1.le d)
  exact hi.integrable_indicator hm

/-- D09, line 388. The radial Jacobian cancels all but one power.
The resulting integral is exactly log(π/a). -/
theorem annulus_integral (hd : 0 < d) (ha : 0 < a) (ha' : a ≤ Real.pi) :
    (∫ k : Frequency d, annulus d a ‖k‖) =
      d * volume.real (Metric.ball (0 : Frequency d) 1) * Real.log (Real.pi / a) := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have he (r : ℝ) : r^(d-1) • annulus d a r = (Ioc a Real.pi).indicator (fun t => t⁻¹) r := by
    by_cases hr : r ∈ Ioc a Real.pi
    · have hp := ha.trans hr.1
      rw [annulus,indicator_of_mem hr,indicator_of_mem hr,smul_eq_mul]
      have hh : r^d = r^(d-1) * r := by rw [← pow_succ, Nat.sub_add_cancel hd]
      rw [hh,mul_inv,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hp.ne'),one_mul]
    simp [annulus,hr]
  rw [integral_fun_norm_addHaar volume (annulus d a),
    show Module.finrank ℝ (Frequency d) = d by simp [Frequency]]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc a Real.pi ⊆ Ioi (0:ℝ) from fun r hr => ha.trans hr.1),
    ← intervalIntegral.integral_of_le ha', integral_inv_of_pos ha Real.pi_pos,
    smul_eq_mul, nsmul_eq_mul, mul_assoc]

/-- D09, line 388. Conversion of the Euclidean inner radius to the box norm. -/
theorem frequency_le (hd : 0 < d) (k : Frequency d) :
    frequencyNorm k ≤ d * ‖k‖ := by
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _i : Fin d, ‖k‖^2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm k i) 2
    _ = d * ‖k‖^2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- D09, line 388. At the critical power a fixed multiple of log L
bounds the cost of cutting out the ball of radius 1/L. -/
theorem critical_low (hd : 0 < d) (hm : m+2 = d) :
    ∃ B : ℝ, ∀ᶠ L : ℝ in atTop, Integrable (low m L) (torusMeasure d) ∧
      (∫ k, low m L k ∂torusMeasure d) ≤ B * Real.log L := by
  let c := ((ENNReal.ofReal ((2*Real.pi)^d))⁻¹).toReal
  let v := d * volume.real (Metric.ball (0 : Frequency d) 1)
  refine ⟨c * v * 2, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (2*d*Real.pi)]
    with L hL hL'
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  let a := 1 / (2*(d:ℝ)*L)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ Real.pi := by
    refine le_trans ?_ (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ Real.pi)
    unfold a
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hv := annulus_integrable ha d
  have hi : Integrable (fun k : Frequency d => annulus d a ‖k‖) (torusMeasure d) :=
    hv.restrict.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have hb : ∀ᵐ k ∂torusMeasure d, 0 ≤ low m L k ∧ low m L k ≤ annulus d a ‖k‖ := by
    filter_upwards [Torus.almost_everywhere_box d hd] with k hk
    refine ⟨(low_le m L hk.2).1, ?_⟩
    by_cases hr : 1/L ≤ frequencyNorm k
    · have hk' : a < ‖k‖ := by
        rw [show a = 1 / (2*(d:ℝ)*L) from rfl,div_lt_iff₀ (by positivity)]
        linarith [(div_le_iff₀ (by positivity : 0 < L)).mp (hr.trans (frequency_le hd k))]
      have hkπ : ‖k‖ ≤ Real.pi := (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr
        fun i => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hk.1.1 i,hk.1.2 i⟩
      rw [annulus,indicator_of_mem (show ‖k‖ ∈ Ioc a Real.pi from ⟨hk',hkπ⟩)]
      simpa only [hm] using (low_le m L hk.2).2
    rw [low,ite_eq_right hr]
    exact indicator_nonneg (fun t ht => inv_nonneg.mpr (pow_nonneg (ha.trans ht.1).le _)) _
  have hj := hi.mono' (low_measurable d m L).aestronglyMeasurable
    (hb.mono fun _ h => by rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  refine ⟨hj,(integral_mono_ae hj hi (hb.mono fun _ h => h.2)).trans ?_⟩
  have hlog : Real.log (Real.pi/a) ≤ 2 * Real.log L := by
    rw [show Real.pi/a = 2*d*Real.pi*L by unfold a; field_simp,
      Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_log (by positivity) hL']
  have hfull := setIntegral_le_integral (s := torusBox d) hv (Eventually.of_forall fun k =>
    indicator_nonneg (fun t ht => inv_nonneg.mpr (pow_nonneg (ha.trans ht.1).le _)) ‖k‖)
  rw [annulus_integral hd ha ha'] at hfull
  rw [torusMeasure,integral_smul_measure,smul_eq_mul, mul_assoc (c*v), mul_assoc c]
  exact mul_le_mul_of_nonneg_left
    (hfull.trans (mul_le_mul_of_nonneg_left hlog (by positivity))) ENNReal.toReal_nonneg

end C710.Deconvolution
