module

public import C710.Proofs.Truncation
public import C710.Proofs.Torus
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section


/-! Analytic deformation for Hausdorff–Young on the normalized box. -/
noncomputable section
namespace C710.Deconvolution.HY

open MeasureTheory Finset Filter Topology Complex.HadamardThreeLines
open scoped ComplexConjugate

variable {d : ℕ} {p q : ℝ} {z : ℂ} {g : Frequency d → ℂ}

/-- D04, lines 348–353. The phase is kept fixed. Multiplying by the
original coefficient makes the deformation identically zero at a zero. -/
def tilt (p : ℝ) (a z : ℂ) : ℂ :=
  a * Complex.exp ((Real.log ‖a‖ : ℂ) * ((p : ℂ)-1-(p/2 : ℂ)*z))

theorem tilt_deriv (p : ℝ) (a z : ℂ) :
    HasDerivAt (tilt p a) (tilt p a z * ((Real.log ‖a‖ : ℂ) * (-(p/2 : ℂ)))) z := by
  unfold tilt
  simpa only [mul_one, mul_assoc, zero_sub] using
    (((((hasDerivAt_id' z).const_mul (p/2 : ℂ)).const_sub ((p:ℂ)-1)).const_mul
      (Real.log ‖a‖ : ℂ)).cexp.const_mul a)

theorem tilt_norm (a : ℂ) (hz : 0 < p * (1-z.re/2)) :
    ‖tilt p a z‖ = ‖a‖ ^ (p * (1-z.re/2)) := by
  by_cases ha : a = 0
  · simp [ha,tilt,Real.zero_rpow hz.ne']
  have h := norm_pos_iff.mpr ha
  rw [tilt,norm_mul,Complex.norm_exp,Real.rpow_def_of_pos h]
  conv_lhs => lhs; rw [← Real.exp_log h]
  rw [← Real.exp_add]
  congr 1
  simp [Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

theorem tilt_meas (hg : Continuous g) (q : ℝ) (z : ℂ) :
    Measurable (fun k => tilt q (g k) z) := by
  unfold tilt
  have hm := hg.measurable
  fun_prop

theorem unit_mode (k : Frequency d) (x : Site d) : ‖character k x‖ = 1 := by
  simp [character, Complex.norm_exp]

theorem tilt_int (hg : Continuous g) (hq : 0 < q * (1-z.re/2)) :
    Integrable (fun k => tilt q (g k) z) (torusMeasure d) := by
  apply (Torus.integrable_continuous (hg.norm.rpow_const (fun _ => Or.inr hq.le))).mono'
    (tilt_meas hg q z).aestronglyMeasurable
  exact ae_of_all _ fun k => (tilt_norm _ hq).le

/-- D04, lines 348–353. A single Fourier coefficient of a deformed
continuous test function is holomorphic on a neighbourhood of the strip.
The derivative bound uses continuity of r log r also at r = 0. -/
theorem tilt_integral_diff (hg : Continuous g) (hq : 2 < q) (x : Site d)
    (hz : z ∈ verticalClosedStrip 0 1) :
    DifferentiableAt ℂ
      (fun w => ∫ k, character k x * tilt q (g k) w ∂torusMeasure d) z := by
  let A (w : ℂ) := q * (1-w.re/2)
  let S := A ⁻¹' Set.Ioo 1 (q+1)
  have hS : S ∈ 𝓝 z := by
    have hc : Continuous A := by unfold A; fun_prop
    apply (isOpen_Ioo.preimage hc).mem_nhds
    change 1 < q * (1-z.re/2) ∧ q * (1-z.re/2) < q+1
    obtain ⟨hl,hu⟩ : 0 ≤ z.re ∧ z.re ≤ 1 := hz
    constructor <;> nlinarith
  let F (w : ℂ) (k : Frequency d) := character k x * tilt q (g k) w
  let D (w : ℂ) (k : Frequency d) :=
    F w k * ((Real.log ‖g k‖ : ℂ) * (-(q/2 : ℂ)))
  let b (k : Frequency d) :=
    |‖g k‖ * Real.log ‖g k‖| * (1 + ‖g k‖ ^ q) * ‖(q/2 : ℂ)‖
  have hi : Integrable b (torusMeasure d) := by
    apply Torus.integrable_continuous
    exact (((Real.continuous_mul_log.comp hg.norm).abs).mul
      (continuous_const.add (hg.norm.rpow_const (fun _ => Or.inr (by linarith))))).mul
      continuous_const
  have hm (w) : Measurable (F w) :=
    (show Continuous (fun k => character k x) by unfold character; fun_prop).measurable.mul
      (tilt_meas hg q w)
  have hj : Integrable (F z) (torusMeasure d) := by
    refine (tilt_int hg (show 0 < A z from zero_lt_one.trans
      (show 1 < A z ∧ A z < q+1 from (show z ∈ S from mem_of_mem_nhds hS)).1)).norm.mono'
      (hm z).aestronglyMeasurable ?_
    exact ae_of_all _ fun k => by simp [F,unit_mode]
  have hd : Measurable (D z) := by
    unfold D
    have h := hg.measurable
    fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    hS (.of_forall fun w => (hm w).aestronglyMeasurable) hj hd.aestronglyMeasurable
    ?_ hi ?_).2.differentiableAt
  · refine ae_of_all _ fun k w hw => ?_
    obtain ⟨hl,hu⟩ : 1 < A w ∧ A w < q+1 := hw
    have ht : ‖g k‖ ^ (A w) ≤ ‖g k‖ * (1 + ‖g k‖ ^ q) := by
      rcases le_or_gt ‖g k‖ 1 with hk|hk
      · rcases (norm_nonneg (g k)).eq_or_lt with he|he
        · rw [← he, Real.zero_rpow (by linarith : A w ≠ 0), zero_mul]
        have h := Real.rpow_le_rpow_of_exponent_ge he hk hl.le
        rw [Real.rpow_one] at h
        exact h.trans (le_mul_of_one_le_right he.le (by
          exact le_add_of_nonneg_right (by positivity)))
      · have h := Real.rpow_le_rpow_of_exponent_le hk.le hu.le
        rw [Real.rpow_add_one (by linarith),mul_comm] at h
        exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
          (norm_nonneg _))
    simp only [D,F,norm_mul,unit_mode,one_mul,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,tilt_norm _ (show 0 < A w by linarith)]
    apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ |Real.log ‖g k‖| * ‖(q/2:ℂ)‖)).trans
    unfold b
    rw [abs_mul,abs_norm]
    exact le_of_eq (by ring)
  · refine ae_of_all _ fun k w _ => ?_
    simpa only [D,F,mul_assoc] using (tilt_deriv q (g k) w).const_mul (character k x)

end C710.Deconvolution.HY
