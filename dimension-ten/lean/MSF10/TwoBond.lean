import MSF10.SubcriticalPower
import MSF10.ClassicalTriangle
import MSF10.InitialWeightIdentities
import MSF10.Statements

/-! The two-bond diagram of `claim:classical-BT`, lines 479–482.

`V p 4 2` is the fourth convolution power of the subcritical two-point function taken
with the two-step kernel. Its supremum is bounded by `A⁴ (I₄(0) - 2 I₃(0) + I₂(0))`,
which needs the frequency inversion of the double convolution: the crude route through
`∑ D^{*2} = 1` only gives `A⁴ I₄(0)`. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open WP2 (Site)
open scoped Classical ENNReal Topology

open private cpow_summable cpow_fourier fourier_of_even ae_mem_torus_punctured
  summable_conv J_nonneg J_summable J_neg Jpow_one conv_comm
  stepSymbol_continuous abs_stepSymbol_ae_lt_one abs_stepSymbol_le_one
  from MSF10.OdeBlock
open private tau_nonneg from MSF10.Subcritical
open private Jpow_nonneg from MSF10.InitialWeightIdentities
open private integrable_green_power mul_green_power_integrable integrable_cos_mul
  inverseFourier_real_eq greenSymbol_measurable green_nonneg greenIntegral_origin
  V_nonneg from MSF10.Continuation

/-- [PROVED] The Green identity behind the two-bond diagram:
`∫ ĵ² (1 - ĵ)^{-4} = I₄(0) - 2 I₃(0) + I₂(0)`. It is `ĵ² (1 - ĵ)^{-4} = (1 - ĵ)^{-4} -
2 (1 - ĵ)^{-3} + (1 - ĵ)^{-2}` away from the origin, which is a null set of the torus. -/
theorem torusIntegral_twoBond :
    torusIntegral (fun k => greenSymbol k ^ 4 * stepSymbol k ^ 2) =
      greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0 := by
  unfold torusIntegral
  have h4int : Integrable (fun k => greenSymbol k ^ 4) torusMeasure :=
    integrable_green_power (by norm_num)
  have h3int : Integrable (fun k => greenSymbol k ^ 3) torusMeasure :=
    integrable_green_power (by norm_num)
  have h2int : Integrable (fun k => greenSymbol k ^ 2) torusMeasure :=
    integrable_green_power (by norm_num)
  have h1int : Integrable (fun k => 2 * greenSymbol k ^ 3) torusMeasure := h3int.const_mul 2
  have hae : ∀ᵐ k ∂torusMeasure,
      greenSymbol k ^ 4 * stepSymbol k ^ 2 =
        greenSymbol k ^ 4 - 2 * greenSymbol k ^ 3 + greenSymbol k ^ 2 := by
    filter_upwards [abs_stepSymbol_ae_lt_one] with k hk
    have hne : (1 : ℝ) - stepSymbol k ≠ 0 := by
      intro h
      have h1 : stepSymbol k = 1 := by linarith only [h]
      rw [h1] at hk
      simpa using hk
    have hg : greenSymbol k = (1 - stepSymbol k)⁻¹ := rfl
    rw [hg]
    field_simp
    ring
  have hcongr : (∫ k, greenSymbol k ^ 4 * stepSymbol k ^ 2 ∂torusMeasure) =
      ∫ k, greenSymbol k ^ 4 - 2 * greenSymbol k ^ 3 + greenSymbol k ^ 2 ∂torusMeasure :=
    integral_congr_ae hae
  have hI4 : (∫ k, greenSymbol k ^ 4 ∂torusMeasure) = greenIntegral 4 0 0 := by
    rw [greenIntegral_origin (n := 4) (by norm_num) (t := 0)]
    simp [torusIntegral]
  have hI3 : (∫ k, greenSymbol k ^ 3 ∂torusMeasure) = greenIntegral 3 0 0 := by
    rw [greenIntegral_origin (n := 3) (by norm_num) (t := 0)]
    simp [torusIntegral]
  have hI2 : (∫ k, greenSymbol k ^ 2 ∂torusMeasure) = greenIntegral 2 0 0 := by
    rw [greenIntegral_origin (n := 2) (by norm_num) (t := 0)]
    simp [torusIntegral]
  rw [hcongr]
  calc (∫ k, greenSymbol k ^ 4 - 2 * greenSymbol k ^ 3 + greenSymbol k ^ 2 ∂torusMeasure)
      = (∫ k, greenSymbol k ^ 4 - 2 * greenSymbol k ^ 3 ∂torusMeasure) +
          ∫ k, greenSymbol k ^ 2 ∂torusMeasure := integral_add (h4int.sub h1int) h2int
    _ = ((∫ k, greenSymbol k ^ 4 ∂torusMeasure) - ∫ k, 2 * greenSymbol k ^ 3 ∂torusMeasure) +
          ∫ k, greenSymbol k ^ 2 ∂torusMeasure := by rw [integral_sub h4int h1int]
    _ = ((∫ k, greenSymbol k ^ 4 ∂torusMeasure) - 2 * ∫ k, greenSymbol k ^ 3 ∂torusMeasure) +
          ∫ k, greenSymbol k ^ 2 ∂torusMeasure := by rw [integral_const_mul]
    _ = _ := by rw [hI4, hI3, hI2]
/-- [PROVED] The Fourier transform of the two-step kernel is the square of the step symbol. -/
theorem fourier_Jpow_two (k : Frequency) :
    fourier (fun x => (Jpow 2 x : ℂ)) k = ((stepSymbol k) ^ 2 : ℂ) := by
  have hJJ : Jpow 2 = conv J J := by
    show conv (Jpow 1) J = conv J J
    rw [Jpow_one]
  have hJabs : Summable (fun x => |J x|) := by
    simpa only [Real.norm_eq_abs] using J_summable.norm
  have hJf : fourier (fun x => (J x : ℂ)) k = ((stepSymbol k : ℝ) : ℂ) := by
    rw [fourier_of_even J_neg]
    rfl
  rw [hJJ, fourierConvolution J J hJabs hJabs k, hJf]
  push_cast
  ring

/-- [PROVED] The Fourier transform of `V p 4 2` is `û⁴ ĵ²`, the fourth power of the
subcritical symbol times the square of the step symbol. -/
theorem V_four_two_fourier {p : ℝ} (hτ : Summable (tau p)) (k : Frequency) :
    fourier (fun y => (V p 4 2 y : ℂ)) k =
      (((fourierReal (tau p) k) ^ 4 * (stepSymbol k) ^ 2 : ℝ) : ℂ) := by
  have hp4 : Summable (fun x => |cpow (tau p) 4 x|) := by
    have h := (cpow_summable hτ (tau_nonneg p) 4)
    simpa only [abs_of_nonneg (h.2 _)] using h.1
  have hJ2 : Summable (fun x => |Jpow 2 x|) := by
    have hJJ : Jpow 2 = conv J J := by
      show conv (Jpow 1) J = conv J J
      rw [Jpow_one]
    have hs : Summable (fun x => |conv J J x|) := by
      simpa only [Real.norm_eq_abs] using
        (summable_conv J_summable J_summable J_nonneg J_nonneg).norm
    rw [hJJ]
    exact hs
  have hcpow : fourier (fun y => (cpow (tau p) 4 y : ℂ)) k =
      (((fourierReal (tau p) k) ^ 4 : ℝ) : ℂ) := by
    rw [cpow_fourier hτ (tau_nonneg p) 4, fourier_of_even (tau_even p)]
    push_cast
    ring
  have hV : V p 4 2 = conv (cpow (tau p) 4) (Jpow 2) := rfl
  rw [hV, fourierConvolution (cpow (tau p) 4) (Jpow 2) hp4 hJ2 k, hcpow,
    fourier_Jpow_two k]
  push_cast
  ring

/-- [PROVED] `claim:classical-BT`, line 480: the two-bond diagram is bounded by
`A⁴ (I₄(0) - 2 I₃(0) + I₂(0))`. Fourier inversion turns `V p 4 2` into the cosine
integral of `û⁴ ĵ²`, the infrared bound replaces `û` by `A ĵ`, and the Green identity
`torusIntegral_twoBond` evaluates the result. -/
theorem V_four_two_le {p : ℝ} (hp : p ∈ Ico pTwo pc)
    (hIR : ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k) (x : Site dd) :
    V p 4 2 x ≤ ((5 : ℝ) / 4 * alpha) ^ 4 *
      (greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0) := by
  have hp' : p ∈ Ioo (0 : ℝ) pc := ⟨(by norm_num [pTwo] : (0 : ℝ) < pTwo).trans_le hp.1, hp.2⟩
  have hτ : Summable (tau p) := subcritical_tau_summable hp'
  have hp4 : Summable (fun x => |cpow (tau p) 4 x|) := by
    have h := (cpow_summable hτ (tau_nonneg p) 4)
    simpa only [abs_of_nonneg (h.2 _)] using h.1
  have hJ2s : Summable (Jpow 2) := by
    have hJJ : Jpow 2 = conv J J := by
      show conv (Jpow 1) J = conv J J
      rw [Jpow_one]
    rw [hJJ]
    exact summable_conv J_summable J_summable J_nonneg J_nonneg
  have hVsum : Summable (fun y => ‖(V p 4 2 y : ℂ)‖) := by
    have hnn : ∀ x, 0 ≤ cpow (tau p) 4 x := fun x => (cpow_summable hτ (tau_nonneg p) 4).2 x
    have hs : Summable (conv (cpow (tau p) 4) (Jpow 2)) :=
      summable_conv (cpow_summable hτ (tau_nonneg p) 4).1 hJ2s hnn (Jpow_nonneg 2)
    have hV : V p 4 2 = conv (cpow (tau p) 4) (Jpow 2) := rfl
    have hs' : Summable (fun y => V p 4 2 y) := by rw [hV]; exact hs
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hs'.norm
  let u : Frequency → ℝ := fun k => (fourierReal (tau p) k) ^ 4 * (stepSymbol k) ^ 2
  have hVu : ∀ k, fourier (fun y => (V p 4 2 y : ℂ)) k = (u k : ℂ) :=
    fun k => V_four_two_fourier hτ k
  obtain ⟨hI, hinv⟩ := fourierInversion (fun y => (V p 4 2 y : ℂ)) hVsum
  rw [funext hVu] at hI hinv
  have hu : Integrable u torusMeasure := by
    simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hI.re
  have he : V p 4 2 x = torusIntegral (fun k => u k * Real.cos (phase k x)) := by
    have h := congrArg Complex.re (hinv x).symm
    simpa only [Complex.ofReal_re, inverseFourier_real_eq u hu] using h
  have hstepInt : Integrable (fun k => greenSymbol k ^ 4 * stepSymbol k ^ 2) torusMeasure :=
    mul_green_power_integrable (n := 4) (by norm_num)
      (stepSymbol_continuous.measurable.pow_const 2) (fun k => by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_stepSymbol_le_one k))
  have hcoef : ((5 : ℝ) / 4 * alpha) ^ 4 *
      (greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0) =
      ∫ k, ((5 : ℝ) / 4 * alpha) ^ 4 * (greenSymbol k ^ 4 * stepSymbol k ^ 2)
        ∂torusMeasure := by
    rw [← torusIntegral_twoBond]
    simp only [torusIntegral]
    rw [← integral_const_mul]
  rw [he, hcoef]
  unfold torusIntegral
  apply integral_mono_ae (integrable_cos_mul hu x) (hstepInt.const_mul _)
  filter_upwards [ae_mem_torus_punctured] with k hk
  have hu0 : 0 ≤ fourierReal (tau p) k := tau_fourier_nonneg hτ k
  have hA0 : (0 : ℝ) ≤ (5 / 4) * alpha := by norm_num [alpha]
  have hle : fourierReal (tau p) k ≤ (5 / 4) * alpha * greenSymbol k := by
    simpa only [abs_of_nonneg hu0] using hIR k hk.1 hk.2
  have hg0 : 0 ≤ greenSymbol k := green_nonneg k
  have hu4 : (fourierReal (tau p) k) ^ 4 ≤ (((5 : ℝ) / 4 * alpha) * greenSymbol k) ^ 4 :=
    pow_le_pow_left₀ hu0 hle 4
  calc u k * Real.cos (phase k x) ≤ u k := by
        apply mul_le_of_le_one_right
        · exact mul_nonneg (pow_nonneg hu0 4) (sq_nonneg _)
        · exact Real.cos_le_one _
    _ ≤ (((5 : ℝ) / 4 * alpha) * greenSymbol k) ^ 4 * (stepSymbol k) ^ 2 :=
        mul_le_mul_of_nonneg_right hu4 (sq_nonneg _)
    _ = ((5 : ℝ) / 4 * alpha) ^ 4 * (greenSymbol k ^ 4 * stepSymbol k ^ 2) := by ring

/-- [PROVED] The supremum form of the two-bond diagram bound, line 460. -/
theorem sSup_V_four_two_le {p : ℝ} (hp : p ∈ Ico pTwo pc)
    (hIR : ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k) :
    sSup (Set.range (V p 4 2)) ≤ ((5 : ℝ) / 4 * alpha) ^ 4 *
      (greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0) := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  exact V_four_two_le hp hIR x

end MSF10
