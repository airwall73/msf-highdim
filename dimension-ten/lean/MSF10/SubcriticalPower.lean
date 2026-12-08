import MSF10.Summability

/-! The pointwise bound on convolution powers of the subcritical two-point function.

This is the estimate of `claim:coefficient-to-Fourier` used by the classical triangle
argument. It lives below the assembly so that both the assembly and the triangle module
can use it. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open WP2 (Site)
open scoped Classical ENNReal Topology

open private cpow_summable cpow_fourier fourier_of_even ae_mem_torus_punctured
  from MSF10.OdeBlock
open private tau_nonneg from MSF10.Subcritical
open private integrable_green_power integrable_cos_mul inverseFourier_real_eq
  from MSF10.Continuation

/-- [PROVED] `claim:coefficient-to-Fourier` as a pointwise bound: the `n`-fold convolution
power of the subcritical two-point function is at most `Aⁿ` times the Green return integral,
with `A = (5/4) α`. Fourier inversion turns the left side into a cosine integral and the
infrared bound bounds the symbol. -/
theorem subcritical_power_le {p : ℝ} (hτ : Summable (tau p)) {n : ℕ} (hn : n ≤ 4)
    (hIR : ∀ k ∈ torusBox, k ≠ 0 → |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k)
    (x : Site dd) :
    cpow (tau p) n x ≤ ((5 / 4) * alpha) ^ n * torusIntegral (fun k => greenSymbol k ^ n) := by
  let u : Frequency → ℝ := fun k => fourierReal (tau p) k ^ n
  have hPower := cpow_summable hτ (tau_nonneg p) n
  have hFourier (k : Frequency) : fourier (fun y => (cpow (tau p) n y : ℂ)) k = (u k : ℂ) := by
    rw [cpow_fourier hτ (tau_nonneg p), fourier_of_even (tau_even p)]
    simp [u]
  obtain ⟨hI, hinv⟩ := fourierInversion (fun y => (cpow (tau p) n y : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_of_nonneg (hPower.2 _)] using hPower.1)
  rw [funext hFourier] at hI hinv
  have hu : Integrable u torusMeasure := by
    simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hI.re
  have he : cpow (tau p) n x = torusIntegral (fun k => u k * Real.cos (phase k x)) := by
    have h := congrArg Complex.re (hinv x).symm
    simpa only [Complex.ofReal_re, inverseFourier_real_eq u hu] using h
  rw [he]
  unfold torusIntegral
  rw [← integral_const_mul]
  apply integral_mono_ae (integrable_cos_mul hu x) ((integrable_green_power hn).const_mul _)
  filter_upwards [ae_mem_torus_punctured] with k hk
  have hu₀ : 0 ≤ u k := pow_nonneg (tau_fourier_nonneg hτ k) _
  calc
    _ ≤ u k := mul_le_of_le_one_right hu₀ (Real.cos_le_one _)
    _ ≤ _ := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (tau_fourier_nonneg hτ k)
      simpa only [abs_of_nonneg (tau_fourier_nonneg hτ k)] using hIR k hk.1 hk.2

end MSF10
