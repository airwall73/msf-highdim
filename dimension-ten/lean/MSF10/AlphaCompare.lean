import MSF10.RussoIncrement
import MSF10.InitialWeightIdentities
import MSF10.Invasion

/-! The convolution comparison behind the bar ceiling of `claim:classical-BT`.

`τ_{p₂} ≤ α G` gives `τ_{p₂}^{*3} ≤ α³ I₃` pointwise. Formally this is a termwise comparison
of two lattice series, so it needs the Green convolutions to converge. This module isolates
that as the only input: everything else is proved here. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open WP2 (Site)
open scoped Classical ENNReal Topology

open private cpow_summable from MSF10.OdeBlock
open private tau_nonneg from MSF10.Subcritical
open private G_nonneg from MSF10.InitialWeightIdentities
open private summable_conv_term from MSF10.OdeBlock
open private conv_delta_left from MSF10.OdeBlock
open private conv_square_bound from MSF10.Invasion

/-- The one-fold convolution power is the kernel itself. -/
private theorem cpow_one (f : Site dd → ℝ) : cpow f 1 = f := conv_delta_left f

/-- The two-fold convolution power is the convolution square. -/
private theorem cpow_two (f : Site dd → ℝ) : cpow f 2 = conv f f := by
  show conv (cpow f 1) f = conv f f
  rw [cpow_one]

/-- [PROVED] The convolution comparison: if the Green convolutions converge pointwise, then
the cube of the subcritical two-point function is at most `α³` times the third Green power. -/
theorem cpow_three_le_alpha_cpow_G (hpc : pTwo < pc)
    (htau : ∀ x, tau pTwo x ≤ alpha * G x)
    (hG2 : ∀ x, Summable (fun y => G (x - y) * G y))
    (hG3 : ∀ x, Summable (fun y => cpow G 2 (x - y) * G y))
    (x : Site dd) : cpow (tau pTwo) 3 x ≤ alpha ^ 3 * cpow G 3 x := by
  have hp0 : (0 : ℝ) < pTwo := by norm_num [pTwo]
  have hτ : Summable (tau pTwo) := subcritical_tau_summable ⟨hp0, hpc⟩
  have hτ2 : Summable (cpow (tau pTwo) 2) := (cpow_summable hτ (tau_nonneg pTwo) 2).1
  have hτ2n : ∀ x, 0 ≤ cpow (tau pTwo) 2 x := (cpow_summable hτ (tau_nonneg pTwo) 2).2
  have hGn : ∀ x, 0 ≤ G x := G_nonneg
  have hG1n : ∀ x, 0 ≤ cpow G 1 x := cpow_nonneg_of_nonneg hGn 1
  have hG2n : ∀ x, 0 ≤ cpow G 2 x := cpow_nonneg_of_nonneg hGn 2
  have hα0 : (0 : ℝ) ≤ alpha := by norm_num [alpha]
  -- the two-fold comparison
  have step1 (z : Site dd) : cpow (tau pTwo) 2 z ≤ alpha ^ 2 * cpow G 2 z := by
    have hLHS : Summable (fun y => tau pTwo (z - y) * tau pTwo y) :=
      summable_conv_term hτ hτ (tau_nonneg pTwo) (tau_nonneg pTwo) z
    have hRHS : Summable (fun y => (alpha * G (z - y)) * (alpha * G y)) := by
      have h := (hG2 z).mul_left (alpha * alpha)
      refine h.congr fun y => ?_
      ring
    have hle (y : Site dd) : tau pTwo (z - y) * tau pTwo y ≤
        (alpha * G (z - y)) * (alpha * G y) :=
      mul_le_mul (htau _) (htau _) (tau_nonneg pTwo y) (mul_nonneg hα0 (hGn _))
    rw [cpow_two (tau pTwo), cpow_two G]
    calc ∑' y, tau pTwo (z - y) * tau pTwo y
        ≤ ∑' y, (alpha * G (z - y)) * (alpha * G y) := hLHS.tsum_le_tsum hle hRHS
      _ = alpha ^ 2 * ∑' y, G (z - y) * G y := by
          rw [← tsum_mul_left]
          exact tsum_congr fun y => by ring
  -- the three-fold comparison
  have hLHS3 : Summable (fun y => cpow (tau pTwo) 2 (x - y) * tau pTwo y) :=
    summable_conv_term hτ2 hτ hτ2n (tau_nonneg pTwo) x
  have hRHS3 : Summable (fun y => (alpha ^ 2 * cpow G 2 (x - y)) * (alpha * G y)) := by
    have h := (hG3 x).mul_left (alpha ^ 2 * alpha)
    refine h.congr fun y => ?_
    ring
  have hle3 (y : Site dd) : cpow (tau pTwo) 2 (x - y) * tau pTwo y ≤
      (alpha ^ 2 * cpow G 2 (x - y)) * (alpha * G y) :=
    mul_le_mul (step1 _) (htau y) (tau_nonneg pTwo y) (mul_nonneg (pow_nonneg hα0 2) (hG2n _))
  have hconv3 : cpow (tau pTwo) 3 x = ∑' y, cpow (tau pTwo) 2 (x - y) * tau pTwo y := rfl
  have hGconv3 : cpow G 3 x = ∑' y, cpow G 2 (x - y) * G y := rfl
  rw [hconv3, hGconv3]
  calc ∑' y, cpow (tau pTwo) 2 (x - y) * tau pTwo y
      ≤ ∑' y, (alpha ^ 2 * cpow G 2 (x - y)) * (alpha * G y) :=
        hLHS3.tsum_le_tsum hle3 hRHS3
    _ = alpha ^ 3 * ∑' y, cpow G 2 (x - y) * G y := by
        rw [← tsum_mul_left]
        exact tsum_congr fun y => by ring

/-! ## The Green convolutions converge, from square summability -/

/-- [PROVED] Square summability of the Green kernel makes its convolution with itself converge
at every point; this is the Cauchy–Schwarz case of `conv_square_bound`. -/
theorem green_conv_summable {f g : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hsf : Summable (fun x => f x ^ 2)) (hsg : Summable (fun x => g x ^ 2)) (x : Site dd) :
    Summable (fun y => f (x - y) * g y) :=
  (conv_square_bound hf hg hsf hsg x).1

/-- [PROVED] The convolution comparison, now from the two square summabilities alone. -/
theorem cpow_three_le_alpha_cpow_G_of_square (hpc : pTwo < pc)
    (htau : ∀ x, tau pTwo x ≤ alpha * G x)
    (hG : Summable (fun x => G x ^ 2))
    (hG2 : Summable (fun x => cpow G 2 x ^ 2))
    (x : Site dd) : cpow (tau pTwo) 3 x ≤ alpha ^ 3 * cpow G 3 x :=
  cpow_three_le_alpha_cpow_G hpc htau
    (fun z => green_conv_summable G_nonneg G_nonneg hG hG z)
    (fun z => green_conv_summable (cpow_nonneg_of_nonneg G_nonneg 2) G_nonneg hG2 hG z) x

/-! ## Positivity of the Green return integral and square summability -/

open private greenIntegral_eq_cpow from MSF10.InitialWeightIdentities
open private greenIntegral_symmetric greenSymbol_measurable green_nonneg integrable_green_power
  greenIntegral_origin from MSF10.Continuation
open private abs_stepSymbol_ae_lt_one from MSF10.OdeBlock

/-- [PROVED] The second Green return integral is positive: it is the integral of
`(1 - ĵ)^{-2}`, whose integrand is positive except at the origin, a null set. -/
theorem greenIntegral_two_pos : 0 < greenIntegral 2 0 0 := by
  rw [greenIntegral_origin (n := 2) (by norm_num) (t := 0)]
  simp only [torusIntegral, pow_zero, mul_one]
  have hnn : ∀ k, 0 ≤ greenSymbol k ^ 2 := fun k => sq_nonneg _
  have hint : Integrable (fun k => greenSymbol k ^ 2) torusMeasure :=
    integrable_green_power (by norm_num)
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hmeas : MeasurableSet (Function.support (fun k => greenSymbol k ^ 2)) :=
    (greenSymbol_measurable.pow_const 2) (measurableSet_singleton 0).compl
  have hsupp : ∀ᵐ k ∂torusMeasure, k ∈ Function.support (fun k => greenSymbol k ^ 2) := by
    filter_upwards [abs_stepSymbol_ae_lt_one] with k hk
    have hne : (1 : ℝ) - stepSymbol k ≠ 0 := by
      intro h
      have h1 : stepSymbol k = 1 := by linarith only [h]
      rw [h1] at hk
      simp at hk
    simp only [Function.mem_support, ne_eq, greenSymbol]
    exact pow_ne_zero 2 (inv_ne_zero hne)
  have hcompl : torusMeasure (Function.support (fun k => greenSymbol k ^ 2))ᶜ = 0 :=
    MeasureTheory.ae_iff.mp hsupp
  have hstep := MeasureTheory.measure_compl hmeas (measure_ne_top (μ := torusMeasure) _)
  rw [hcompl, MeasureTheory.measure_univ] at hstep
  have hle : torusMeasure (Function.support (fun k => greenSymbol k ^ 2)) ≤ 1 := by
    rw [← MeasureTheory.measure_univ (μ := torusMeasure)]
    exact measure_mono (Set.subset_univ _)
  have hge : (1 : ℝ≥0∞) ≤ torusMeasure (Function.support (fun k => greenSymbol k ^ 2)) :=
    tsub_eq_zero_iff_le.mp hstep.symm
  have h1 : torusMeasure (Function.support (fun k => greenSymbol k ^ 2)) = 1 :=
    le_antisymm hle hge
  rw [h1]
  exact one_pos

/-- [PROVED] A family whose sum is nonzero converges: Lean's `tsum` is zero on divergent
families, so a nonzero value certifies convergence. This is the bridge the diagonal arguments
below use. -/
theorem summable_of_tsum_ne_zero {f : Site dd → ℝ} (h : (∑' x, f x) ≠ 0) : Summable f := by
  by_contra hs
  exact h (tsum_eq_zero_of_not_summable hs)
/-- [PROVED] The Green kernel is square-summable. It is the diagonal of the second Green
convolution: `Σ_y G(y)² = (G * G)(0) = I₂(0)`, and a nonnegative family has junk sum zero
exactly when it diverges. -/
theorem summable_G_square : Summable (fun y : Site dd => G y ^ 2) := by
  have hcpow : cpow G 2 0 = ∑' y : Site dd, G (-y) * G y := by
    show conv (cpow G 1) G 0 = _
    rw [show cpow G 1 = G from conv_delta_left G]
    simp only [conv, zero_sub]
  have hEq : cpow G 2 0 = greenIntegral 2 0 0 :=
    (congrFun (greenIntegral_eq_cpow (j := 1) (by decide)) 0).symm
  have hpos : 0 < ∑' y : Site dd, G (-y) * G y := by
    rw [← hcpow, hEq]
    exact greenIntegral_two_pos
  have hsumm : Summable (fun y : Site dd => G (-y) * G y) :=
    summable_of_tsum_ne_zero hpos.ne'
  have heven : ∀ y : Site dd, G (-y) = G y := by
    intro y
    have hG : greenIntegral 1 0 = G := by
      rw [greenIntegral_eq_cpow (j := 0) (by decide)]
      exact cpow_one G
    have hsym := greenIntegral_symmetric (n := 1) (by norm_num) y
      (1 : Equiv.Perm (Fin dd)) (fun _ => true)
    rw [hG] at hsym
    have harg : signedPermutation y (1 : Equiv.Perm (Fin dd)) (fun _ => true) = -y := by
      funext i
      simp [signedPermutation]
    rw [harg] at hsym
    exact hsym
  have hcongr : (fun y : Site dd => G (-y) * G y) = fun y => G y ^ 2 := by
    funext y
    rw [heven y, sq]
  rwa [hcongr] at hsumm

/-- [PROVED] Every Green return integral up to the fourth is positive: it is the integral of
`(1 - ĵ)^{-n}`, whose integrand is nonnegative, integrable, and positive almost everywhere. -/
theorem greenIntegral_pos {n : ℕ} (hn : 1 ≤ n) (hn4 : n ≤ 4) : 0 < greenIntegral n 0 0 := by
  rw [greenIntegral_origin (n := n) hn4 (t := 0)]
  simp only [torusIntegral, pow_zero, mul_one]
  have hnn : ∀ k, 0 ≤ greenSymbol k ^ n := fun k => pow_nonneg (green_nonneg k) n
  have hint : Integrable (fun k => greenSymbol k ^ n) torusMeasure := integrable_green_power hn4
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hmeas : MeasurableSet (Function.support (fun k => greenSymbol k ^ n)) :=
    (greenSymbol_measurable.pow_const n) (measurableSet_singleton 0).compl
  have hsupp : ∀ᵐ k ∂torusMeasure, k ∈ Function.support (fun k => greenSymbol k ^ n) := by
    filter_upwards [abs_stepSymbol_ae_lt_one] with k hk
    have hne : (1 : ℝ) - stepSymbol k ≠ 0 := by
      intro h
      have h1 : stepSymbol k = 1 := by linarith only [h]
      rw [h1] at hk
      simp at hk
    simp only [Function.mem_support, ne_eq, greenSymbol]
    exact pow_ne_zero n (inv_ne_zero hne)
  have hcompl : torusMeasure (Function.support (fun k => greenSymbol k ^ n))ᶜ = 0 :=
    MeasureTheory.ae_iff.mp hsupp
  have hstep := MeasureTheory.measure_compl hmeas (measure_ne_top (μ := torusMeasure) _)
  rw [hcompl, MeasureTheory.measure_univ] at hstep
  have hle : torusMeasure (Function.support (fun k => greenSymbol k ^ n)) ≤ 1 := by
    rw [← MeasureTheory.measure_univ (μ := torusMeasure)]
    exact measure_mono (Set.subset_univ _)
  have hge : (1 : ℝ≥0∞) ≤ torusMeasure (Function.support (fun k => greenSymbol k ^ n)) :=
    tsub_eq_zero_iff_le.mp hstep.symm
  have h1 : torusMeasure (Function.support (fun k => greenSymbol k ^ n)) = 1 :=
    le_antisymm hle hge
  rw [h1]
  exact one_pos

end MSF10