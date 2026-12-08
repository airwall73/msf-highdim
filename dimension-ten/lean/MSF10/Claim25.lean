import MSF10.GreenLayer
import MSF10.QuadratureBound
import MSF10.BondCount
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The Green integral's Bessel product representation and the arithmetic claim. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open WP2 (Site)
open scoped Classical Topology

open private besselI from MSF10.Statements
open private boxMeasure periodMeasure coordinateCharacter_add coordinateCharacter_integral
  coordinateCharacter_sum continuous_coordinateCharacter continuous_integrable_period
  continuous_integrable_box latticeCharacter coordinateCharacter walkSymbol from MSF10.PolygonBudget
open private torusMeasure_eq character_eq_latticeCharacter stepSymbol_eq
  stepSymbol_continuous abs_stepSymbol_ae_lt_one from MSF10.OdeBlock
open private greenIntegral_cos integrable_green_power from MSF10.Continuation

private def expCoeff (b : ℝ) (j : ℕ) : ℝ := (b / 2) ^ j / j.factorial

private theorem coordinateCharacter_norm (a : ℤ) (t : ℝ) : ‖coordinateCharacter a t‖ = 1 := by
  unfold coordinateCharacter
  rw [Complex.norm_exp]
  simp

private theorem coordinateCharacter_nat_mul (a : ℤ) (j : ℕ) (t : ℝ) :
    coordinateCharacter (a * j) t = coordinateCharacter a t ^ j := by
  unfold coordinateCharacter
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem exp_coordinate_series (b : ℝ) (a : ℤ) (t : ℝ) :
    HasSum (fun j : ℕ => (expCoeff b j : ℂ) * coordinateCharacter (a * j) t)
      (Complex.exp ((b / 2 : ℝ) * coordinateCharacter a t)) := by
  rw [Complex.exp_eq_exp_ℂ]
  convert NormedSpace.expSeries_div_hasSum_exp ((b / 2 : ℝ) * coordinateCharacter a t) using 1
  funext j
  rw [coordinateCharacter_nat_mul, expCoeff, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_pow]
  ring

private theorem coordinate_heat_series (a : ℤ) (b t : ℝ) :
    (Real.exp (b * Real.cos t) : ℂ) * coordinateCharacter (-a) t =
      ∑' p : ℕ × ℕ, ((expCoeff b p.1 * expCoeff b p.2 : ℝ) : ℂ) *
        coordinateCharacter ((p.1 : ℤ) - p.2 - a) t := by
  have hnorm (s : ℤ) : Summable (fun j : ℕ => ‖(expCoeff b j : ℂ) * coordinateCharacter (s * j) t‖) := by
    simp only [norm_mul, coordinateCharacter_norm, mul_one, Complex.norm_real, expCoeff,
      Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    exact Real.summable_pow_div_factorial _
  have hexp : (Real.exp (b * Real.cos t) : ℂ) =
      Complex.exp ((b / 2 : ℝ) * coordinateCharacter 1 t) *
      Complex.exp ((b / 2 : ℝ) * coordinateCharacter (-1) t) := by
    rw [← Complex.exp_add, Complex.ofReal_exp, ← mul_add, coordinateCharacter_sum]
    congr 1
    push_cast
    ring
  rw [hexp, ← (exp_coordinate_series b 1 t).tsum_eq, ← (exp_coordinate_series b (-1) t).tsum_eq,
    tsum_mul_tsum_of_summable_norm (hnorm 1) (hnorm (-1)), ← tsum_mul_right]
  apply tsum_congr
  intro p
  rw [Complex.ofReal_mul, sub_eq_add_neg, sub_eq_add_neg, coordinateCharacter_add, coordinateCharacter_add]
  simp only [one_mul, neg_one_mul]
  ring

private theorem bessel_series_from_pairs (a : ℤ) (b : ℝ) :
    (∑' p : ℕ × ℕ, if (p.1 : ℤ) - p.2 = a then expCoeff b p.1 * expCoeff b p.2 else 0) =
      besselI a.natAbs b := by
  let S : Set (ℕ × ℕ) := {p | (p.1 : ℤ) - p.2 = a}
  have hS (p : ℕ × ℕ) : S.indicator (fun p => expCoeff b p.1 * expCoeff b p.2) p =
      (if (p.1 : ℤ) - p.2 = a then expCoeff b p.1 * expCoeff b p.2 else 0) := by
    simp only [S, Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [← hS]
  rw [← tsum_subtype S]
  let shift (j : ℕ) : ℕ × ℕ := (j + a.toNat, j + (-a).toNat)
  have hshift (j : ℕ) : shift j ∈ S := by
    change (↑(j + a.toNat : ℕ) : ℤ) - ↑(j + (-a).toNat : ℕ) = a
    omega
  let e : ℕ ≃ S :=
    { toFun := fun j => ⟨shift j, hshift j⟩
      invFun := fun p => min p.val.1 p.val.2
      left_inv := fun j => by dsimp [shift]; omega
      right_inv := fun p => by
        have hp : (p.val.1 : ℤ) - p.val.2 = a := p.property
        apply Subtype.ext
        apply Prod.ext <;> dsimp only [shift] <;> omega }
  rw [← e.tsum_eq]
  apply tsum_congr
  intro j
  change expCoeff b (j + a.toNat) * expCoeff b (j + (-a).toNat) = _
  have hmul (m n : ℕ) : expCoeff b m * expCoeff b n =
      (b / 2) ^ (m + n) / ((m.factorial : ℝ) * n.factorial) := by
    rw [expCoeff, expCoeff, pow_add, div_mul_div_comm]
  by_cases ha : 0 ≤ a
  · rw [show (-a).toNat = 0 by omega, show a.toNat = a.natAbs by omega, add_zero, hmul]
    rw [show j + a.natAbs + j = 2 * j + a.natAbs by omega,
      mul_comm (Nat.factorial (j + a.natAbs) : ℝ) (Nat.factorial j : ℝ)]
  · rw [show a.toNat = 0 by omega, show (-a).toNat = a.natAbs by omega, add_zero, hmul]
    rw [show j + (j + a.natAbs) = 2 * j + a.natAbs by omega]

private theorem coordinate_heat_coefficient (a : ℤ) (b : ℝ) :
    (∫ t, (Real.exp (b * (Real.cos t - 1)) : ℂ) * coordinateCharacter (-a) t ∂periodMeasure) =
      ((Real.exp (-b) * besselI a.natAbs b : ℝ) : ℂ) := by
  have hsplit (t : ℝ) : b * (Real.cos t - 1) = -b + b * Real.cos t := by ring
  simp_rw [hsplit, Real.exp_add, Complex.ofReal_mul, mul_assoc, integral_const_mul]
  congr 1
  let term (p : ℕ × ℕ) (t : ℝ) : ℂ :=
    (expCoeff b p.1 * expCoeff b p.2 : ℝ) * coordinateCharacter ((p.1 : ℤ) - p.2 - a) t
  have hi (p : ℕ × ℕ) : Integrable (term p) periodMeasure :=
    continuous_integrable_period (continuous_const.mul (continuous_coordinateCharacter _))
  have hnorm (p : ℕ × ℕ) : (∫ t, ‖term p t‖ ∂periodMeasure) =
      |expCoeff b p.1| * |expCoeff b p.2| := by
    simp [term, coordinateCharacter_norm, Complex.norm_real, Real.norm_eq_abs, probReal_univ]
  have hsum : Summable (fun j => |expCoeff b j|) := by
    simpa only [expCoeff, abs_div, abs_pow, Nat.abs_cast] using Real.summable_pow_div_factorial |b / 2|
  have hsplitSum := integral_tsum_of_summable_integral_norm hi (by
    simp_rw [hnorm]
    exact hsum.mul_of_nonneg hsum (fun _ => abs_nonneg _) (fun _ => abs_nonneg _))
  simp_rw [coordinate_heat_series a b]
  change (∫ t, ∑' p, term p t ∂periodMeasure) = _
  rw [← hsplitSum, ← bessel_series_from_pairs, Complex.ofReal_tsum]
  apply tsum_congr
  intro p
  simp only [term, integral_const_mul, coordinateCharacter_integral, sub_eq_zero]
  split <;> simp [*]

private theorem heat_kernel_product (x : Site dd) (t : ℝ) :
    (∫ k, Real.exp (-(1 - stepSymbol k) * t) * Real.cos (phase k x) ∂torusMeasure) =
      ∏ i : Fin dd, (Real.exp (-t / 10) * besselI (x i).natAbs (t / 10)) := by
  let f (i : Fin dd) (v : ℝ) : ℂ :=
    (Real.exp ((t / 10) * (Real.cos v - 1)) : ℂ) * coordinateCharacter (-x i) v
  have hprod (k : Frequency) :
      (Real.exp (-(1 - stepSymbol k) * t) : ℂ) * character (-k) x = ∏ i, f i (k i) := by
    have hchar : character (-k) x = character k (-x) := by simp [character, phase, Pi.neg_apply]
    rw [hchar, character_eq_latticeCharacter, latticeCharacter]
    simp only [f, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, Pi.neg_apply]
    congr 3
    simp only [stepSymbol_eq, walkSymbol, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, dd]
    ring
  have hi : Integrable (fun k : Frequency => ∏ i, f i (k i)) torusMeasure := by
    rw [torusMeasure_eq]
    apply continuous_integrable_box
    apply continuous_finsetProd
    intro i _
    exact (by fun_prop : Continuous (fun k : Frequency =>
      (Real.exp ((t / 10) * (Real.cos (k i) - 1)) : ℂ))).mul
      ((continuous_coordinateCharacter _).comp (continuous_apply i))
  have hre (k : Frequency) : (∏ i, f i (k i)).re =
      Real.exp (-(1 - stepSymbol k) * t) * Real.cos (phase k x) := by
    rw [← hprod, Complex.re_ofReal_mul, character, Complex.exp_re]
    simp [phase, Finset.sum_neg_distrib]
  simp_rw [← hre, ← RCLike.re_eq_complex_re, integral_re hi, torusMeasure_eq, boxMeasure,
    integral_fintype_prod_eq_prod f]
  simp only [f, coordinate_heat_coefficient, ← Complex.ofReal_prod, RCLike.re_eq_complex_re, Complex.ofReal_re]
  congr 1
  funext i
  rw [neg_div]

private theorem gamma_heat_integral (m : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), (t ^ m / m.factorial) * Real.exp (-(r * t))) = r⁻¹ ^ (m + 1) := by
  have harg : 0 < (m : ℝ) + 1 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi harg hr
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast,
    one_div] at h
  simp_rw [Real.rpow_natCast] at h
  simp_rw [div_mul_eq_mul_div, integral_div, h, Nat.succ_eq_add_one]
  exact mul_div_cancel_right₀ _ (by positivity)

/-- [PROVED] The Green integral is the Laplace integral of the product of the ten
coordinate heat kernels, each given by its Bessel power series. -/
theorem greenIntegral_bessel (n : ℕ) (hn : 1 ≤ n) (hn₄ : n ≤ 4) (x : Site dd) :
    greenIntegral n 0 x =
      ∫ t in Ioi (0 : ℝ), (t ^ (n - 1) / (n - 1).factorial) *
        ∏ i : Fin dd, (Real.exp (-t / 10) * besselI (x i).natAbs (t / 10)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let weight (t : ℝ) : ℝ := t ^ (n - 1) / (n - 1).factorial
  let kernel (k : Frequency) (t : ℝ) : ℝ := weight t * Real.exp (-(1 - stepSymbol k) * t)
  let integrand (k : Frequency) (t : ℝ) : ℝ := kernel k t * Real.cos (phase k x)
  have hweight : Continuous weight := by unfold weight; fun_prop
  have hstep := stepSymbol_continuous
  have hkernel : Continuous (Function.uncurry kernel) := by
    unfold Function.uncurry kernel
    fun_prop (disch := assumption)
  have hnonneg (k : Frequency) : ∀ᵐ t ∂μ, 0 ≤ kernel k t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    dsimp [kernel, weight]
    exact mul_nonneg (div_nonneg (pow_nonneg ht.le _) (Nat.cast_nonneg _)) (Real.exp_nonneg _)
  have hgamma : ∀ᵐ k ∂torusMeasure, (∫ t, kernel k t ∂μ) = greenSymbol k ^ n := by
    filter_upwards [abs_stepSymbol_ae_lt_one] with k hk
    have hr : 0 < 1 - stepSymbol k := by linarith [(abs_lt.mp hk).2]
    simpa only [kernel, μ, weight, neg_mul, greenSymbol, Nat.sub_add_cancel hn] using
      gamma_heat_integral (n - 1) hr
  have hiKernel : Integrable (Function.uncurry kernel) (torusMeasure.prod μ) := by
    apply (integrable_prod_iff hkernel.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [abs_stepSymbol_ae_lt_one, hgamma] with k hk hΓ
      have hpos : 0 < 1 - stepSymbol k := by linarith [(abs_lt.mp hk).2]
      apply Integrable.of_integral_ne_zero
      change (∫ t, kernel k t ∂μ) ≠ 0
      rw [hΓ]
      exact pow_ne_zero _ (inv_ne_zero hpos.ne')
    · refine (integrable_green_power hn₄).congr ?_
      filter_upwards [hgamma] with k hk
      rw [← hk]
      apply integral_congr_ae
      filter_upwards [hnonneg k] with t ht
      exact (Real.norm_of_nonneg ht).symm
  have hi : Integrable (Function.uncurry integrand) (torusMeasure.prod μ) := by
    apply hiKernel.mono
    · have hcos : Continuous (fun k : Frequency => Real.cos (phase k x)) := by unfold phase; fun_prop
      exact (hkernel.mul (hcos.comp continuous_fst)).aestronglyMeasurable
    · exact Eventually.of_forall fun p => by
        change ‖kernel p.1 p.2 * Real.cos (phase p.1 x)‖ ≤ ‖kernel p.1 p.2‖
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hswap := integral_integral_swap hi
  rw [greenIntegral_cos hn₄]
  simp only [pow_zero, mul_one, torusIntegral]
  calc
    _ = ∫ k, ∫ t, integrand k t ∂μ ∂torusMeasure := by
      apply integral_congr_ae
      filter_upwards [hgamma] with k hk
      simp only [integrand, integral_mul_const, hk]
    _ = ∫ t in Ioi (0 : ℝ), ∫ k, integrand k t ∂torusMeasure := hswap
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun t => ?_
      simp only [integrand, kernel, mul_assoc, integral_const_mul, heat_kernel_product, weight]

/-- [PROVED] The Bessel formula, quadrature estimate, layer recurrence and
short-walk count give the arithmetic appendix statement. -/
theorem claim25_proved : claim25 :=
  ⟨fun n hn hn₄ => ⟨greenIntegral_bessel n hn hn₄, quadratureErrorBound_lt n hn hn₄,
    greenIntegral_layer n hn hn₄⟩, greenIntegral_zero_eq_Jpow, claim25_bondAvoidingCount⟩

end MSF10
