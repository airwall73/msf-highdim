import MSF10.JpowBridge

/-! The even-return estimate and series identity for the deleted-edge time bound. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open scoped Topology

open private greenIntegral_walk_series from MSF10.InitialWeightIdentities
open private greenIntegral_cos from MSF10.Continuation
open private boxMeasure periodBox periodMeasure periodMeasure_apply_real
  heatFactor heatFactor_neg_cos pow_symbol_le_heat continuous_walkSymbol
  continuous_integrable_period continuous_integrable_box walkSymbol
  from MSF10.PolygonBudget

/-- [PROVED] The return integral is the series of even walk returns with the binomial
coefficients of the fourth Green power. -/
theorem returnIntegral_eq_even_series :
    returnIntegral = ∑' n : ℕ, (Nat.choose (2 * n + 1) 3 : ℝ) * Jpow (2 * n) 0 := by
  obtain ⟨hs, he⟩ := greenIntegral_walk_series 3 2 (by decide) 0
  have hI : greenIntegral 4 2 0 = returnIntegral := by
    rw [greenIntegral_cos (by decide)]
    simp [returnIntegral, phase, mul_comm]
  rw [← hI, he]
  let f (t : ℕ) := ((t + 3).choose 3 : ℝ) * Jpow (t + 2) 0
  have heven : Summable (fun n : ℕ => f (2 * n)) :=
    hs.comp_injective (fun a b h => by omega)
  have hodd : Summable (fun n : ℕ => f (2 * n + 1)) :=
    hs.comp_injective (fun a b h => by omega)
  rw [show (∑' t, ((t + 3).choose 3 : ℝ) * Jpow (t + 2) 0) = ∑' t, f t from rfl,
    ← tsum_even_add_odd heven hodd]
  have hzero (n : ℕ) : f (2 * n + 1) = 0 := by
    simp [f, show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega, Subcritical.simple_return_odd]
  simp only [hzero, tsum_zero, add_zero]
  let g (n : ℕ) := ((2 * n + 1).choose 3 : ℝ) * Jpow (2 * n) 0
  have hsucc (n : ℕ) : f (2 * n) = g (n + 1) := by
    simp only [f, g, show 2 * (n + 1) = 2 * n + 2 by omega]
  simp_rw [hsucc] at heven
  have hg : Summable g := (summable_nat_add_iff 1).mp heven
  change _ = ∑' n, g n
  rw [hg.tsum_eq_zero_add, show g 0 = 0 by norm_num [g, Nat.choose]]
  simp only [zero_add, hsucc]

private theorem cos_le_quadratic_near_zero {t : ℝ} (ht : |t| ≤ 1) :
    (11 / 24 : ℝ) * t ^ 2 ≤ 1 - Real.cos t := by
  let x := |t| / 2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1 / 2 := by dsimp [x]; linarith
  have hcube : x ^ 3 ≤ x / 4 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx' 2) hx
    nlinarith only [h]
  have hsin : (23 / 24 : ℝ) * x ≤ Real.sin x := by
    linarith only [Real.sin_ge_sub_cube hx, hcube]
  have hsquare := pow_le_pow_left₀ (show 0 ≤ (23 / 24 : ℝ) * x by positivity) hsin 2
  rw [← Real.cos_abs, show |t| = 2 * x by dsimp [x]; ring, Real.cos_two_mul_eq_one_sub]
  have hxsq : x ^ 2 = t ^ 2 / 4 := by dsimp [x]; rw [div_pow, sq_abs]; norm_num
  nlinarith only [hsquare, hxsq, sq_nonneg x]

private theorem heat_tail_le {b : ℝ} (hb : 20 ≤ b) :
    Real.exp (-(b * (11 / 24))) ≤ 1 / (100 * Real.sqrt b) := by
  have hb₀ : 0 < b := by linarith
  have hs : Real.sqrt b ≤ b / 4 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hb₀.le]
    nlinarith only [mul_nonneg hb₀.le (show 0 ≤ b - 16 by linarith)]
  have hpow : 25 * b ≤ (b * (11 / 24)) ^ 5 / Nat.factorial 5 := by
    have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) hb 4
    norm_num [Nat.factorial] at ⊢
    nlinarith only [mul_le_mul_of_nonneg_right h4 hb₀.le, hb₀]
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    100 * Real.sqrt b ≤ 25 * b := by linarith only [hs]
    _ ≤ _ := hpow.trans (Real.pow_div_factorial_le_exp _ (by positivity) 5)

private theorem heatFactor_le_for_large_parameter {b : ℝ} (hb : 20 ≤ b) :
    (∫ t, heatFactor b t ∂periodMeasure) ≤ 4 / (9 * Real.sqrt b) := by
  let c : ℝ := 11 / 24
  let gaussian (t : ℝ) := Real.exp (-(b * c) * t ^ 2)
  have hb₀ : 0 < b := by linarith
  have hc : 0 < c := by norm_num [c]
  have hbc : 0 < b * c := by positivity
  have hg : Integrable gaussian volume := integrable_exp_neg_mul_sq hbc
  have hGaussian : (∫ t, gaussian t ∂periodMeasure) ≤ (3 / 7) / Real.sqrt b := by
    rw [periodMeasure_apply_real, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hg (Eventually.of_forall fun _ => (Real.exp_pos _).le))
      (by positivity)).trans ?_
    change (2 * Real.pi)⁻¹ * (∫ t, Real.exp (-(b * c) * t ^ 2)) ≤ _
    rw [integral_gaussian, le_div_iff₀ (Real.sqrt_pos.mpr hb₀)]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hb₀.le]
    have hcalc : ((2 * Real.pi)⁻¹) ^ 2 * (Real.pi / (b * c)) * b = 1 / (4 * Real.pi * c) := by
      field_simp [Real.pi_ne_zero, hb₀.ne', hc.ne']
      ring
    rw [hcalc, div_le_iff₀ (by positivity)]
    dsimp [c]
    nlinarith only [Real.pi_gt_three]
  have hmem : ∀ᵐ t ∂periodMeasure, t ∈ periodBox := by
    rw [periodMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
  have hdom : ∀ᵐ t ∂periodMeasure, heatFactor b t ≤ gaussian t + Real.exp (-(b * c)) := by
    filter_upwards [hmem] with t ht
    by_cases h : |t| ≤ 1
    · refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      have hcos := mul_le_mul_of_nonneg_left (cos_le_quadratic_near_zero h) hb₀.le
      dsimp [c] at hcos ⊢
      linarith only [hcos]
    · refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      have ht' : |t| ≤ Real.pi := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi zero_le_one ht' (le_of_not_ge h)
      rw [Real.cos_abs] at hcos
      have h1 := cos_le_quadratic_near_zero (t := 1) (by norm_num)
      have h := mul_le_mul_of_nonneg_left (show c ≤ 1 - Real.cos t by
        dsimp [c]; linarith only [hcos, h1]) hb₀.le
      linarith only [h]
  have hi : Integrable gaussian periodMeasure := continuous_integrable_period (by unfold gaussian; fun_prop)
  have hheat : Integrable (heatFactor b) periodMeasure :=
    continuous_integrable_period (by unfold heatFactor; fun_prop)
  have hle := integral_mono_ae hheat (hi.add (integrable_const _)) hdom
  change (∫ t, heatFactor b t ∂periodMeasure) ≤
    ∫ t, gaussian t + Real.exp (-(b * c)) ∂periodMeasure at hle
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul] at hle
  refine hle.trans ((add_le_add hGaussian (heat_tail_le hb)).trans ?_)
  rw [show 4 / (9 * Real.sqrt b) = (4 / 9) / Real.sqrt b by ring,
    show 1 / (100 * Real.sqrt b) = (1 / 100) / Real.sqrt b by ring, ← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

/-- [PROVED] The sharp return-tail estimate used by the deleted-edge certificate. -/
theorem even_walk_return_le {n : ℕ} (hn : 100 ≤ n) : Jpow (2 * n) 0 ≤ 2 / (n : ℝ) ^ 5 := by
  let b : ℝ := 2 * (n : ℝ) / 10
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 20 ≤ b := by dsimp [b]; linarith
  have hpos : 0 < b := by linarith
  have hc : Continuous (heatFactor b) := by unfold heatFactor; fun_prop
  rw [Subcritical.simple_return_even, PolygonBudget.evenReturn]
  have hcast : PolygonBudget.walkMoment 10 (2 * n) / (20 : ℝ) ^ (2 * n) =
      ∫ t, (walkSymbol t / 20) ^ (2 * n) ∂boxMeasure 10 := by
    simp [PolygonBudget.walkMoment, div_pow, integral_div]
  rw [hcast]
  calc
    _ ≤ ∫ t, (∏ i, heatFactor b (t i)) + ∏ i, Real.exp (b * (-Real.cos (t i) - 1)) ∂boxMeasure 10 := by
      apply integral_mono (continuous_integrable_box ((continuous_walkSymbol.div_const _).pow _))
        _ (pow_symbol_le_heat n)
      exact continuous_integrable_box ((continuous_finsetProd _ fun i _ =>
        hc.comp (continuous_apply i)).add (continuous_finsetProd _ fun i _ => by fun_prop))
    _ = 2 * (∫ t, heatFactor b t ∂periodMeasure) ^ 10 := by
      rw [integral_add]
      · simp only [boxMeasure]
        rw [integral_fintype_prod_eq_prod (f := fun _ t => heatFactor b t),
          integral_fintype_prod_eq_prod (f := fun _ t => Real.exp (b * (-Real.cos t - 1)))]
        simp only [heatFactor_neg_cos, Finset.prod_const, Finset.card_univ, Fintype.card_fin, two_mul]
      · exact continuous_integrable_box (continuous_finsetProd _ fun i _ => hc.comp (continuous_apply i))
      · exact continuous_integrable_box (continuous_finsetProd _ fun _ _ => by fun_prop)
    _ ≤ 2 * (4 / (9 * Real.sqrt b)) ^ 10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le)
        (heatFactor_le_for_large_parameter hb) _) (by norm_num)
    _ = 2 * ((80 / 81 : ℝ) / n) ^ 5 := by
      rw [show 10 = 2 * 5 by decide, pow_mul, div_pow _ _ 2, mul_pow _ _ 2, Real.sq_sqrt hpos.le]
      congr 2
      dsimp [b]
      ring
    _ ≤ _ := by
      rw [div_pow, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      norm_num

end MSF10
