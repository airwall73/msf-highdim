import MSF10.Claim21Regularity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth periodic cutoffs for the critical quotient. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

open private sq_frequencyNorm frequencyNorm_nonneg coordDerivIter_at coordDerivIter_zero
  frequencyNorm_pos norm_le_frequencyNorm TorusPeriodic.reduceToBox contDiff_coordDerivIter axisMap axisMap_apply
  from MSF10.Claim21Regularity
open private ae_mem_torus_punctured from MSF10.OdeBlock
open private sixDerivativeCutoffError from MSF10.Statements

private def cutoffEnergy (k : Frequency) : ℝ := ∑ i, (1 - Real.cos (k i))

private def cutoffArgument (η : ℝ) (k : Frequency) : ℝ := (4 / η ^ 2) * cutoffEnergy k - 2

private def periodicCutoff (η : ℝ) (k : Frequency) : ℝ := Real.smoothTransition (cutoffArgument η k)

private theorem cutoffEnergy_periodic : TorusPeriodic cutoffEnergy := by
  intro i k
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp [Pi.add_apply, Real.cos_add_two_pi]
  · simp [Pi.add_apply, h]

private theorem cutoffEnergy_le (k : Frequency) : cutoffEnergy k ≤ frequencyNorm k ^ 2 / 2 := by
  rw [sq_frequencyNorm, Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => by linarith [Real.one_sub_sq_div_two_le_cos (x := k i)]

private theorem le_cutoffEnergy {k : Frequency} (hk : k ∈ torusBox) :
    (2 / Real.pi ^ 2) * frequencyNorm k ^ 2 ≤ cutoffEnergy k := by
  rw [sq_frequencyNorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    have h := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨hk.1 i, hk.2 i⟩)
    linarith

private theorem cutoffArgument_le_zero {η : ℝ} (hη : 0 < η) {k : Frequency}
    (hk : frequencyNorm k ≤ η) : cutoffArgument η k ≤ 0 := by
  have h := (cutoffEnergy_le k).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (frequencyNorm_nonneg k) hk 2) (by norm_num))
  unfold cutoffArgument
  rw [div_mul_eq_mul_div, sub_nonpos, div_le_iff₀ (by positivity)]
  linarith only [h]

private theorem one_lt_cutoffArgument {η : ℝ} (hη : 0 < η) {k : Frequency} (hk : k ∈ torusBox)
    (hr : 2 * η ≤ frequencyNorm k) : 1 < cutoffArgument η k := by
  have hπ : Real.pi ≤ 22 / 7 := by linarith [Real.pi_lt_d20]
  have hscale : (3 / 4 : ℝ) < 8 / Real.pi ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ Real.pi_pos.le hπ 2]
  have h : (3 / 4 : ℝ) * η ^ 2 < cutoffEnergy k := by
    calc
      _ < (8 / Real.pi ^ 2) * η ^ 2 := mul_lt_mul_of_pos_right hscale (by positivity)
      _ = (2 / Real.pi ^ 2) * (2 * η) ^ 2 := by ring
      _ ≤ (2 / Real.pi ^ 2) * frequencyNorm k ^ 2 := by
        gcongr
      _ ≤ _ := le_cutoffEnergy hk
  unfold cutoffArgument
  rw [lt_sub_iff_add_lt, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  linarith only [h]

private theorem periodicCutoff_contDiff (η : ℝ) (n : ℕ) : ContDiff ℝ n (periodicCutoff η) := by
  apply Real.smoothTransition.contDiff.comp
  unfold cutoffArgument cutoffEnergy
  fun_prop

private theorem cutoffArgument_line (η : ℝ) (k : Frequency) (i : Fin dd) (t : ℝ) :
    cutoffArgument η (k + Pi.single i t) =
      (cutoffArgument η k + (4 / η ^ 2) * Real.cos (k i)) - (4 / η ^ 2) * Real.cos (k i + t) := by
  unfold cutoffArgument cutoffEnergy
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add (f := fun j : Fin dd => 1 - Real.cos (k j)) _ (Finset.mem_univ i)]
  have h : (∑ j ∈ Finset.univ.erase i, (1 - Real.cos ((k + Pi.single i t : Frequency) j))) =
      ∑ j ∈ Finset.univ.erase i, (1 - Real.cos (k j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1, Pi.add_apply]
  rw [h]
  simp only [Pi.add_apply, Pi.single_eq_same]
  ring

private theorem sin_le_in_transition {η : ℝ} (hη : 0 < η) {k : Frequency} (i : Fin dd)
    (h : cutoffArgument η k ≤ 1) : |Real.sin (k i)| ≤ 2 * η := by
  have hE := h
  unfold cutoffArgument at hE
  rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hE
  have hsingle : 1 - Real.cos (k i) ≤ cutoffEnergy k :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (Real.cos_le_one (k j))) (Finset.mem_univ i)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, Real.sin_sq, show 1 - Real.cos (k i) ^ 2 =
    (1 - Real.cos (k i)) * (1 + Real.cos (k i)) by ring]
  have hcos := mul_le_mul_of_nonneg_left (show 1 + Real.cos (k i) ≤ 2 by linarith [Real.cos_le_one (k i)])
    (sub_nonneg.mpr (Real.cos_le_one (k i)))
  nlinarith only [hE, hsingle, hcos, sq_nonneg η]

private theorem smoothTransition_derivative_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ j ≤ 6, ∀ x ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j Real.smoothTransition x‖ ≤ B := by
  have h (j : Fin 7) : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ (j : ℕ) Real.smoothTransition x‖ ≤ M := by
    have hc := (Real.smoothTransition.contDiff : ContDiff ℝ (j : ℕ) Real.smoothTransition).continuous_iteratedFDeriv'
    obtain ⟨M, hM⟩ := (isCompact_Icc.image hc).isBounded.exists_norm_le
    exact ⟨M, fun x hx => hM _ (mem_image_of_mem _ hx)⟩
  choose M hM using h
  let B := 1 + ∑ j, |M j|
  refine ⟨B, by positivity, fun j hj x hx => ?_⟩
  let J : Fin 7 := ⟨j, by omega⟩
  have hJ : |M J| ≤ ∑ j, |M j| :=
    Finset.single_le_sum (f := fun j : Fin 7 => |M j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ J)
  exact (hM J x hx).trans ((le_abs_self _).trans (hJ.trans (le_add_of_nonneg_left zero_le_one)))

private theorem cutoff_coord_bound {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (k : Frequency) (i : Fin dd)
    {j : ℕ} (hj : 1 ≤ j) (hj₆ : j ≤ 6) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ l ≤ 6, ∀ x ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ l Real.smoothTransition x‖ ≤ B) :
    |coordDerivIter i j (periodicCutoff η) k| ≤ (Nat.factorial j : ℝ) * B * (8 / η) ^ j := by
  let f (t : ℝ) := (cutoffArgument η k + (4 / η ^ 2) * Real.cos (k i)) - (4 / η ^ 2) * Real.cos (k i + t)
  have hf : ContDiff ℝ 6 f := by unfold f; fun_prop
  have hf₀ : f 0 = cutoffArgument η k := by dsimp [f]; rw [add_zero, add_sub_cancel_right]
  rw [coordDerivIter_at, show (fun t : ℝ => periodicCutoff η (k + Pi.single i t)) =
    Real.smoothTransition ∘ f from funext fun t => by rw [periodicCutoff, cutoffArgument_line]; rfl]
  by_cases h : cutoffArgument η k ∈ Icc (0 : ℝ) 1
  · rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    apply norm_iteratedFDeriv_comp_le Real.smoothTransition.contDiff hf (by exact_mod_cast hj₆)
      0 (fun l hl => hbound l (hl.trans hj₆) _ (hf₀.symm ▸ h))
    intro l hl _
    have hc : ContDiff ℝ l (fun t : ℝ => (4 / η ^ 2) * Real.cos (k i + t)) := by fun_prop
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedDeriv l (fun t : ℝ => (cutoffArgument η k + (4 / η ^ 2) * Real.cos (k i)) -
      (4 / η ^ 2) * Real.cos (k i + t)) 0‖ ≤ _
    rw [iteratedDeriv_fun_sub contDiffAt_const hc.contDiffAt,
      iteratedDeriv_const, ite_eq_right (by omega : l ≠ 0), zero_sub,
      iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_add]
    simp only [add_zero, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / η ^ 2)]
    by_cases h₁ : l = 1
    · subst l
      rw [pow_one, iteratedDeriv_one, Real.deriv_cos, abs_neg]
      calc
        _ ≤ (4 / η ^ 2) * (2 * η) := mul_le_mul_of_nonneg_left (sin_le_in_transition hη i h.2) (by positivity)
        _ = _ := by field_simp; ring
    · calc
        _ ≤ 4 / η ^ 2 := mul_le_of_le_one_right (by positivity) (Real.abs_iteratedDeriv_cos_le_one _ _)
        _ ≤ (8 / η) ^ 2 := by rw [div_pow]; gcongr; norm_num
        _ ≤ _ := pow_le_pow_right₀ (by rw [le_div_iff₀ hη]; linarith) (by omega)
  · have hlocal : ∃ c : ℝ, Real.smoothTransition ∘ f =ᶠ[𝓝 0] fun _ => c := by
      rcases not_and_or.mp (show ¬ (0 ≤ cutoffArgument η k ∧ cutoffArgument η k ≤ 1) from h) with h | h
      · refine ⟨0, ?_⟩
        have hlt : f 0 < 0 := by rwa [hf₀, ← not_le]
        filter_upwards [hf.continuous.continuousAt.eventually_lt continuousAt_const hlt] with t ht
        exact Real.smoothTransition.zero_of_nonpos ht.le
      · refine ⟨1, ?_⟩
        have hlt : 1 < f 0 := by rwa [hf₀, ← not_le]
        filter_upwards [continuousAt_const.eventually_lt hf.continuous.continuousAt hlt] with t ht
        exact Real.smoothTransition.one_of_one_le ht.le
    obtain ⟨c, hc⟩ := hlocal
    rw [hc.iteratedDeriv_eq j, iteratedDeriv_const, ite_eq_right (by omega : j ≠ 0), abs_zero]
    positivity

private theorem periodicCutoff_periodic (η : ℝ) : TorusPeriodic (periodicCutoff η) := by
  intro i k
  simp only [periodicCutoff, cutoffArgument, cutoffEnergy_periodic i k]

private theorem periodicCutoff_uniform : ∃ C : ℝ, 0 < C ∧ ∀ η ∈ Ioc (0 : ℝ) 1,
    ∀ k ∈ torusBox, ∀ i : Fin dd, ∀ j ≤ 6, |coordDerivIter i j (periodicCutoff η) k| ≤ C / η ^ j := by
  obtain ⟨B, hB, hbound⟩ := smoothTransition_derivative_bound
  let C := 1 + (Nat.factorial 6 : ℝ) * B * 8 ^ 6
  refine ⟨C, by dsimp [C]; positivity, fun η hη k _ i j hj => ?_⟩
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  by_cases h : j = 0
  · subst j
    rw [coordDerivIter_zero, pow_zero, div_one, periodicCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans hC
  · refine (cutoff_coord_bound hη.1 hη.2 k i (by omega) hj hB hbound).trans ?_
    rw [div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hη.1.le _)
    calc
      _ ≤ (Nat.factorial 6 : ℝ) * B * 8 ^ 6 := by
        have hfact : (j.factorial : ℝ) ≤ Nat.factorial 6 := by exact_mod_cast Nat.factorial_le hj
        exact mul_le_mul (mul_le_mul_of_nonneg_right hfact hB.le)
          (pow_le_pow_right₀ (by norm_num) hj) (by positivity) (by positivity)
      _ ≤ C := le_add_of_nonneg_left zero_le_one

private theorem coordDerivIter_congr_nhds {f g : Frequency → ℝ} {k : Frequency}
    (h : f =ᶠ[𝓝 k] g) (i : Fin dd) (j : ℕ) : coordDerivIter i j f k = coordDerivIter i j g k := by
  have hc : Continuous (fun t : ℝ => k + Pi.single i t) :=
    continuous_const.add (by
      change Continuous (fun t : ℝ => (Pi.single i t : Frequency))
      rw [show (fun t : ℝ => (Pi.single i t : Frequency)) = (axisMap i : ℝ → Frequency) from
        funext fun t => (axisMap_apply i t).symm]
      exact (axisMap i).continuous)
  have ht : Tendsto (fun t : ℝ => k + Pi.single i t) (𝓝 0) (𝓝 k) := by
    have h := hc.continuousAt (x := (0 : ℝ))
    change Tendsto _ _ (𝓝 (k + Pi.single i (0 : ℝ))) at h
    simpa only [Pi.single_zero, add_zero] using h
  rw [coordDerivIter_at, coordDerivIter_at]
  exact (h.comp_tendsto ht).iteratedDeriv_eq j

private theorem periodicCutoff_eventually_zero {η : ℝ} {k : Frequency} (h : cutoffArgument η k < 0) :
    periodicCutoff η =ᶠ[𝓝 k] fun _ => 0 := by
  have hc : Continuous (cutoffArgument η) := by unfold cutoffArgument cutoffEnergy; fun_prop
  exact (hc.continuousAt.eventually_lt continuousAt_const h).mono fun _ ht =>
    Real.smoothTransition.zero_of_nonpos ht.le

private theorem periodicCutoff_eventually_one {η : ℝ} {k : Frequency} (h : 1 < cutoffArgument η k) :
    periodicCutoff η =ᶠ[𝓝 k] fun _ => 1 := by
  have hc : Continuous (cutoffArgument η) := by unfold cutoffArgument cutoffEnergy; fun_prop
  exact (continuousAt_const.eventually_lt hc.continuousAt h).mono fun _ ht =>
    Real.smoothTransition.one_of_one_le ht.le

private theorem coordDerivIter_cutoff_zero {η : ℝ} (hη : 0 < η) {k : Frequency} (hk : k ∈ torusBox)
    (h : ¬ (η ≤ frequencyNorm k ∧ frequencyNorm k ≤ 2 * η)) (i : Fin dd) {j : ℕ} (hj : 0 < j) :
    coordDerivIter i j (periodicCutoff η) k = 0 := by
  have hlocal : ∃ c : ℝ, periodicCutoff η =ᶠ[𝓝 k] fun _ => c := by
    rcases not_and_or.mp h with h | h
    · have hlt : cutoffArgument η k < 0 := by
        have hE := (cutoffEnergy_le k).trans_lt (div_lt_div_of_pos_right
          (pow_lt_pow_left₀ (lt_of_not_ge h) (frequencyNorm_nonneg k) (by decide : 2 ≠ 0)) (by norm_num : (0 : ℝ) < 2))
        unfold cutoffArgument
        rw [div_mul_eq_mul_div, sub_neg, div_lt_iff₀ (by positivity)]
        linarith only [hE]
      exact ⟨0, periodicCutoff_eventually_zero hlt⟩
    · exact ⟨1, periodicCutoff_eventually_one (one_lt_cutoffArgument hη hk (le_of_not_ge h))⟩
  obtain ⟨c, hc⟩ := hlocal
  rw [coordDerivIter_congr_nhds hc, coordDerivIter_at, iteratedDeriv_const, ite_eq_right hj.ne']

private theorem localizedQuotient_contDiff {lace : WP2.Site dd → ℝ} (hExpansion : Hara.CriticalExpansion lace)
    (hMoment : Summable (fun x => (1 + latticeNorm x) ^ (11 / 2 : ℝ) * |lace x|)) (η : ℝ) :
    ContDiff ℝ 5 (fun k => periodicCutoff η k * Hara.criticalSymbol lace k) := by
  obtain ⟨_, hKper, _, _, _, hKdiff, hu, _⟩ := claim21_regularity hExpansion hMoment
  let K := fourierReal (Hara.stepKernel lace)
  let den (k : Frequency) := 1 - K k
  have hden : Continuous den := continuous_const.sub hKdiff.continuous
  have hd : IsOpen {k | den k ≠ 0} := isOpen_ne_fun hden continuous_const
  obtain ⟨c, _, hc, _, hElliptic⟩ := hExpansion.2.2.2.2.2.2
  rw [contDiff_iff_contDiffAt]
  intro k
  by_cases hk : den k = 0
  · let aux (q : Frequency) := if den q = 0 then cutoffArgument η q else -1
    have hper : TorusPeriodic aux := by
      intro i q
      simp only [aux, den, K, hKper i q, cutoffArgument, cutoffEnergy_periodic i q]
    obtain ⟨q, hq, heq⟩ := TorusPeriodic.reduceToBox hper k
    have hlt : cutoffArgument η k < 0 := by
      rw [show cutoffArgument η k = aux k by simp only [aux, hk, ite_true], heq]
      by_cases hq₀ : q = 0
      · subst q
        simp [aux, cutoffArgument, cutoffEnergy]
        split <;> norm_num
      · have hpos : 0 < den q := (mul_pos hc (pow_pos (frequencyNorm_pos hq₀) 2)).trans_le (by
          rw [sq_frequencyNorm]
          exact (hElliptic q hq hq₀).1)
        simp [aux, hpos.ne']
    have he := (periodicCutoff_eventually_zero hlt).mono
      (fun q hq => show periodicCutoff η q * Hara.criticalSymbol lace q = (0 : ℝ) by simp [hq])
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (periodicCutoff_contDiff η 5).contDiffAt.mul (hu.contDiffAt (hd.mem_nhds hk))

/-- [PROVED] The torus admits a smooth cutoff at every scale `0 < η ≤ 1`, with the
coordinate derivative bounds through order six used in `claim21`. -/
theorem claim21_periodic_cutoff : ∃ C : ℝ, 0 < C ∧ ∀ η ∈ Ioc (0 : ℝ) 1, ∃ cut : Frequency → ℝ,
    TorusPeriodic cut ∧ (∀ n : ℕ, ContDiff ℝ n cut) ∧
    ∀ k ∈ torusBox, cut k ∈ Icc 0 1 ∧ (frequencyNorm k ≤ η → cut k = 0) ∧
      (2 * η ≤ frequencyNorm k → cut k = 1) ∧
      ∀ i : Fin dd, ∀ j ≤ 6, |coordDerivIter i j cut k| ≤ C / η ^ j := by
  obtain ⟨C, hC, hbound⟩ := periodicCutoff_uniform
  refine ⟨C, hC, fun η hη => ⟨periodicCutoff η, periodicCutoff_periodic η, periodicCutoff_contDiff η, ?_⟩⟩
  intro k hk
  refine ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun h => Real.smoothTransition.zero_of_nonpos (cutoffArgument_le_zero hη.1 h),
    fun h => Real.smoothTransition.one_of_one_le (one_lt_cutoffArgument hη.1 hk h).le, hbound η hη k hk⟩

private def cutoffBox (η : ℝ) : Set Frequency := Icc (fun _ => -(2 * η)) (fun _ => 2 * η)

private theorem cutoffBox_measure {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) 1) :
    torusMeasure.real (cutoffBox η) ≤ (4 * η) ^ dd := by
  have hsub : cutoffBox η ⊆ torusBox := by
    intro k hk
    refine ⟨fun i => ?_, fun i => ?_⟩
    · exact (show -Real.pi ≤ -(2 * η) by linarith [hη.2, Real.pi_gt_three]).trans (hk.1 i)
    · exact (hk.2 i).trans (show 2 * η ≤ Real.pi by linarith [hη.2, Real.pi_gt_three])
  apply ENNReal.toReal_le_of_le_ofReal (by positivity [hη.1])
  rw [torusMeasure, Measure.smul_apply, Measure.restrict_apply (show MeasurableSet (cutoffBox η) from measurableSet_Icc),
    inter_eq_left.mpr hsub, smul_eq_mul]
  have hnorm : (ENNReal.ofReal ((2 * Real.pi) ^ dd))⁻¹ ≤ 1 := by
    rw [ENNReal.inv_le_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  refine (mul_le_of_le_one_left zero_le hnorm).trans_eq ?_
  unfold cutoffBox
  rw [Real.volume_Icc_pi, ENNReal.ofReal_pow (by positivity [hη.1])]
  simp only [show ∀ x : ℝ, 2 * x - -(2 * x) = 4 * x by intro x; ring, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- [PROVED] The cutoff product-rule terms of order below six are integrable, with total
absolute integral bounded by a constant times `η²`. -/
theorem claim21_cutoff_error_bound {lace : WP2.Site dd → ℝ} (hExpansion : Hara.CriticalExpansion lace)
    (hMoment : Summable (fun x => (1 + latticeNorm x) ^ (11 / 2 : ℝ) * |lace x|)) :
    ∃ C : ℝ, 0 < C ∧ ∀ η ∈ Ioc (0 : ℝ) 1, ∃ cut : Frequency → ℝ,
      TorusPeriodic cut ∧ (∀ n : ℕ, ContDiff ℝ n cut) ∧
      (∀ k ∈ torusBox, cut k ∈ Icc 0 1 ∧ (frequencyNorm k ≤ η → cut k = 0) ∧
        (2 * η ≤ frequencyNorm k → cut k = 1) ∧
        ∀ i : Fin dd, ∀ j ≤ 6, |coordDerivIter i j cut k| ≤ C / η ^ j) ∧
      ∀ i : Fin dd, let error := sixDerivativeCutoffError i cut (Hara.criticalSymbol lace)
        Integrable error torusMeasure ∧ torusIntegral (fun k => |error k|) ≤ C * η ^ 2 := by
  obtain ⟨A, hA, hcut⟩ := periodicCutoff_uniform
  obtain ⟨_, _, _, _, _, _, _, B, hB, _, hrad⟩ := claim21_regularity hExpansion hMoment
  let M := (∑ j ∈ Finset.range 6, (Nat.choose 6 j : ℝ)) * A * B
  let C := max A ((4 : ℝ) ^ dd * M)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨C, hA.trans_le (le_max_left _ _), fun η hη =>
    ⟨periodicCutoff η, periodicCutoff_periodic η, periodicCutoff_contDiff η, ?_, ?_⟩⟩
  · intro k hk
    exact ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      fun h => Real.smoothTransition.zero_of_nonpos (cutoffArgument_le_zero hη.1 h),
      fun h => Real.smoothTransition.one_of_one_le (one_lt_cutoffArgument hη.1 hk h).le,
      fun i j hj => (hcut η hη k hk i j hj).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity [hη.1.le]))⟩
  intro i
  let u := Hara.criticalSymbol lace
  let error := sixDerivativeCutoffError i (periodicCutoff η) u
  let localized (k : Frequency) := periodicCutoff (η / 4) k * u k
  let bounded := (cutoffBox η).indicator (fun _ => M / η ^ 8)
  have hloc : ContDiff ℝ 5 localized := localizedQuotient_contDiff hExpansion hMoment (η / 4)
  have hlocalError : Continuous (sixDerivativeCutoffError i (periodicCutoff η) localized) := by
    apply continuous_finsetSum
    intro j hj
    have hj₅ : j ≤ 5 := by have := Finset.mem_range.mp hj; omega
    have h₁ := (contDiff_coordDerivIter (m := 0) (j := 6 - j)
      (by simpa only [zero_add] using periodicCutoff_contDiff η (6 - j)) i).continuous
    have h₂ := (contDiff_coordDerivIter (m := 0) (j := j)
      (by simpa only [zero_add] using hloc.of_le (show (j : WithTop ℕ∞) ≤ 5 by exact_mod_cast hj₅)) i).continuous
    exact (continuous_const.mul h₁).mul h₂
  have hBorel : AEStronglyMeasurable error torusMeasure := by
    apply hlocalError.aestronglyMeasurable.congr
    filter_upwards [ae_mem_torus_punctured] with k hk
    by_cases hr : η ≤ frequencyNorm k ∧ frequencyNorm k ≤ 2 * η
    · have hsmall := periodicCutoff_eventually_one (one_lt_cutoffArgument
        (show 0 < η / 4 by positivity [hη.1]) hk.1 (by linarith [hr.1]))
      have he : localized =ᶠ[𝓝 k] u := hsmall.mono fun _ h => by simp [localized, h]
      simp only [error, sixDerivativeCutoffError, coordDerivIter_congr_nhds he]
    · unfold error sixDerivativeCutoffError
      apply Finset.sum_congr rfl
      intro j hj
      have hz := coordDerivIter_cutoff_zero hη.1 hk.1 hr i (j := 6 - j) (by
        have := Finset.mem_range.mp hj
        omega)
      simp [hz]
  have hdom : ∀ᵐ k ∂torusMeasure, |error k| ≤ bounded k := by
    filter_upwards [ae_mem_torus_punctured] with k hk
    by_cases hr : η ≤ frequencyNorm k ∧ frequencyNorm k ≤ 2 * η
    · have hbox : k ∈ cutoffBox η := by
        have hcoord (i : Fin dd) : |k i| ≤ 2 * η := by
          rw [← Real.norm_eq_abs]
          exact ((norm_le_pi_norm k i).trans (norm_le_frequencyNorm k)).trans hr.2
        exact ⟨fun i => (abs_le.mp (hcoord i)).1, fun i => (abs_le.mp (hcoord i)).2⟩
      change |error k| ≤ (cutoffBox η).indicator (fun _ => M / η ^ 8) k
      rw [Set.indicator_of_mem hbox]
      unfold error sixDerivativeCutoffError
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp only [M, Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_le_sum
      intro j hj
      have hj₅ : j ≤ 5 := by have := Finset.mem_range.mp hj; omega
      have hrad' := (hrad i k hk.1 hk.2).2 j hj₅
      have hle : B / frequencyNorm k ^ (2 + j) ≤ B / η ^ (2 + j) := by
        exact div_le_div_of_nonneg_left hB.le (pow_pos hη.1 _) (pow_le_pow_left₀ hη.1.le hr.1 _)
      rw [abs_mul, abs_mul, Nat.abs_cast]
      calc
        _ ≤ ((Nat.choose 6 j : ℝ) * (A / η ^ (6 - j))) * (B / η ^ (2 + j)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hcut η hη k hk.1 i (6 - j) (by omega)) (Nat.cast_nonneg _))
            (hrad'.trans hle) (abs_nonneg _) (by positivity [hη.1])
        _ = _ := by
          rw [mul_assoc, div_mul_div_comm, ← pow_add, show 6 - j + (2 + j) = 8 by omega, ← mul_div_assoc]
          ring
    · have hzero : error k = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp only [coordDerivIter_cutoff_zero hη.1 hk.1 hr i (j := 6 - j) (by
          have := Finset.mem_range.mp hj
          omega), mul_zero, zero_mul]
      rw [hzero, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity [hη.1]) _
  have hmes : MeasurableSet (cutoffBox η) := measurableSet_Icc
  have hInt : Integrable bounded torusMeasure := (integrable_const _).indicator hmes
  have hErr : Integrable error torusMeasure := hInt.mono' hBorel (by simpa only [Real.norm_eq_abs] using hdom)
  refine ⟨hErr, ?_⟩
  unfold torusIntegral
  refine (integral_mono_ae hErr.abs hInt hdom).trans ?_
  simp only [bounded, integral_indicator_const _ hmes, smul_eq_mul]
  calc
    _ ≤ (4 * η) ^ dd * (M / η ^ 8) := mul_le_mul_of_nonneg_right (cutoffBox_measure hη) (by positivity [hη.1])
    _ = ((4 : ℝ) ^ dd * M) * η ^ 2 := by
      rw [show dd = 8 + 2 by decide, mul_pow, pow_add η]
      field_simp [hη.1.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end MSF10
