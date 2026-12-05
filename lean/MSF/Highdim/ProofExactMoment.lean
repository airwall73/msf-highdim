import MSF.Highdim.ProofCapacityVolume
import MSF.Highdim.Vocabulary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MSF.Highdim

open Filter MeasureTheory
open WP2 (Site)
open scoped BigOperators Topology

open private explorationCutoffBounds isVolumeExponent localTestBounds postContactSites
  targetDensityBounds weakExitLaw_isProbabilityMeasure from MSF.Highdim.StatementsB

/-- The initial exponent comes from applying result 19 to the deterministic capacity
bound from `lemCountCap`, at `A = (d - 2) / d`. -/
theorem initialVolumeExponent_of_prefixTransfer {d R : ℕ} (mf : MeanField d R)
    {armMax c_cube absorbCoeff : ℝ} (cut : Cutoffs d R armMax c_cube absorbCoeff)
    (transfer : paperPropPrefixTransfer) :
    isVolumeExponent d R cut.h_0 (2 / (((d : ℝ) - 2) / (d : ℝ))) :=
  (capacityVolume_of_prefixTransfer transfer d R mf armMax c_cube absorbCoeff cut).2

private theorem capacity_mono {d : ℕ} {V U : Finset (Site d)} (hVU : V ⊆ U) :
    Cap V ≤ Cap U := by
  classical
  unfold Cap
  apply csSup_le
  · exact ⟨0, fun _ => 0, by simp, by simp, by simp⟩
  rintro mass ⟨μ, hμ, hPotential, rfl⟩
  apply le_csSup
  · refine ⟨(U.card : ℝ), ?_⟩
    rintro _ ⟨ν, hν, hνPotential, rfl⟩
    have hAtom (u : U) : ν u ≤ 1 := by
      have h := Finset.single_le_sum (f := fun v : U => WP2.k (u.val - v.val) * ν v)
        (fun v _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (hν v)) (Finset.mem_univ u)
      simpa [WP2.k, WP2.ModelChecks.rad_eq_norm] using h.trans (hνPotential u.val)
    calc
      _ ≤ ∑ _u : U, (1 : ℝ) := Finset.sum_le_sum fun u _ => hAtom u
      _ = _ := by simp
  · let weight (x : Site d) : ℝ := if hx : x ∈ V then μ ⟨x, hx⟩ else 0
    have hSum (f : Site d → ℝ) :
        (∑ u : U, f u.val * weight u.val) = ∑ v : V, f v.val * μ v := by
      rw [Finset.sum_coe_sort U (fun x => f x * weight x)]
      calc
        _ = ∑ v ∈ V, f v * weight v :=
          (Finset.sum_subset hVU fun x _ hx => by simp [weight, hx]).symm
        _ = _ := by
          rw [← Finset.sum_coe_sort V (fun x => f x * weight x)]
          exact Finset.sum_congr rfl fun v _ => by simp [weight, v.property]
    refine ⟨fun u => weight u.val, fun u => ?_, fun x => ?_, ?_⟩
    · dsimp only [weight]
      split
      · exact hμ _
      · exact le_rfl
    · rw [hSum (fun y => WP2.k (x - y))]
      exact hPotential x
    · simpa only [one_mul] using (hSum fun _ => 1).symm

/-- Keep the half of the post-contact sites with low counting-measure potential. -/
private theorem capacity_of_energy {d R : ℕ} (mf : MeanField d R)
    {V U : Finset (Site d)} (hVU : V ⊆ U) {n : ℕ} (hn : 1 ≤ n) {C γ : ℝ} (hC : 0 < C)
    (hSize : (n : ℝ) / 2 ≤ (V.card : ℝ)) (hEnergy : energy 2 V ≤ C * (n : ℝ) * (n : ℝ) ^ γ) :
    (2 : ℝ) ^ (2 - (d : ℝ)) / (16 * C) * (n : ℝ) ^ (1 - γ) ≤ Cap U := by
  classical
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  let A := C * (n : ℝ) ^ γ
  have hA : 0 < A := mul_pos hC (Real.rpow_pos_of_pos hnPos _)
  obtain ⟨T, hTV, hHalf, hRows⟩ := WP2.SlabCore.half_rows_of_energy V (fun x y => k 2 (x - y))
    (δ := 1 / 2) (t := (n : ℝ)) hA (by norm_num)
    (fun _ _ _ _ => Real.rpow_nonneg (by positivity) _)
    (by linarith only [hSize]) (by simpa only [A, energy, mul_right_comm C] using hEnergy)
  have hCard : (n : ℝ) / 4 ≤ (T.card : ℝ) := by
    have hHalfReal : (V.card : ℝ) ≤ 2 * (T.card : ℝ) := by exact_mod_cast hHalf
    linarith only [hHalfReal, hSize]
  have hT : T.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < (n : ℝ) / 4).trans_le hCard))
  let M := T.sup' hT (fun y => ∑ z ∈ T, k 2 (y - z))
  have hMPos : 0 < M := by
    obtain ⟨y, hy⟩ := hT
    exact (Finset.sum_pos (fun z _ => Real.rpow_pos_of_pos (by positivity) _) ⟨y, hy⟩).trans_le
      (Finset.le_sup' (fun y => ∑ z ∈ T, k 2 (y - z)) hy)
  have hM : M ≤ 4 * A := by
    apply Finset.sup'_le hT
    intro y hy
    calc
      _ ≤ ∑ z ∈ V, k 2 (y - z) := Finset.sum_le_sum_of_subset_of_nonneg hTV
        (fun _ _ _ => Real.rpow_nonneg (by positivity) _)
      _ ≤ 2 * A / (1 / 2) := hRows y hy
      _ = _ := by ring
  let scale := (2 : ℝ) ^ (2 - (d : ℝ))
  have hScale : 0 < scale := Real.rpow_pos_of_pos zero_lt_two _
  calc
    _ = scale * ((n : ℝ) / 4) / (4 * A) := by
      rw [Real.rpow_sub hnPos, Real.rpow_one]
      dsimp only [A]
      ring
    _ ≤ scale * (T.card : ℝ) / M :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCard hScale.le) (by positivity)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hScale.le (Nat.cast_nonneg _)) hMPos hM)
    _ ≤ Cap T := lemCountCap d R mf T hT
    _ ≤ Cap U := capacity_mono (hTV.trans hVU)

private theorem log_sq_mul_rpow_tendsto_zero {q : ℝ} (hq : q < 0) :
    Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ)) ^ (2 : ℕ) * (n : ℝ) ^ q) atTop (𝓝 0) := by
  have hLog : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℕ) * x ^ q) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_rpow_atTop 2 (neg_pos.mpr hq)).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_two, div_eq_mul_inv, ← Real.rpow_neg hx, neg_neg]
  have hScale : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (r := (2 : ℝ)) zero_lt_two).2 tendsto_natCast_atTop_atTop
  have h := (hLog.comp hScale).div_const ((2 : ℝ) ^ q)
  rw [zero_div] at h
  refine h.congr fun n => ?_
  change Real.log (2 * (n : ℝ)) ^ (2 : ℕ) * (2 * (n : ℝ)) ^ q / (2 : ℝ) ^ q = _
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), mul_left_comm,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos zero_lt_two q).ne']

/-- If the energy correction has power strictly below `γ`, the capacity tail gives
the new volume exponent `2 / (1 - γ)`. Taking `γ = 0` gives the exact exponent. -/
private theorem improveVolumeExponent {d R : ℕ} (mf : MeanField d R)
    {armMax c_cube absorbCoeff : ℝ} (cut : Cutoffs d R armMax c_cube absorbCoeff)
    (capacityVolume : paperLemCapacityVolume) (prefixEnergy : paperLemPrefixEnergy)
    {c_arm : ℝ} (hc : 0 < c_arm) (h17 : localTestBounds d R cut.h_0 c_arm)
    (h18 : targetDensityBounds d R cut.h_0 c_arm) {t a γ : ℝ} (ht : 0 < t)
    (hVolume : isVolumeExponent d R cut.h_0 t) (ha : 0 < a) (hat : a < 1 / t)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hχ : (2 - ((d : ℝ) - 2) * a) / (d : ℝ) < γ) :
    isVolumeExponent d R cut.h_0 (2 / (1 - γ)) := by
  classical
  apply (capacityVolume d R mf armMax c_cube absorbCoeff cut ⟨c_arm, hc, h17⟩).1 _ (sub_pos.mpr hγ₁)
  obtain ⟨C, hC, hTail⟩ := prefixEnergy d R mf armMax c_cube absorbCoeff cut
    c_arm hc h17 h18 t ht hVolume a ha hat
  intro H hH
  obtain ⟨C_H, hC_H, hBound⟩ := hTail H hH
  let χ := (2 - ((d : ℝ) - 2) * a) / (d : ℝ)
  have hCorrection : Tendsto (fun n : ℕ =>
      C_H * Real.log (2 * (n : ℝ)) ^ (2 : ℕ) * (n : ℝ) ^ (χ - γ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using
      (tendsto_const_nhds (x := C_H)).mul (log_sq_mul_rpow_tendsto_zero (sub_neg.mpr hχ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hCorrection.eventually_lt_const zero_lt_one)
  refine ⟨(2 : ℝ) ^ (2 - (d : ℝ)) / (16 * (2 * C)), by positivity,
    max C_H ((N : ℝ) ^ H), hC_H.trans_le (le_max_left _ _), ?_⟩
  intro D o n hn
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos := zero_lt_one.trans_le hnOne
  let : IsProbabilityMeasure (weakExitLaw R D) := weakExitLaw_isProbabilityMeasure D
  by_cases hnN : N ≤ n
  · have hLog : C_H * Real.log (2 * (n : ℝ)) ^ (2 : ℕ) * (n : ℝ) ^ χ ≤ (n : ℝ) ^ γ := by
      calc
        _ = C_H * Real.log (2 * (n : ℝ)) ^ (2 : ℕ) * (n : ℝ) ^ (χ - γ) * (n : ℝ) ^ γ := by
          rw [mul_assoc (C_H * _), ← Real.rpow_add hnPos, sub_add_cancel]
        _ ≤ _ := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hN n hnN).le (Real.rpow_nonneg hnPos.le γ)
    have hThreshold : C * (n : ℝ) * (1 + C_H * Real.log (2 * (n : ℝ)) ^ (2 : ℕ) * (n : ℝ) ^ χ) ≤
        (2 * C) * (n : ℝ) * (n : ℝ) ^ γ := by
      calc
        _ ≤ C * (n : ℝ) * ((n : ℝ) ^ γ + (n : ℝ) ^ γ) :=
          mul_le_mul_of_nonneg_left (add_le_add (Real.one_le_rpow hnOne hγ₀) hLog) (by positivity)
        _ = _ := by ring
    refine (measureReal_mono ?_).trans ((hBound D o n hn).trans ?_)
    · rintro ω ⟨hRetained, hSmall⟩
      refine ⟨hRetained, ?_⟩
      let V := postContactSites ω o n (cut.h_0 * (n : ℝ) ^ (-a))
      change (V.card : ℝ) < (n : ℝ) / 2 ∨ _ < energy 2 V
      by_contra! hGood
      exact hSmall.not_ge (capacity_of_energy mf (Finset.filter_subset _ _) hn
        (mul_pos zero_lt_two hC) hGood.1 (hGood.2.trans hThreshold))
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hnLe : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_not_ge hnN)
    refine measureReal_le_one.trans ?_
    calc
      1 = (n : ℝ) ^ H * (n : ℝ) ^ (-H) := by
        rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero]
      _ ≤ max C_H ((N : ℝ) ^ H) * (n : ℝ) ^ (-H) := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow hnPos.le hnLe hH.le).trans (le_max_right _ _)) (by positivity)

/-- The bootstrap gives exponent two at the cutoff shared by the local bounds. -/
theorem isVolumeExponent_two_of_inputs {d R : ℕ} (mf : MeanField d R)
    (transfer : paperPropPrefixTransfer) (prefixEnergy : paperLemPrefixEnergy)
    (b_max : ℝ) (hb : explorationCutoffBounds d R b_max)
    (h₀ c_arm : ℝ) (hh₀ : 0 < h₀) (hh₀b : h₀ ≤ b_max) (hc : 0 < c_arm)
    (h17 : localTestBounds d R h₀ c_arm) (h18 : targetDensityBounds d R h₀ c_arm) :
    isVolumeExponent d R h₀ 2 := by
  -- Set the dyadic cutoff fields while keeping the given exploration and local cutoffs.
  let cut : Cutoffs d R h₀ (4 * h₀ * (2 * (R : ℝ) + 2) ^ (2 : ℕ)) 0 :=
    { b_max := b_max
      h_0 := h₀
      b_star := h₀
      b_max_bounds := hb
      ordered := ⟨hh₀, le_rfl, hh₀b⟩
      arm_admissible := le_rfl
      cube_admissible := le_rfl
      absorption_small := by norm_num }
  let β := ((d : ℝ) - 2) / (d : ℝ)
  have hInitial : isVolumeExponent d R cut.h_0 (2 / β) :=
    initialVolumeExponent_of_prefixTransfer mf cut transfer
  have improve := @improveVolumeExponent d R mf _ _ _ cut (capacityVolume_of_prefixTransfer transfer)
    prefixEnergy c_arm hc h17 h18
  change isVolumeExponent d R cut.h_0 2
  by_cases hd7 : d = 7
  · subst d
    rw [show 2 / β = (14 / 5 : ℝ) by norm_num [β]] at hInitial
    have hNext := improve (a := 1 / 3) (γ := 1 / 10) (by norm_num) hInitial
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show (2 : ℝ) / (1 - 1 / 10) = 20 / 9 by norm_num] at hNext
    simpa only [sub_zero, div_one] using improve (a := 5 / 12) (γ := 0) (by norm_num) hNext
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hd8 : (8 : ℝ) ≤ d := by
      exact_mod_cast (show 8 ≤ d by have := mf.dim_gt_six; omega)
    have hdPos : (0 : ℝ) < d := by linarith only [hd8]
    have hdSub : 0 < (d : ℝ) - 2 := by linarith only [hd8]
    have hGap : 2 / ((d : ℝ) - 2) < 1 / (2 / β) := by
      rw [one_div_div]
      dsimp only [β]
      rw [div_div, div_lt_div_iff₀ hdSub (by positivity)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd8) hdPos.le]
    obtain ⟨a, hLower, hUpper⟩ := exists_between hGap
    have hχ : (2 - ((d : ℝ) - 2) * a) / (d : ℝ) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr (by
        simpa only [mul_comm a] using (div_lt_iff₀ hdSub).mp hLower)) hdPos
    simpa only [sub_zero, div_one] using improve (γ := 0)
      (div_pos zero_lt_two (div_pos hdSub hdPos)) hInitial
      ((div_pos zero_lt_two hdSub).trans hLower) hUpper le_rfl zero_lt_one hχ

/-- Lift the witnessed bootstrap to the quantifiers of `paperPropExactMoment`. -/
theorem exactMoment_of_lemmas (transfer : paperPropPrefixTransfer) (prefixEnergy : paperLemPrefixEnergy)
    (targetDensity : paperLemTargetDensity) : paperPropExactMoment := by
  intro d R mf b_max hb
  obtain ⟨h₀, hh₀, hh₀b, c_arm, hc, h17, h18⟩ := targetDensity d R mf b_max hb
  exact ⟨h₀, hh₀, hh₀b, c_arm, hc, h17, h18,
    isVolumeExponent_two_of_inputs mf transfer prefixEnergy b_max hb h₀ c_arm hh₀ hh₀b hc h17 h18⟩

end MSF.Highdim
