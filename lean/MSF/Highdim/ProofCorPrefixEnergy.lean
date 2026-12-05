import MSF.Highdim.StatementsB
import MSF.Highdim.Vocabulary

namespace MSF.Highdim

open Filter MeasureTheory
open WP2 (Site box rad)
open scoped Topology

open private localTestBounds localTestRadius targetDensityBounds localTargetTestCount
  isVolumeExponent weakExitLaw_isProbabilityMeasure from MSF.Highdim.StatementsB

private theorem localTestBounds_extend {d R : ℕ} {hBar h₀ c_arm : ℝ}
    (hBarPos : 0 < hBar) (hArm : 0 < c_arm) (hTests : localTestBounds d R hBar c_arm) :
    localTestBounds d R h₀ c_arm := by
  obtain ⟨C, hC, hBound⟩ := hTests
  let C' := max C (max ((c_arm / Real.sqrt hBar) ^ (2 : ℕ)) hBar⁻¹)
  have hCC' : C ≤ C' := le_max_left _ _
  have hC' := hC.trans_le hCC'
  refine ⟨C', hC', ?_⟩
  intro h hh _
  by_cases hSmall : h ≤ hBar
  · obtain ⟨hNear, hLocal⟩ := hBound h hh hSmall
    exact ⟨fun m hm hmRadius => (hNear m hm hmRadius).trans
      (mul_le_mul_of_nonneg_right hCC' (zpow_neg_two_nonneg _)),
      fun D x r hr hrL z hz hzD => (hLocal D x r hr hrL z hz hzD).trans
        (mul_le_mul_of_nonneg_right hCC' hh.le)⟩
  · have hhBar : hBar ≤ h := le_of_not_ge hSmall
    constructor
    · intro m hm hmRadius
      let : IsProbabilityMeasure (spreadLaw d R) := by unfold spreadLaw; infer_instance
      have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hmBound := hmRadius.trans (div_le_div_of_nonneg_left hArm.le
        (Real.sqrt_pos.2 hBarPos) (Real.sqrt_le_sqrt hhBar))
      have hPow : (m : ℝ) ^ (2 : ℕ) ≤ C' :=
        (pow_le_pow_left₀ hmPos.le hmBound 2).trans ((le_max_left _ _).trans (le_max_right _ _))
      refine measureReal_le_one.trans ?_
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos hmPos 2)).2 (by simpa only [one_mul] using hPow)
    · intro domain x r hr hrL z hz hzD
      let : IsProbabilityMeasure (weakExitLaw R domain) := weakExitLaw_isProbabilityMeasure domain
      refine measureReal_le_one.trans ?_
      calc
        1 = hBar⁻¹ * hBar := (inv_mul_cancel₀ hBarPos.ne').symm
        _ ≤ C' * hBar := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) hBarPos.le
        _ ≤ C' * h := mul_le_mul_of_nonneg_left hhBar hC'.le

private theorem targetDensityBounds_extend {d R : ℕ} {hBar h₀ c_arm : ℝ}
    (hBarPos : 0 < hBar) (hArm : 0 < c_arm) (hDensity : targetDensityBounds d R hBar c_arm) :
    targetDensityBounds d R h₀ c_arm := by
  obtain ⟨C, hC, hBound⟩ := hDensity
  let LBar := localTestRadius c_arm hBar
  let M := (2 * LBar + 1) ^ d
  let C' := max C ((M : ℝ) / hBar)
  have hCC' : C ≤ C' := le_max_left _ _
  have hC' := hC.trans_le hCC'
  refine ⟨C', hC', ?_⟩
  intro h s hh _ hs r hr L hRadius D x
  dsimp only
  by_cases hSmall : h ≤ hBar
  · let : IsProbabilityMeasure (weakExitLaw R D) := weakExitLaw_isProbabilityMeasure D
    obtain ⟨hTest, hBasin⟩ := hBound h s hh hSmall hs r hr hRadius D x
    have hThreshold := mul_le_mul_of_nonneg_right hCC'
      (show 0 ≤ s ^ (2 : ℕ) * (r : ℝ) ^ (4 : ℕ) + h * (r : ℝ) ^ d by positivity)
    have hTail := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC' (show 0 ≤ (r : ℝ) ^ d by positivity)) (Real.exp_nonneg (-s))
    exact ⟨(measureReal_mono fun _ hw => lt_of_le_of_lt hThreshold hw).trans (hTest.trans hTail),
      (measureReal_mono fun _ hw => lt_of_le_of_lt hThreshold hw).trans (hBasin.trans hTail)⟩
  · have hhBar : hBar ≤ h := le_of_not_ge hSmall
    have hrLe : r ≤ LBar := calc
      r ≤ 4 * r := by omega
      _ ≤ localTestRadius c_arm h := hRadius
      _ ≤ LBar := Nat.floor_mono (div_le_div_of_nonneg_left hArm.le
        (Real.sqrt_pos.2 hBarPos) (Real.sqrt_le_sqrt hhBar))
    have hCard (A : Set (Site d)) (hA : A ⊆ box x r) : (A.ncard : ℝ) ≤ M := by
      exact_mod_cast calc
        A.ncard ≤ (WP2.FaceMass.finiteBox x LBar : Set (Site d)).ncard := by
          apply Set.ncard_le_ncard _ (WP2.FaceMass.finiteBox x LBar).finite_toSet
          intro z hz
          exact (WP2.FaceMass.mem_finiteBox x z LBar).mpr ((show rad (z - x) ≤ r from hA hz).trans hrLe)
        _ = M := by rw [Set.ncard_coe_finset, WP2.FaceMass.card_finiteBox]
    have hThreshold : (M : ℝ) ≤ C' * (s ^ (2 : ℕ) * (r : ℝ) ^ (4 : ℕ) + h * (r : ℝ) ^ d) := calc
      _ = (M : ℝ) / hBar * hBar := (div_mul_cancel₀ _ hBarPos.ne').symm
      _ ≤ C' * hBar := mul_le_mul_of_nonneg_right (le_max_right _ _) hBarPos.le
      _ ≤ C' * h := mul_le_mul_of_nonneg_left hhBar hC'.le
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_mul_of_one_le_right hh.le (one_le_pow₀ (Nat.one_le_cast.mpr hr))).trans
          (le_add_of_nonneg_left (by positivity))) hC'.le
    have hEmpty (A : WeakExitWgt R D → Set (Site d)) (hA : ∀ ω, A ω ⊆ box x r) :
        (weakExitLaw R D).real
          {ω | C' * (s ^ (2 : ℕ) * (r : ℝ) ^ (4 : ℕ) + h * (r : ℝ) ^ d) < (A ω).ncard}
          ≤ C' * (r : ℝ) ^ d * Real.exp (-s) := by
      have hEvent : {ω | C' * (s ^ (2 : ℕ) * (r : ℝ) ^ (4 : ℕ) + h * (r : ℝ) ^ d) <
          ((A ω).ncard : ℝ)} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω =>
            not_lt_of_ge ((hCard (A ω) (hA ω)).trans hThreshold)
      rw [hEvent, measureReal_empty]
      positivity
    exact ⟨hEmpty _ (fun _ _ hz => hz.1), hEmpty _ (fun _ _ hz => hz.2)⟩

private theorem tendsto_log_sq_mul_rpow {χ : ℝ} (hχ : χ < 0) :
    Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ)) ^ (2 : ℕ) * (n : ℝ) ^ χ) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℕ) * x ^ χ) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_rpow_atTop 2 (neg_pos.mpr hχ)).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_two, div_eq_mul_inv, ← Real.rpow_neg hx, neg_neg]
  have hscaled : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (r := (2 : ℝ)) zero_lt_two).2 tendsto_natCast_atTop_atTop
  have h := (hlog.comp hscaled).div_const ((2 : ℝ) ^ χ)
  rw [zero_div] at h
  refine h.congr fun n => ?_
  change Real.log (2 * (n : ℝ)) ^ (2 : ℕ) * (2 * (n : ℝ)) ^ χ / (2 : ℝ) ^ χ = _
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n), mul_left_comm,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos zero_lt_two χ).ne']

/-- Extend the exact moments and local estimates to any admissible cutoff record. -/
theorem corPrefixEnergyAtCutoffs_of_inputs :
    paperPropExactMoment → paperLemPrefixEnergy → corPrefixEnergyAtCutoffs := by
  intro moments prefixEnergy d R mf armMax cCube absorbCoeff cut a ha haHalf
  have hd : (6 : ℝ) < (d : ℝ) := by exact_mod_cast mf.dim_gt_six
  have hd₂ : 0 < (d : ℝ) - 2 := by linarith only [hd]
  have haPos : 0 < a := (div_pos zero_lt_two hd₂).trans ha
  let χ : ℝ := (2 - ((d : ℝ) - 2) * a) / (d : ℝ)
  have hχ : χ < 0 := by
    exact div_neg_of_neg_of_pos
      (sub_neg.mpr (by simpa only [mul_comm] using (div_lt_iff₀ hd₂).mp ha))
      (by linarith only [hd])
  obtain ⟨hBar, hBarPos, _, c_arm, hArm, hTests, hDensity, hMoments⟩ :=
    moments d R mf cut.b_max cut.b_max_bounds
  -- Above the witness window the tests have bounded radii and the moments decrease.
  have hVolume : isVolumeExponent d R cut.h_0 2 := isVolumeExponent_two_extend_cutoff hBarPos hMoments
  obtain ⟨C, hC, hTail⟩ :=
    prefixEnergy d R mf armMax cCube absorbCoeff cut c_arm hArm
      (localTestBounds_extend hBarPos hArm hTests) (targetDensityBounds_extend hBarPos hArm hDensity)
      2 (by norm_num) hVolume a haPos haHalf
  refine ⟨2 * C, by positivity, ?_⟩
  intro H hH
  obtain ⟨C_H, hC_H, hBound⟩ := hTail H hH
  have hCorrection :
      Tendsto (fun n : ℕ => C_H * Real.log (2 * (n : ℝ)) ^ (2 : ℕ) * (n : ℝ) ^ χ)
        atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using
      (tendsto_const_nhds (x := C_H)).mul (tendsto_log_sq_mul_rpow hχ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hCorrection.eventually_lt_const zero_lt_one)
  -- Below N, the enlarged probability bound is at least one.
  refine ⟨max C_H ((N : ℝ) ^ H), hC_H.trans_le (le_max_left _ _), ?_⟩
  intro D o n hn
  let : IsProbabilityMeasure (weakExitLaw R D) := weakExitLaw_isProbabilityMeasure D
  by_cases hnN : N ≤ n
  · have hThreshold :
        C * (n : ℝ) * (1 + C_H * Real.log (2 * (n : ℝ)) ^ (2 : ℕ) * (n : ℝ) ^ χ) ≤
          (2 * C) * (n : ℝ) := calc
      _ ≤ C * (n : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [hN n hnN]) (by positivity)
      _ = _ := by ring
    refine (measureReal_mono ?_).trans ((hBound D o n hn).trans ?_)
    · intro ω hω
      exact ⟨hω.1, hω.2.imp id (lt_of_le_of_lt hThreshold)⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnLe : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_not_ge hnN)
    refine measureReal_le_one.trans ?_
    calc
      1 = (n : ℝ) ^ H * (n : ℝ) ^ (-H) := by
        rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero]
      _ ≤ max C_H ((N : ℝ) ^ H) * (n : ℝ) ^ (-H) :=
        mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow hnPos.le hnLe hH.le).trans (le_max_right _ _)) (by positivity)

/-- Result 23 at the cutoff shared by the local tests and target density bounds. -/
theorem corPrefixEnergy_of_inputs :
    paperPropExactMoment → paperLemPrefixEnergy → paperCorPrefixEnergy := by
  intro moments prefixEnergy d R mf armMax cCube absorbCoeff cut _ _ _ _
  exact corPrefixEnergyAtCutoffs_of_inputs moments prefixEnergy d R mf armMax cCube absorbCoeff cut

end MSF.Highdim
