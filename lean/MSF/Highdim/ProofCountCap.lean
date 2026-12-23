module

public import MSF.Highdim.StatementsA
public import MSF.ModelChecks

@[expose] public section


namespace MSF.Highdim

open WP2 (Site rad)
open scoped BigOperators Classical

theorem rad_sub_le {d : ℕ} (a b : Site d) :
    rad (a - b) ≤ rad a + rad b := by
  have h := norm_sub_le a b
  simp only [← WP2.ModelChecks.rad_eq_norm] at h
  exact_mod_cast h

theorem scaled_kernel_le_of_nearest {d : ℕ} (hd : 2 - (d : ℝ) ≤ 0)
    (x y z : Site d) (hnear : rad (x - y) ≤ rad (x - z)) :
    (2 : ℝ) ^ (2 - (d : ℝ)) * WP2.k (x - z) ≤ WP2.k (y - z) := by
  have htri : rad (y - z) ≤ rad (x - z) + rad (x - y) := by
    simpa only [sub_sub_sub_cancel_left] using rad_sub_le (x - z) (x - y)
  have hrad : rad (y - z) ≤ 2 * rad (x - z) := by omega
  have hradReal : (rad (y - z) : ℝ) ≤ 2 * (rad (x - z) : ℝ) := by
    exact_mod_cast hrad
  have hbase : 1 + (rad (y - z) : ℝ) ≤ 2 * (1 + (rad (x - z) : ℝ)) := by
    linarith only [hradReal]
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbase hd
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
  exact hpow

/-- The capacity lower bound from normalized counting measure on a finite set. -/
theorem lemCountCap : paperLemCountCap := by
  intro d R mf U hU
  have hd : 2 - (d : ℝ) ≤ 0 := sub_nonpos.mpr (by
    exact_mod_cast (show 2 ≤ d by have := mf.dim_gt_six; omega))
  -- The kernel `WP2.k` in `Cap` is definitionally equal to `k 2`.
  let row (x : Site d) : ℝ := ∑ z ∈ U, WP2.k (x - z)
  let M := U.sup' hU row
  let scale := (2 : ℝ) ^ (2 - (d : ℝ))
  have hrow (y : Site d) (hy : y ∈ U) : row y ≤ M := Finset.le_sup' row hy
  have hk (z : Site d) : 0 < WP2.k z := Real.rpow_pos_of_pos (by positivity) _
  have hM : 0 < M := by
    obtain ⟨y, hy⟩ := hU
    exact (Finset.sum_pos (fun z _ => hk (y - z)) ⟨y, hy⟩).trans_le (hrow y hy)
  have hscaled (x : Site d) : scale * row x ≤ M := by
    obtain ⟨y, hy, hmin⟩ := U.exists_min_image (fun y => rad (x - y)) hU
    calc
      scale * row x = ∑ z ∈ U, scale * WP2.k (x - z) := Finset.mul_sum ..
      _ ≤ row y := Finset.sum_le_sum fun z hz =>
        scaled_kernel_le_of_nearest hd x y z (hmin z hz)
      _ ≤ M := hrow y hy
  let μ : U → ℝ := fun _ => scale / M
  have hμ (u : U) : 0 ≤ μ u := by
    dsimp only [μ, scale]
    positivity
  have hpotential (x : Site d) : (∑ u : U, WP2.k (x - u.val) * μ u) ≤ 1 := by
    change (∑ u : U, WP2.k (x - u.val) * (scale / M)) ≤ 1
    rw [← Finset.sum_mul, Finset.sum_coe_sort U (fun z => WP2.k (x - z)),
      ← mul_div_assoc, mul_comm _ scale]
    exact (div_le_one hM).2 (hscaled x)
  change scale * (U.card : ℝ) / M ≤ Cap U
  unfold Cap
  apply le_csSup
  · refine ⟨(U.card : ℝ), ?_⟩
    rintro mass ⟨ν, hν, hνPotential, rfl⟩
    have hkzero : WP2.k (0 : Site d) = 1 := by
      simp [WP2.k, WP2.ModelChecks.rad_eq_norm]
    have hνle (u : U) : ν u ≤ 1 := by
      have h := Finset.single_le_sum
        (f := fun v : U => WP2.k (u.val - v.val) * ν v)
        (fun v _ => mul_nonneg (hk _).le (hν v)) (Finset.mem_univ u)
      simpa only [sub_self, hkzero, one_mul] using h.trans (hνPotential u.val)
    calc
      _ ≤ ∑ _u : U, (1 : ℝ) := Finset.sum_le_sum fun u _ => hνle u
      _ = (U.card : ℝ) := by simp
  · refine ⟨μ, hμ, hpotential, ?_⟩
    simp only [μ, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [← mul_div_assoc, mul_comm (U.card : ℝ) scale]

end MSF.Highdim
