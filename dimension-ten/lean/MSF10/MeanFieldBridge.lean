import MSF10.NormCompare
import MSF10.AsymptoticBounds

/-! `MeanField dd 1` from the Euclidean two-sided bounds.

`MeanField.bounds` uses the sup-norm kernel `WP2.k y = (1 + rad y) ^ (2 - d)` and the released
`t_c 1 y`, which is `tau pc y` definitionally. `NormCompare` converts between the two norms. -/

noncomputable section

namespace MSF10

open WP2 (Site rad)
open MSF.Highdim
open scoped Classical ENNReal Topology


set_option maxHeartbeats 400000

/-- [PROVED] The Euclidean weight is at most `2 ^ 8` times the sup-norm weight. -/
theorem zpow_neg_eight_le_rad (y : Site dd) :
    (1 + latticeNorm y) ^ (-8 : ℤ) ≤ 256 * (1 + (rad y : ℝ)) ^ (-8 : ℤ) := by
  have h2 : (0 : ℝ) < 1 + (rad y : ℝ) := by
    have h2' : (0 : ℝ) ≤ (rad y : ℝ) := Nat.cast_nonneg (rad y)
    linarith
  have h3 : (0 : ℝ) < 1 + latticeNorm y := by
    show (0 : ℝ) < 1 + Real.sqrt (∑ i, ((y i : ℝ)) ^ 2)
    have h3' : (0 : ℝ) ≤ Real.sqrt (∑ i, ((y i : ℝ)) ^ 2) := Real.sqrt_nonneg _
    linarith
  rw [rpow_neg_eight (1 + latticeNorm y) h3, rpow_neg_eight (1 + (rad y : ℝ)) h2]
  have h6 : (1 + (rad y : ℝ)) ^ 8 ≤ 256 * (1 + latticeNorm y) ^ 8 := by
    have h1 : 1 + (rad y : ℝ) ≤ 2 * (1 + latticeNorm y) := one_add_rad_le_two_mul y
    have h4 := pow_le_pow_left₀ (le_of_lt h2) h1 8
    have h5 : (2 * (1 + latticeNorm y)) ^ 8 = 256 * (1 + latticeNorm y) ^ 8 := by
      rw [mul_pow]
      norm_num
    rw [h5] at h4
    exact h4
  have h7 : (256 * (1 + latticeNorm y) ^ 8)⁻¹ ≤ ((1 + (rad y : ℝ)) ^ 8)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr h6
  have h8 : (256 * (1 + latticeNorm y) ^ 8)⁻¹ = (1 / 256) * ((1 + latticeNorm y) ^ 8)⁻¹ := by
    rw [mul_inv]
    norm_num
  rw [h8] at h7
  calc ((1 + latticeNorm y) ^ 8)⁻¹
      = 256 * ((1 / 256) * ((1 + latticeNorm y) ^ 8)⁻¹) := by ring
    _ ≤ 256 * ((1 + (rad y : ℝ)) ^ 8)⁻¹ :=
        mul_le_mul_of_nonneg_left h7 (by norm_num)

/-- [PROVED] The sup-norm weight is at most `(1 + sqrt d) ^ 8` times the Euclidean weight. -/
theorem zpow_neg_eight_rad_le (y : Site dd) :
    (1 + (rad y : ℝ)) ^ (-8 : ℤ) ≤ (1 + Real.sqrt dd) ^ 8 * (1 + latticeNorm y) ^ (-8 : ℤ) := by
  have h2 : (0 : ℝ) < 1 + (rad y : ℝ) := by
    have h2' : (0 : ℝ) ≤ (rad y : ℝ) := Nat.cast_nonneg (rad y)
    linarith
  have h3 : (0 : ℝ) < 1 + latticeNorm y := by
    show (0 : ℝ) < 1 + Real.sqrt (∑ i, ((y i : ℝ)) ^ 2)
    have h3' : (0 : ℝ) ≤ Real.sqrt (∑ i, ((y i : ℝ)) ^ 2) := Real.sqrt_nonneg _
    linarith
  rw [rpow_neg_eight (1 + latticeNorm y) h3, rpow_neg_eight (1 + (rad y : ℝ)) h2]
  have h6 : (1 + latticeNorm y) ^ 8 ≤ ((1 + Real.sqrt dd) * (1 + (rad y : ℝ))) ^ 8 := by
    have h1 : 1 + latticeNorm y ≤ (1 + Real.sqrt dd) * (1 + (rad y : ℝ)) := one_add_latticeNorm_le y
    exact pow_le_pow_left₀ h3.le h1 8
  have h7 : (((1 + Real.sqrt dd) * (1 + (rad y : ℝ))) ^ 8)⁻¹ ≤ ((1 + latticeNorm y) ^ 8)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr h6
  have h8 : (((1 + Real.sqrt dd) * (1 + (rad y : ℝ))) ^ 8)⁻¹
      = ((1 + Real.sqrt dd) ^ 8)⁻¹ * ((1 + (rad y : ℝ)) ^ 8)⁻¹ := by
    rw [mul_pow, mul_inv]
  rw [h8] at h7
  calc ((1 + (rad y : ℝ)) ^ 8)⁻¹
      = (1 + Real.sqrt dd) ^ 8 * (((1 + Real.sqrt dd) ^ 8)⁻¹ * ((1 + (rad y : ℝ)) ^ 8)⁻¹) := by
        field_simp
    _ ≤ (1 + Real.sqrt dd) ^ 8 * ((1 + latticeNorm y) ^ 8)⁻¹ :=
        mul_le_mul_of_nonneg_left h7 (by positivity)

/-- [PROVED] The released mean-field hypothesis `(MF)` at `d = 10`, from the critical asymptotic. -/
theorem meanField_dd_one (h : criticalAsymptotic) : MeanField dd 1 := by
  obtain ⟨c, C, hc0, hcC, hb⟩ := meanField_proved h
  have hdim : 6 < dd := by norm_num [dd]
  have hk : ∀ y : Site dd, WP2.k y = (1 + (rad y : ℝ)) ^ (-8 : ℤ) := by
    intro y
    rw [WP2.k]
    have hexp : (2 : ℝ) - (dd : ℝ) = ((-8 : ℤ) : ℝ) := by norm_num [dd]
    rw [hexp, Real.rpow_intCast]
  have hs : (0 : ℝ) < (1 + Real.sqrt dd) ^ 8 := by positivity
  have hsne : ((1 + Real.sqrt dd) ^ 8) ≠ 0 := ne_of_gt hs
  have hC0 : (0 : ℝ) ≤ C := le_trans hc0.le hcC
  refine ⟨hdim, le_rfl, c * ((1 + Real.sqrt dd) ^ 8)⁻¹, 256 * C, by positivity, ?_, fun y => ?_⟩
  · have h1 : ((1 + Real.sqrt dd) ^ 8)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hs]
      exact one_le_pow₀ (by linarith [Real.sqrt_nonneg (dd : ℝ)])
    have h2 : c * ((1 + Real.sqrt dd) ^ 8)⁻¹ ≤ c := by nlinarith [hc0.le, h1]
    nlinarith [hcC, hc0.le, h2]
  · rw [hk y]
    constructor
    · have hle := zpow_neg_eight_rad_le y
      have hc' : (0 : ℝ) ≤ c * ((1 + Real.sqrt dd) ^ 8)⁻¹ := by positivity
      have hmul : c * ((1 + Real.sqrt dd) ^ 8)⁻¹ * (1 + (rad y : ℝ)) ^ (-8 : ℤ)
          ≤ c * ((1 + Real.sqrt dd) ^ 8)⁻¹
            * ((1 + Real.sqrt dd) ^ 8 * (1 + latticeNorm y) ^ (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_left hle hc'
      have hrw : c * ((1 + Real.sqrt dd) ^ 8)⁻¹
          * ((1 + Real.sqrt dd) ^ 8 * (1 + latticeNorm y) ^ (-8 : ℤ))
          = c * (1 + latticeNorm y) ^ (-8 : ℤ) := by
        field_simp
      calc c * ((1 + Real.sqrt dd) ^ 8)⁻¹ * (1 + (rad y : ℝ)) ^ (-8 : ℤ)
          ≤ c * (1 + latticeNorm y) ^ (-8 : ℤ) := by rw [← hrw]; exact hmul
        _ ≤ tau pc y := (hb y).1
    · have hle := zpow_neg_eight_le_rad y
      have hmul : C * (1 + latticeNorm y) ^ (-8 : ℤ)
          ≤ C * (256 * (1 + (rad y : ℝ)) ^ (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_left hle hC0
      calc tau pc y ≤ C * (1 + latticeNorm y) ^ (-8 : ℤ) := (hb y).2
        _ ≤ C * (256 * (1 + (rad y : ℝ)) ^ (-8 : ℤ)) := hmul
        _ = 256 * C * (1 + (rad y : ℝ)) ^ (-8 : ℤ) := by ring

end MSF10