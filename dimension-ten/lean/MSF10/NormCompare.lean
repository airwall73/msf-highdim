import MSF10.InputDefinitions

/-! Comparing the two lattice norms used by the two developments.

The released `MSF.Highdim` states its two-point bounds with the kernel
`k j z = (1 + rad z) ^ (j - d)` (`rad` the sup norm), while `paperThmD10` uses the Euclidean
`latticeNorm`. This file records the comparison up to constants. -/

noncomputable section

namespace MSF10

open WP2 (Site rad)
open MSF.Highdim

set_option maxHeartbeats 400000

/-- [PROVED] Each coordinate is bounded by the Euclidean norm. -/
theorem abs_coord_le_latticeNorm (z : Site dd) (i : Fin dd) :
    ((z i).natAbs : ℝ) ≤ latticeNorm z := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun j => ((z j : ℝ)) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- [PROVED] The sup norm is at most the Euclidean norm plus one. -/
theorem rad_le_latticeNorm_add_one (z : Site dd) : (rad z : ℝ) ≤ latticeNorm z + 1 := by
  have h1 : ∀ i, (z i).natAbs ≤ ⌈latticeNorm z⌉₊ := by
    intro i
    have h3 : ((z i).natAbs : ℝ) ≤ (⌈latticeNorm z⌉₊ : ℝ) :=
      le_trans (abs_coord_le_latticeNorm z i) (Nat.le_ceil _)
    exact_mod_cast h3
  have h4 : rad z ≤ ⌈latticeNorm z⌉₊ := Finset.sup_le (fun i _ => h1 i)
  have h5 : ((rad z : ℕ) : ℝ) ≤ (⌈latticeNorm z⌉₊ : ℝ) := by exact_mod_cast h4
  have h6 : (⌈latticeNorm z⌉₊ : ℝ) < latticeNorm z + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  linarith

/-- [PROVED] Each coordinate is bounded by the sup norm. -/
theorem abs_coord_le_rad (z : Site dd) (i : Fin dd) : ((z i).natAbs : ℝ) ≤ (rad z : ℝ) := by
  exact_mod_cast Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)

/-- [PROVED] The Euclidean norm is at most `sqrt d` times the sup norm. -/
theorem latticeNorm_le_sqrt_mul_rad (z : Site dd) :
    latticeNorm z ≤ Real.sqrt dd * (rad z : ℝ) := by
  have hterm : ∀ i, ((z i : ℝ)) ^ 2 ≤ ((rad z : ℝ)) ^ 2 := by
    intro i
    have h2 : |(z i : ℝ)| ≤ (rad z : ℝ) := by
      have h1 := abs_coord_le_rad z i
      rwa [Nat.cast_natAbs, Int.cast_abs] at h1
    have h4 : (0 : ℝ) ≤ (rad z : ℝ) := by positivity
    calc ((z i : ℝ)) ^ 2 = |(z i : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ ((rad z : ℝ)) ^ 2 := by
          exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hsum : (∑ i, ((z i : ℝ)) ^ 2) ≤ dd * ((rad z : ℝ)) ^ 2 := by
    calc (∑ i, ((z i : ℝ)) ^ 2) ≤ ∑ _i : Fin dd, ((rad z : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = dd * ((rad z : ℝ)) ^ 2 := by simp
  calc latticeNorm z = Real.sqrt (∑ i, ((z i : ℝ)) ^ 2) := rfl
    _ ≤ Real.sqrt (dd * ((rad z : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt dd * (rad z : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- [PROVED] `1 + rad z <= 2 (1 + |z|)`. -/
theorem one_add_rad_le_two_mul (z : Site dd) :
    1 + (rad z : ℝ) ≤ 2 * (1 + latticeNorm z) := by
  have h := rad_le_latticeNorm_add_one z
  have h2 : (0 : ℝ) ≤ (rad z : ℝ) := by positivity
  have h3 : (0 : ℝ) ≤ latticeNorm z := Real.sqrt_nonneg _
  linarith

/-- [PROVED] `1 + |z| <= (1 + sqrt d) (1 + rad z)`. -/
theorem one_add_latticeNorm_le (z : Site dd) :
    1 + latticeNorm z ≤ (1 + Real.sqrt dd) * (1 + (rad z : ℝ)) := by
  have h := latticeNorm_le_sqrt_mul_rad z
  have h2 : (0 : ℝ) ≤ (rad z : ℝ) := by positivity
  have h3 : (1 : ℝ) ≤ Real.sqrt dd := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith [h, h2, h3, Real.sqrt_nonneg (dd : ℝ)]

/-- [PROVED] y ^ (-(m : Z)) = (y ^ m)^{-1}. -/
theorem zpow_neg_eq_inv (y : ℝ) (m : ℕ) : y ^ (-(m : ℤ)) = (y ^ m)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

/-- [PROVED] The Euclidean weight is at most 2 ^ m times the sup-norm weight. -/
theorem zpow_neg_le_rad (m : ℕ) (y : Site dd) :
    (1 + latticeNorm y) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ m * (1 + (rad y : ℝ)) ^ (-(m : ℤ)) := by
  have h2 : (0 : ℝ) < 1 + (rad y : ℝ) := by
    have h2' : (0 : ℝ) ≤ (rad y : ℝ) := Nat.cast_nonneg (rad y)
    linarith
  have h3 : (0 : ℝ) < 1 + latticeNorm y := by
    show (0 : ℝ) < 1 + Real.sqrt (∑ i, ((y i : ℝ)) ^ 2)
    have h3' : (0 : ℝ) ≤ Real.sqrt (∑ i, ((y i : ℝ)) ^ 2) := Real.sqrt_nonneg _
    linarith
  rw [zpow_neg_eq_inv (1 + latticeNorm y) m, zpow_neg_eq_inv (1 + (rad y : ℝ)) m]
  have h6 : (1 + (rad y : ℝ)) ^ m ≤ 2 ^ m * (1 + latticeNorm y) ^ m := by
    have h1 : 1 + (rad y : ℝ) ≤ 2 * (1 + latticeNorm y) := one_add_rad_le_two_mul y
    have h4 := pow_le_pow_left₀ (le_of_lt h2) h1 m
    have h5 : (2 * (1 + latticeNorm y)) ^ m = 2 ^ m * (1 + latticeNorm y) ^ m := mul_pow _ _ _
    rw [h5] at h4
    exact h4
  have h7 : (2 ^ m * (1 + latticeNorm y) ^ m)⁻¹ ≤ ((1 + (rad y : ℝ)) ^ m)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr h6
  have h8 : (2 ^ m * (1 + latticeNorm y) ^ m)⁻¹
      = ((2 : ℝ) ^ m)⁻¹ * ((1 + latticeNorm y) ^ m)⁻¹ := mul_inv _ _
  rw [h8] at h7
  calc ((1 + latticeNorm y) ^ m)⁻¹
      = (2 : ℝ) ^ m * (((2 : ℝ) ^ m)⁻¹ * ((1 + latticeNorm y) ^ m)⁻¹) := by field_simp
    _ ≤ (2 : ℝ) ^ m * ((1 + (rad y : ℝ)) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_left h7 (by positivity)

/-- [PROVED] The sup-norm weight is at most (1 + sqrt d) ^ m times the Euclidean weight. -/
theorem zpow_neg_rad_le (m : ℕ) (y : Site dd) :
    (1 + (rad y : ℝ)) ^ (-(m : ℤ)) ≤ (1 + Real.sqrt dd) ^ m * (1 + latticeNorm y) ^ (-(m : ℤ)) := by
  have h2 : (0 : ℝ) < 1 + (rad y : ℝ) := by
    have h2' : (0 : ℝ) ≤ (rad y : ℝ) := Nat.cast_nonneg (rad y)
    linarith
  have h3 : (0 : ℝ) < 1 + latticeNorm y := by
    show (0 : ℝ) < 1 + Real.sqrt (∑ i, ((y i : ℝ)) ^ 2)
    have h3' : (0 : ℝ) ≤ Real.sqrt (∑ i, ((y i : ℝ)) ^ 2) := Real.sqrt_nonneg _
    linarith
  rw [zpow_neg_eq_inv (1 + latticeNorm y) m, zpow_neg_eq_inv (1 + (rad y : ℝ)) m]
  have h6 : (1 + latticeNorm y) ^ m ≤ ((1 + Real.sqrt dd) * (1 + (rad y : ℝ))) ^ m :=
    pow_le_pow_left₀ h3.le (one_add_latticeNorm_le y) m
  have h7 : (((1 + Real.sqrt dd) * (1 + (rad y : ℝ))) ^ m)⁻¹ ≤ ((1 + latticeNorm y) ^ m)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr h6
  have h8 : (((1 + Real.sqrt dd) * (1 + (rad y : ℝ))) ^ m)⁻¹
      = ((1 + Real.sqrt dd) ^ m)⁻¹ * ((1 + (rad y : ℝ)) ^ m)⁻¹ := by
    rw [mul_pow, mul_inv]
  rw [h8] at h7
  calc ((1 + (rad y : ℝ)) ^ m)⁻¹
      = (1 + Real.sqrt dd) ^ m * (((1 + Real.sqrt dd) ^ m)⁻¹ * ((1 + (rad y : ℝ)) ^ m)⁻¹) := by
        field_simp
    _ ≤ (1 + Real.sqrt dd) ^ m * ((1 + latticeNorm y) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_left h7 (by positivity)

end MSF10
