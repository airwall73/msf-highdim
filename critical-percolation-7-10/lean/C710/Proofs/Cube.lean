module

public import C710.Proofs.Geometry

@[expose] public section


/-! The positive majorant of Appendix A.2 and its dimension comparison. -/

noncomputable section
namespace C710.Cube

open Numeric Geometry
open scoped ENNReal

/-- Line 906. Return probability for n independent uniform increments in {−1,0,1}. -/
def returnProb (n : ℕ) : ℝ :=
  ((Finset.univ.filter (fun w : Fin n → Fin 3 =>
    (∑ i, (((w i).val : ℤ) - 1)) = 0)).card : ℝ) / 3 ^ n

theorem return_bounds (n : ℕ) : 0 ≤ returnProb n ∧ returnProb n ≤ 1 := by
  unfold returnProb
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity), one_mul]
  have hc := Finset.card_filter_le (Finset.univ : Finset (Fin n → Fin 3))
    (fun w => (∑ i, (((w i).val : ℤ) - 1)) = 0)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hc
  exact_mod_cast hc

def a (d : ℕ) : ℝ := (3 ^ d : ℝ)⁻¹

/-- Lines 910–916. Majorize the signed series by dropping the negative term. -/
def positiveSum (d j : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((Nat.choose (n + j - 1) (j - 1) : ℝ) *
    (returnProb (n + 2) ^ d + a d ^ 2 * returnProb n ^ d))

/-- A20, line 916. The analytic comparison to the positive series, before truncation.
The justification of the series expansion and tail estimate remains in A17–A20. -/
def PositiveEstimate (d j : ℕ) : Prop :=
  ENNReal.ofReal (walkIntegral (cubeSteps d) j) ≤
    ENNReal.ofReal ((1 - a d) ^ ((j : ℤ) - 2)) * positiveSum d j

/-- A21, line 916. The dimension-seven majorant uses the common larger prefactor. -/
def uniformCost (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - a 7)⁻¹ * positiveSum 7 j

theorem a_le {d : ℕ} (hd : 7 ≤ d) : a d ≤ a 7 :=
  inv_anti₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) hd)

theorem positive_le {d : ℕ} (hd : 7 ≤ d) (j : ℕ) :
    positiveSum d j ≤ positiveSum 7 j := by
  refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
  have hp (k : ℕ) := pow_le_pow_of_le_one (return_bounds k).1 (return_bounds k).2 hd
  have ha : 0 ≤ a d := by unfold a; positivity
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact add_le_add (hp _) (mul_le_mul (pow_le_pow_left₀ ha (a_le hd) _)
    (hp _) (pow_nonneg (return_bounds _).1 _) (sq_nonneg _))

/-- A22, line 916. A single factor (1 − 3⁻⁷)⁻¹ bounds all three powers. -/
theorem factor_le {d j : ℕ} (hd : 7 ≤ d) (hl : 1 ≤ j) (hu : j ≤ 3) :
    (1 - a d) ^ ((j : ℤ) - 2) ≤ (1 - a 7)⁻¹ := by
  have h7 : 0 < 1 - a 7 := by norm_num [a]
  have hd0 : 0 ≤ a d := by unfold a; positivity
  have hi : 1 ≤ (1 - a 7)⁻¹ := by norm_num [a]
  interval_cases j
  · norm_num
    exact inv_anti₀ h7 (sub_le_sub_left (a_le hd) 1)
  · norm_num
    exact hi
  · norm_num
    exact hi.trans (le_add_of_nonneg_right hd0)

/-- A22, line 916. The d = 7 positive majorant controls the integrals in all d ≥ 7. -/
theorem integral_le {d j : ℕ} (hd : 7 ≤ d) (hl : 1 ≤ j) (hu : j ≤ 3)
    (h : PositiveEstimate d j) : ENNReal.ofReal (walkIntegral (cubeSteps d) j) ≤ uniformCost j :=
  h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (factor_le hd hl hu)) (positive_le hd j))

/-- A22, line 916. The degree is at least 2186 and η ≤ 1/2186. -/
theorem degree_bounds {d : ℕ} (hd : 7 ≤ d) :
    2186 ≤ degree (cubeSteps d) ∧ (1 : ℝ) / degree (cubeSteps d) ≤ 1 / 2186 := by
  have hm : 2186 ≤ degree (cubeSteps d) := by
    rw [degree_cube]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 3) hd) 1
  refine ⟨hm, one_div_le_one_div_of_le (by norm_num) ?_⟩
  exact_mod_cast hm

end C710.Cube
