import MSF10.Statements

/-! The rational core of `claim25`'s quadrature bound.

`quadratureErrorBound` (in `Statements.lean`) contains `Real.pi` (to the fifth power) and `Real.exp 2`.
The bound `31 / 10^25` is checked here after replacing them by the rational brackets
`pi <= 3.141593` (`Real.pi_lt_d6`) and `exp 2 <= 7.38906` (from `Real.exp_one_lt_d9`). What remains is a
rational inequality, proved case by case; the comparison of the two quantities is the separate step. -/

noncomputable section

namespace MSF10

open private quadratureErrorBound from MSF10.Statements

/-- The quadrature error with `pi` and `exp 2` replaced by their rational upper brackets. -/
def quadratureBoundRat (n : ℕ) : ℝ :=
  let B : ℝ := 1 / (97 * (Nat.choose 96 48 : ℝ) ^ 2)
  (B * 2 ^ 96 * (5 / 2) ^ (n - 1) * ((3141593 / 1000000 : ℝ) * 10 / 4) ^ 5) /
    ((n - 1).factorial * (1 - (2 : ℝ) ^ ((n : ℤ) - 5))) +
  (B * 2 ^ (n - 1) * (738906 / 100000 : ℝ)) / (n - 1).factorial +
  (((3141593 / 1000000 : ℝ) * 10 / 8) ^ 5 * ((2 : ℝ) ^ (100 : ℕ)) ^ ((n : ℤ) - 5)) /
    ((n - 1).factorial * (5 - (n : ℝ)))

set_option maxHeartbeats 1600000

/-- [NUMERICAL] The rational core: `quadratureBoundRat n < 31 / 10^25` for `1 <= n <= 4`. -/
theorem quadratureBoundRat_lt (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 4) :
    quadratureBoundRat n < 31 / 10 ^ 25 := by
  interval_cases n <;>
    norm_num [quadratureBoundRat, Nat.choose]

/-- [PROVED] Replacing `pi` and `exp 2` by their upper rational brackets bounds the quadrature error. -/
theorem quadratureErrorBound_le_rat (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 4) :
    quadratureErrorBound n ≤ quadratureBoundRat n := by
  have hπ : Real.pi ≤ 3.141593 := le_of_lt Real.pi_lt_d6
  have hexp : Real.exp 2 ≤ 738906 / 100000 := by
    have h := Real.exp_one_lt_d9
    have hmul : Real.exp 2 = Real.exp 1 ^ 2 := by
      simpa using Real.exp_nat_mul (n := 2) (x := (1 : ℝ))
    rw [hmul]
    nlinarith [Real.exp_pos 1]
  have hpow1 : (Real.pi * 10 / 4) ^ 5 ≤ ((3141593 / 1000000 : ℝ) * 10 / 4) ^ 5 := by
    apply pow_le_pow_left₀ (by positivity) _ 5
    nlinarith only [hπ]
  have hpow2 : (Real.pi * 10 / 8) ^ 5 ≤ ((3141593 / 1000000 : ℝ) * 10 / 8) ^ 5 := by
    apply pow_le_pow_left₀ (by positivity) _ 5
    nlinarith only [hπ]
  have hden1 : (0 : ℝ) < ((n - 1).factorial * (1 - (2 : ℝ) ^ ((n : ℤ) - 5))) := by
    have h2 : (2 : ℝ) ^ ((n : ℤ) - 5) ≤ 1 / 2 := by
      have hle : ((n : ℤ) - 5) ≤ -1 := by omega
      calc (2 : ℝ) ^ ((n : ℤ) - 5) ≤ 2 ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) hle
        _ = 1 / 2 := by norm_num
    have hf : (0 : ℝ) < ((n - 1).factorial : ℝ) := by positivity
    nlinarith
  have hden2 : (0 : ℝ) < ((n - 1).factorial : ℝ) := by positivity
  have hden3 : (0 : ℝ) < ((n - 1).factorial * (5 - (n : ℝ))) := by
    have h5 : (0 : ℝ) < 5 - (n : ℝ) := by
      have hn4 : (n : ℝ) ≤ 4 := by exact_mod_cast hn
      linarith
    exact mul_pos hden2 h5
  simp only [quadratureErrorBound, quadratureBoundRat]
  have c1 : (1 / (97 * (Nat.choose 96 48 : ℝ) ^ 2) * 2 ^ 96 * (5 / 2) ^ (n - 1)
        * (Real.pi * 10 / 4) ^ 5) / ((n - 1).factorial * (1 - (2 : ℝ) ^ ((n : ℤ) - 5)))
      ≤ (1 / (97 * (Nat.choose 96 48 : ℝ) ^ 2) * 2 ^ 96 * (5 / 2) ^ (n - 1)
        * ((3141593 / 1000000 : ℝ) * 10 / 4) ^ 5)
        / ((n - 1).factorial * (1 - (2 : ℝ) ^ ((n : ℤ) - 5))) := by
    apply div_le_div_of_nonneg_right _ hden1.le
    exact mul_le_mul_of_nonneg_left hpow1 (by positivity)
  have c2 : (1 / (97 * (Nat.choose 96 48 : ℝ) ^ 2) * 2 ^ (n - 1) * Real.exp 2)
        / (n - 1).factorial
      ≤ (1 / (97 * (Nat.choose 96 48 : ℝ) ^ 2) * 2 ^ (n - 1) * (738906 / 100000 : ℝ))
        / (n - 1).factorial := by
    apply div_le_div_of_nonneg_right _ hden2.le
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have c3 : ((Real.pi * 10 / 8) ^ 5 * ((2 : ℝ) ^ (100 : ℕ)) ^ ((n : ℤ) - 5))
        / ((n - 1).factorial * (5 - (n : ℝ)))
      ≤ (((3141593 / 1000000 : ℝ) * 10 / 8) ^ 5 * ((2 : ℝ) ^ (100 : ℕ)) ^ ((n : ℤ) - 5))
        / ((n - 1).factorial * (5 - (n : ℝ))) := by
    apply div_le_div_of_nonneg_right _ hden3.le
    exact mul_le_mul_of_nonneg_right hpow2 (by positivity)
  exact add_le_add (add_le_add c1 c2) c3

/-- [NUMERICAL] claim25's quadrature bound: quadratureErrorBound n < 31 / 10^25 for 1 <= n <= 4. -/
theorem quadratureErrorBound_lt (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 4) :
    quadratureErrorBound n < 31 / 10 ^ 25 :=
  lt_of_le_of_lt (quadratureErrorBound_le_rat n hn1 hn) (quadratureBoundRat_lt n hn1 hn)

end MSF10

