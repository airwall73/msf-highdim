module

public import Insertion.BallBound
public import C710.Proofs.Comparison
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section


/-! A11, lines 884–894. The arithmetic goals below contain only a finite
signed-permutation sum and the explicit error expressions of A07.
They must still be certified for the three published rows. -/
noncomputable section
namespace C710.BallCount.Grid

open Finset Numeric

variable {d P n R : ℕ} [NeZero P] {a T : ℝ}

/-- Use a radius for the numerator and a lower endpoint for the gap. -/
def priceUpper (j δ : ℝ) (h : ℕ) := (|j|+δ)^2 * (1-(j+δ))⁻¹^h

theorem price_le {x j δ : ℝ} (he : |j-x| ≤ δ) (hg : j+δ < 1) (h : ℕ) :
    price x h ≤ priceUpper j δ h := by
  have hx : x ≤ j+δ := by linarith [(abs_le.mp he).1]
  have ha : |x| ≤ |j|+δ := by
    have hh := abs_sub_abs_le_abs_sub x j
    rw [abs_sub_comm x j] at hh
    linarith
  rw [price,priceUpper,← sq_abs x]
  have hp : 0 < 1-(j+δ) := sub_pos.mpr hg
  have hp' : 0 < 1-x := by linarith
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 2)
    (pow_le_pow_left₀ (inv_pos.mpr hp').le
      (by simpa only [one_div] using one_div_le_one_div_of_le hp (sub_le_sub_left hx 1)) h) (by positivity) (sq_nonneg _)

/-- Finite sum on the nonzero classes with the constant-mode error included. -/
def sumCost (T : ℝ) (n : ℕ) (f : Node d P → ℝ) :=
  ((P:ℝ)^d)⁻¹ * (timeWeight (n+1) T +
    ∑ x ∈ representatives d P, (multiplicity x : ℝ) * f x)

def exactCost (d R P : ℕ) [NeZero P] (a T : ℝ) (n : ℕ) :=
  sumCost T n (fun x : Node (d+1) P => price (stepSymbol (ballSteps (d+1) R) (mode x)) (n+1)) +
    errors d R n a T

/-- A10–A11, lines 890–894. A table bounded by one and accurate to
2⁻²⁵ gives rigorous endpoints for the exact mode contributions. -/
structure Table (d R P : ℕ) [NeZero P] where
  value : Node d P → Fin d → ℕ → ℝ
  constant : ∀ x ∈ representatives d P, ∀ i, value x i 0 = 1
  bounded : ∀ x ∈ representatives d P, ∀ i, ∀ j ≤ R, |value x i j| ≤ 1
  accurate : ∀ x ∈ representatives d P, ∀ i, ∀ j ∈ Icc 1 R,
    |value x i j - angles (mode x) i j| ≤ 1/2^25
  margin : ∀ x ∈ representatives d P, estimate R (value x) + R*(1/2^25:ℝ) < 1

theorem table_bound (hr : 0 < R) (u : Table (d+1) R P) (a T : ℝ) (n : ℕ) :
    exactCost d R P a T n ≤ sumCost T n (fun x =>
      priceUpper (estimate R (u.value x)) (R*(1/2^25:ℝ)) (n+1)) + errors d R n a T := by
  unfold exactCost sumCost
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (price_le
    (estimate_error hr _ _ (u.constant x hx) (u.bounded x hx) (by norm_num) (u.accurate x hx))
    (u.margin x hx) _) (by positivity)

theorem exact_bound (P : ℕ) [NeZero P] (hd : 2*(n+1) < d+1) (hr : 2 ≤ R)
    (ha : 0 < a) (hu : a < Real.pi) (ht : 0 < T) :
    walkIntegral (ballSteps (d+1) R) (n+1) ≤ exactCost d R P a T n := by
  refine (integral_bound P hd hr ha hu ht).trans_eq ?_
  unfold short exactCost sumCost
  rw [weighted (R := R) (by omega) (d+1) P (fun j => price j (n+1))]

/-- A11, lines 884–894. Three explicit enclosures in millionths. -/
def Certificate (d R P : ℕ) [NeZero P] (a T x y z : ℝ) : Prop :=
  exactCost d R P a T 0 ≤ x/10^6 ∧ exactCost d R P a T 1 ≤ y/10^6 ∧
    exactCost d R P a T 2 ≤ z/10^6

theorem row {x y z : ℝ} (hd : 6 ≤ d) (hr : 2 ≤ R) (ha : 0 < a) (hu : a < Real.pi)
    (ht : 0 < T) (hc : Certificate d R P a T x y z) :
    Comparison.Row (ballSteps (d+1) R) x y z :=
  ⟨(exact_bound (n := 0) P (by omega) hr ha hu ht).trans hc.1,
   (exact_bound (n := 1) P (by omega) hr ha hu ht).trans hc.2.1,
   (exact_bound (n := 2) P (by omega) hr ha hu ht).trans hc.2.2⟩

/-- BALL7, lines 426–430 and 884–894. -/
theorem ball7 (h : Certificate 6 4 48 (231/100) 1136 592 934 3559) :
    Comparison.Row (ballSteps 7 4) 592 934 3559 :=
  row (by decide) (by decide) (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num) h

/-- BALL8, lines 426–431 and 884–894. -/
theorem ball8 (h : Certificate 7 3 30 (255/100) 775 1475 2035 3884) :
    Comparison.Row (ballSteps 8 3) 1475 2035 3884 :=
  row (by decide) (by decide) (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num) h

/-- BALL9, lines 426–432 and 884–894. -/
theorem ball9 (h : Certificate 8 3 18 3 540 1016 1291 2077) :
    Comparison.Row (ballSteps 9 3) 1016 1291 2077 :=
  row (by decide) (by decide) (by norm_num) Real.pi_gt_three (by norm_num) h

end C710.BallCount.Grid
