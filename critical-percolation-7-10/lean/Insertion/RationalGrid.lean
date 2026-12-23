module

public import Insertion.NodeError
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section


/-! A11, lines 886–896. The remaining sums use rational polynomials and
ceilings of rational numbers. Each nonzero mode is rounded up before
weighting. No real-valued comparison or trigonometric evaluation remains
in the integer sum. -/

noncomputable section
namespace C710.BallCount.Grid
open Finset Polynomial
variable {d R m P : ℕ} [NeZero P] {w : ℕ → ℕ}

def factor (R P : ℕ) (w : ℕ → ℕ) (k : ℕ) : ℚ[X] :=
  1 + 2 * ∑ j ∈ range R, C ((entry P w k (j+1):ℚ)/unit - 1) * X^(j+1)

def quotient (m R : ℕ) (p : ℚ[X]) : ℚ :=
  (∑ j ∈ Icc 1 R, p.coeff j) / m

def product (R : ℕ) (w : ℕ → ℕ) (x : Node d P) : ℚ[X] :=
  ∏ i, factor R P w (x i).val

def rounded (m R h : ℕ) (p : ℚ[X]) : ℕ :=
  let j := quotient m R p
  let δ := (R:ℚ)/unit
  if j + δ < 1 then ⌈2^60 * ((|j|+δ)^2 * (1-(j+δ))⁻¹^h)⌉₊ else 0

noncomputable def totalCost (d R P m h : ℕ) [NeZero P] (w : ℕ → ℕ) : ℕ :=
  ∑ x ∈ nodes d P, rounded m R h (product R w x)

omit [NeZero P] in
theorem factor_map (R : ℕ) (w : ℕ → ℕ) (x : Node d P) (i : Fin d) :
    (factor R P w (x i).val).map (algebraMap ℚ ℂ) = polynomial R (sample w x i) := by
  simp [factor, polynomial, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum,
    Polynomial.map_pow, sample, decode, Complex.ofReal_div]

omit [NeZero P] in
theorem quotient_cast (hm : degree (ballSteps d R) = m) (w : ℕ → ℕ) (x : Node d P) :
    (quotient m R (product R w x) : ℝ) = estimate R (sample w x) := by
  have he : (product R w x).map (algebraMap ℚ ℂ) = ∏ i, polynomial R (sample w x i) := by
    rw [product, Polynomial.map_prod]
    exact prod_congr rfl fun i _ => factor_map _ _ _ _
  rw [estimate,numerator,← he,hm,quotient,Complex.re_sum]
  simp [coeff_map]

theorem rounded_le (hr : 0 < R) (hm : degree (ballSteps d R) = m)
    (hw : Valid P w) (hs : Separated d R P) {x : Node d P} (hx : x ∈ nodes d P)
    (h : ℕ) :
    price (stepSymbol (ballSteps d R) (mode x)) h ≤
      (rounded m R h (product R w x):ℝ)/2^60 := by
  have he := estimate_error hr _ _ (sample_zero hw x) (fun i j _ => sample_bound hw x i j)
    (by norm_num : (0:ℝ) ≤ 1/2^25) (fun i j _ => sample_error hw x i j)
  apply (price_le he (checked_table hr hw hs x hx) h).trans
  let j := quotient m R (product R w x)
  let δ := (R:ℚ)/unit
  let q := (2:ℚ)^60 * ((|j|+δ)^2 * (1-(j+δ))⁻¹^h)
  have hu : (q:ℝ) ≤ (⌈q⌉₊:ℝ) := by exact_mod_cast Nat.le_ceil q
  have hs' : j + δ < 1 := by
    have h' := checked_table hr hw hs x hx
    have h'' : ((j + δ : ℚ):ℝ) < 1 := by
      unfold j δ
      push_cast
      rw [quotient_cast hm]
      simpa only [unit, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, one_mul] using h'
    exact_mod_cast h''
  change _ ≤ ((if j + δ < 1 then ⌈q⌉₊ else 0 : ℕ):ℝ)/2^60
  rw [ite_eq_left hs']
  rw [le_div_iff₀ (by positivity),mul_comm,priceUpper]
  unfold q j δ at hu
  push_cast at hu
  rw [quotient_cast hm] at hu
  simpa only [q,j,δ,unit,Nat.cast_pow,Nat.cast_ofNat, div_eq_mul_inv, one_mul] using hu

/-- The constant mode is integrated only to T. -/
theorem total_bound (hr : 0 < R) (hm : degree (ballSteps d R) = m)
    (hw : Valid P w) (hs : Separated d R P) (T : ℝ) (n : ℕ)
    {z : ℕ} (hz : totalCost d R P m (n+1) w ≤ z) :
    sumCost T n (fun x : Node d P =>
      price (stepSymbol (ballSteps d R) (mode x)) (n+1)) ≤
    ((P:ℝ)^d)⁻¹ * (timeWeight (n+1) T + (z:ℝ)/2^60) := by
  rw [sumCost,← weighted hr d P (fun j => price j (n+1))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  refine (sum_le_sum fun x hx => rounded_le hr hm hw hs hx (n+1)).trans ?_
  rw [← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hz) (by positivity)

end C710.BallCount.Grid
