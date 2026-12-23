module

public import C710.Proofs.Weights

@[expose] public section


/-! The order-zero term in the classical lace expansion of §2.2. -/

noncomputable section
namespace C710.Lace

open MeasureTheory Tails

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {f T : Site d → ℝ} {C a : ℝ}

/-- LBCH1 and LBK, lines 195 and 275. Two connections have disjoint
finite sets of open bonds witnessing them. -/
def doubleEvent (x : Site d) : Set (Configuration d) :=
  {ω | ∃ A B : Finset (Sym2 (Site d)), Disjoint A B ∧ (A : Set _) ⊆ ω ∧ (B : Set _) ⊆ ω ∧
    (A : Set _) ∈ connection 0 x ∧ (B : Set _) ∈ connection 0 x}

/-- LBCH1, lines 176–190 and 275. External order-zero majorant off the origin. -/
def OrderZeroBound (S : Set (Site d)) (p : unitInterval) (f : Site d → ℝ) : Prop :=
  ∀ x ≠ 0, |f x| ≤ (bondLaw S p).real (doubleEvent x)

/-- LBK, lines 195 and 275–276. The BK input specialized to two finite
connection witnesses on the same graph. -/
def DoubleBK (S : Set (Site d)) (p : unitInterval) : Prop :=
  ∀ x ≠ 0, (bondLaw S p).real (doubleEvent x) ≤ tau S p x * tau S p x

/-- L15, lines 195 and 275–276. A common critical square bounds the
order-zero diagram off the origin throughout the subcritical interval. -/
theorem order_zero_le (hp : p ≤ pc S) (hBCH : OrderZeroBound S p f) (hBK : DoubleBK S p) :
    ∀ x ≠ 0, |f x| ≤ tau S (pc S) x ^ 2 := by
  intro x hx
  rw [sq]
  exact (hBCH x hx).trans ((hBK x hx).trans
    (mul_self_le_mul_self (show 0 ≤ tau S p x from measureReal_nonneg)
      (Coupling.tau_mono S hp x)))

/-- L15, lines 275–276. Equation (4) controls both the mass and the 9/4
moment of the two-edge majorant, with summable bounds independent of z. -/
theorem square_moment (h : Bounds T C) {b : ℝ} (hb : 0 ≤ b) (hb' : b < 3) :
    Summable (fun x => bracket x ^ b * T x ^ 2) := by
  have hc := h.const
  have hs := weighted_sum h.nonneg (show 0 ≤ b / 2 by positivity)
    (show (0 : ℝ) ≤ 2 by norm_num) (by positivity) (shell_low h (by norm_num) le_rfl)
    (by linarith)
  refine hs.congr fun x => ?_
  rw [Real.rpow_two, mul_pow, ← Real.rpow_mul_natCast (bracket_pos x).le]
  norm_num

/-- L15, lines 171–172 and 275–276. Place a on one factor of the square
and 1/2 on the other to obtain the 5/3-power bound. -/
theorem square_lp (h : Bounds T C) (ha : Decay T a) :
    Summable (fun x => (bracket x ^ (a + 1 / 2) * T x ^ 2) ^ (5 / 3 : ℝ)) := by
  obtain ⟨D, hd, hdec⟩ := ha
  have hc := h.const
  have hs := weighted_sum h.nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 5 / 3) (by positivity)
    (shell_low h (by norm_num) (by norm_num)) (by norm_num)
  refine (hs.mul_left (D ^ (5 / 3 : ℝ))).of_nonneg_of_le
    (fun x => Real.rpow_nonneg (mul_nonneg (weight_nonneg _ _) (sq_nonneg _)) _) ?_
  intro x
  have hx := hdec x
  rw [abs_of_nonneg (h.nonneg x)] at hx
  have hn := mul_nonneg (weight_nonneg (1 / 2) x) (h.nonneg x)
  rw [← Real.mul_rpow hd hn]
  apply Real.rpow_le_rpow (mul_nonneg (weight_nonneg _ _) (sq_nonneg _)) _ (by norm_num)
  rw [Real.rpow_add (bracket_pos x)]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hx hn)

/-- L15, lines 195 and 275–276. From LBCH1, LBK and TAIL the order-zero
term has finite mass and satisfies both (6) and (7). -/
theorem order_zero (hp : p ≤ pc S) (hBCH : OrderZeroBound S p f) (hBK : DoubleBK S p)
    (h : Bounds (tau S (pc S)) C) :
    Summable (fun x => |f x|) ∧ Moment f (9 / 4) 1 ∧
      ∀ a, Decay (tau S (pc S)) a → weightedLp f (a + 1 / 2) := by
  have hf := order_zero_le hp hBCH hBK
  have hm {b : ℝ} (hb : 0 ≤ b) (hb' : b < 3) : Moment f b 1 :=
    moment_of_bound (by norm_num) (by simpa using square_moment h hb hb') hf
  refine ⟨?_, hm (by norm_num) (by norm_num), fun a ha =>
    moment_lp.mp (moment_of_bound (by norm_num) (square_lp h ha) hf)⟩
  simpa using moment_one.mp (hm le_rfl (by norm_num))

end C710.Lace
