module

public import C710.Proofs.AllPlacements

@[expose] public section


/-! Polynomial loss in the order variable in §2.2. -/

noncomputable section
namespace C710.Isolation

open Marks
open scoped ENNReal

variable {r A B : ℝ}

/-- LADDER, lines 215–218 and 275–277. The exponential rate may
always be increased strictly, even if the original rate is zero. -/
theorem rate {ρ : ℝ≥0∞} (h : ρ < 1) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ρ ≤ ENNReal.ofReal r := by
  obtain ⟨x,hx,hx'⟩ := exists_between h
  have hf := ne_top_of_lt (hx'.trans ENNReal.one_lt_top)
  have he := ENNReal.ofReal_toReal hf
  exact ⟨x.toReal,ENNReal.toReal_pos (bot_lt_of_lt hx).ne' hf,
    ENNReal.ofReal_lt_one.mp (he.trans_lt hx'),hx.le.trans he.ge⟩

/-- LADDER, lines 205–218. Uniform absorption of three missing pairs
and the shift by one from diagram index to lace order. -/
theorem pay (n : ℕ) (hr : 0 < r) (hr' : r < 1) :
    r^(n-3) ≤ r^(n+1) / r^4 := by
  rw [le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_of_le_one hr.le hr'.le (by omega)

/-- LADDER, lines 205–218 and 277. Exact combined cost of two choices
of position and the powers of the two route lengths. -/
theorem polynomial (n k : ℕ) (hr : 0 < r) (hr' : r < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * r^(n+1) + ((2*n+3:ℕ):ℝ)^k * (((2*n+3:ℕ):ℝ)^2 * (B^5*r^(n-3))) ≤
    (A + 3^(k+2)*B^5/r^4) * (((n+1:ℕ):ℝ)^(k+2)*r^(n+1)) := by
  rw [add_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by push_cast; simp))) hA
  calc
    _ = ((2*n+3:ℕ):ℝ)^(k+2) * (B^5 * r^(n-3)) := by rw [pow_add,mul_assoc]
    _ ≤ (3*((n+1:ℕ):ℝ))^(k+2) * (B^5 * (r^(n+1) / r^4)) := by
      apply mul_le_mul _ (mul_le_mul_of_nonneg_left (pay n hr hr') (by positivity))
        (by positivity) (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith
    _ = _ := by rw [mul_pow]; ring

/-- LADDER, lines 195, 205–218 and 277. Return to real constants after
performing all diagram summations with nonnegative extended values. -/
theorem polynomial_bound (n : ℕ) (a b : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ENNReal.ofReal A * ENNReal.ofReal r ^ (n+1) + loss n a b *
      (↑((2*n+3)^2 : ℕ) * (ENNReal.ofReal B ^ 5 * ENNReal.ofReal r ^ (n-3))) ≤
    ENNReal.ofReal ((A + 3^(⌈a+b⌉₊+2)*B^5/r^4) *
      (((n+1:ℕ):ℝ)^(⌈a+b⌉₊+2)*r^(n+1))) := by
  have hh := ENNReal.ofReal_le_ofReal (polynomial n ⌈a+b⌉₊ hr hr' hA hB)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hA,ENNReal.ofReal_pow hr.le,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hB,ENNReal.ofReal_pow hr.le] at hh
  simpa only [loss,ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast,Nat.cast_pow]
    using hh

end C710.Isolation
