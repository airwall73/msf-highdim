module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring

@[expose] public section


/-! A08 and A11, lines 886–896. Compute a symmetric word sum by
assigning counts to symbols one at a time. Assigning i of the remaining
d positions contributes exactly choose(d,i) times the i-th power of
the one-coordinate multiplicity. -/

namespace C710.BallCount.Grid.Census

open Finset
variable {M : Type*} [CommMonoid M] (a : ℕ → M) (w : ℕ → ℕ) (f : M → ℕ)

/-- Uncompressed iteration over the alphabet 0 through t. -/
def words (t : ℕ) : ℕ → M → ℕ
  | 0, p => f p
  | d+1, p => ∑ j ∈ range (t+1), w j * words t d (p*a j)

/-- Split by the number of occurrences of the last symbol. -/
def count : ℕ → ℕ → M → ℕ
  | 0, d, p => w 0 ^ d * f (p * a 0 ^ d)
  | t+1, d, p => ∑ i ∈ range (d+1),
      d.choose i * (w (t+1)^i * count t (d-i) (p * a (t+1)^i))

theorem split (t d : ℕ) (p : M) :
    words a w f (t+1) d p =
      ∑ i ∈ range (d+1),
        d.choose i * (w (t+1)^i * words a w f t (d-i) (p * a (t+1)^i)) := by
  induction d generalizing p with
  | zero => simp [words]
  | succ d ih =>
    have he := sum_choose_succ_mul
      (fun i j => w (t+1)^i * words a w f t j (p * a (t+1)^i)) d
    simp only [Nat.cast_id] at he
    rw [words, sum_range_succ, he]
    congr 1
    · simp_rw [ih, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show d+1-i = d-i+1 by omega, words, mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_right_comm p (a j)]
      ring
    · rw [ih, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_succ' (a (t+1)), ← mul_assoc p, pow_succ]
      ring

theorem count_eq (t d : ℕ) (p : M) : count a w f t d p = words a w f t d p := by
  induction t generalizing d p with
  | zero =>
    rw [count]
    induction d generalizing p with
    | zero => simp [words]
    | succ d ih =>
      rw [words, sum_range_one, ← ih, pow_succ' (w 0), pow_succ' (a 0), ← mul_assoc p,
        mul_assoc (w 0)]
  | succ t ih =>
    rw [count,split]
    exact sum_congr rfl fun i _ => by rw [ih]

end C710.BallCount.Grid.Census
