module

public import Insertion.SpatialPrices

@[expose] public section


/-! M17, M18. Positive matrix bounds in the order estimate (lines 1571–1575). -/
noncomputable section
namespace C710.NoBLE
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def witness (M : Matrix ι ι ℝ) (i : ι) :=
  ∑ n ∈ range 20, (4:ℝ)^n * ∑ j, (M^n) i j

/-- Finite checks on B and its barred counterpart at line 1575. -/
structure Collatz (M : Matrix ι ι ℝ) : Prop where
  pos : ∀ i j, 0 ≤ M i j
  step : ∀ i, ∑ j, M i j * witness M j ≤ witness M i / 4
  ratio : ∀ i j, witness M i ≤ 10^4 * witness M j

namespace Collatz

variable {M : Matrix ι ι ℝ} (h : Collatz M)
include h

theorem power (n : ℕ) (i j) : 0 ≤ (M^n) i j := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (h.pos i k) (ih k)

theorem unit (i) : 1 ≤ witness M i := by
  have hp (n : ℕ) (_ : n ∈ range 20) : 0 ≤ (4:ℝ)^n * ∑ j, (M^n) i j :=
    mul_nonneg (by positivity) (sum_nonneg fun j _ => h.power n i j)
  simpa [Matrix.one_apply,witness] using single_le_sum hp (show 0 ∈ range 20 by decide)

theorem weighted (n : ℕ) (i) :
    ∑ j, (M^n) i j * witness M j ≤ (1/4)^n * witness M i := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp_rw [pow_succ',Matrix.mul_apply,sum_mul,mul_assoc]
    rw [sum_comm]
    calc
      _ = ∑ j, M i j * ∑ k, (M^n) j k * witness M k := by simp_rw [mul_sum]
      _ ≤ ∑ j, M i j * ((1/4)^n * witness M j) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (h.pos i j)
      _ = (1/4)^n * ∑ j, M i j * witness M j := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ (1/4)^n * (witness M i / 4) :=
        mul_le_mul_of_nonneg_left (h.step i) (by positivity)
      _ = _ := by ring

theorem row (n : ℕ) (i) : ∑ j, (M^n) i j ≤ 10^4 * (1/4)^n := by
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le zero_lt_one (h.unit i))
  rw [sum_mul,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.weighted n i) (by norm_num : (0:ℝ) ≤ 10^4))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm (10^4:ℝ)]
  exact mul_le_mul_of_nonneg_left (h.ratio i j) (h.power n i j)

theorem norm (n : ℕ) (i) : ∑ j, |(M^n) i j| ≤ 10^4 * (1/4)^n := by
  simpa only [abs_of_nonneg (h.power n i _)] using h.row n i

end Collatz
end C710.NoBLE
