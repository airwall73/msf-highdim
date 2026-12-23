module

public import Insertion.MatrixDecay

@[expose] public section


/-! M17–M19. Matrix product with either starting index and parity-dependent endpoints.
Lines 1571–1575. All bounds are for positive majorants. -/
noncomputable section
namespace C710.NoBLE
open Finset

structure Blocks (ι : Type) [Fintype ι] [DecidableEq ι] where
  B : Matrix ι ι ℝ
  D : Matrix ι ι ℝ
  C : Fin 2 → Matrix ι ι ℝ
  left : ι → ℝ
  right : Fin 2 → ι → ℝ
  b : Collatz B
  d : Collatz D
  cpos : ∀ t i j, 0 ≤ C t i j
  csum : ∀ t i, ∑ j, C t i j ≤ 100
  lpos : ∀ i, 0 ≤ left i
  lsum : ∑ i, left i ≤ 100
  rend : ∀ t i, right t i ≤ 100

def envelope (N : ℕ) : ℝ := 10^16 * (N + (2:ℝ))^2 * (1/4)^(N-2)

namespace Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Blocks ι)

/-- Right index 0 denotes H³, right index 1 denotes H². -/
def word (n j : ℕ) :=
  ∑ i, A.left i * ∑ k, (A.B^j) i k *
    ∑ l, A.C ⟨j%2,by omega⟩ k l *
      ∑ m, (A.D^(n-j)) l m * A.right ⟨n%2,by omega⟩ m

omit [DecidableEq ι] in
theorem combine {a f : ι → ℝ} {u v : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hu : ∑ i, a i ≤ u) (hf : ∀ i, f i ≤ v) (hv : 0 ≤ v) :
    ∑ i, a i * f i ≤ u * v := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hu hv)
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (ha i)

theorem word_le {n j : ℕ} (hj : j ≤ n) : A.word n j ≤ 10^14 * (1/4)^n := by
  unfold word
  calc
    _ ≤ 100 * (10^4 * (1/4)^j * (100 * (10^4 * (1/4)^(n-j) * 100))) :=
      combine A.lpos A.lsum (fun i =>
        combine (A.b.power j i) (A.b.row j i) (fun k =>
          combine (A.cpos _ k) (A.csum _ k) (fun l =>
            combine (A.d.power _ l) (A.d.row _ l) (A.rend _) (by norm_num))
          (by positivity)) (by positivity)) (by positivity)
    _ = _ := by
      conv => rhs; rw [← Nat.add_sub_of_le hj, pow_add]
      ring

/-- Allows both the full sum and shifted sums, as well as a positive
outer factor of at most 100(N+2) for displacement estimates. -/
theorem price {N : ℕ} {s : Finset ℕ} (hs : s ⊆ range (N-2+1)) :
    100 * ((N:ℝ)+2) * (∑ j ∈ s, A.word (N-2) j) ≤ envelope N := by
  have hc : (s.card:ℝ) ≤ N+(2:ℝ) := by
    have hl := card_le_card hs
    rw [card_range] at hl
    exact_mod_cast (show s.card ≤ N+2 by omega)
  have h : ∑ j ∈ s, A.word (N-2) j ≤ ((N:ℝ)+2) * (10^14 * (1/4)^(N-2)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 10^14 * (1/4)^(N-2)))
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := s) fun j hj => A.word_le (Nat.le_of_lt_succ (mem_range.mp (hs hj))))
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 100 * (N+(2:ℝ)))).trans_eq
    (by unfold envelope; ring)

end Blocks
end C710.NoBLE
