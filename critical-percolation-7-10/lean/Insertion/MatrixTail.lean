module

public import Insertion.MatrixWords

@[expose] public section


/-! M18T–M19, line 1575. Bound the infinite remainder of any one
of the positive diagram sums, including either parity separately. -/
noncomputable section
namespace C710.NoBLE
open Finset

theorem envelope_step (N : ℕ) (h : 50 ≤ N) : envelope (N+1) ≤ envelope N * (1/2) := by
  have hp : (50:ℝ) ≤ N := by exact_mod_cast h
  have hb : ((N:ℝ)+1+2)^2 ≤ 2*((N:ℝ)+2)^2 := by nlinarith [sq_nonneg (N:ℝ)]
  unfold envelope
  rw [show N+1-2 = N-2+1 by omega,pow_succ,Nat.cast_add,Nat.cast_one]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 10^16)) (by positivity))
  exact le_of_eq (by ring)

theorem envelope_geometric (n : ℕ) :
    envelope (n+50) ≤ envelope 50 * (1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ+50 = n+50+1 by omega,pow_succ,← mul_assoc]
    exact (envelope_step _ (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem envelope_price : 2 * envelope 50 < 7/10^10 := by norm_num [envelope]

theorem omitted {f : ℕ → ℝ} (hp : ∀ n, 0 ≤ f n)
    (ht : ∀ N, 50 ≤ N → f N ≤ envelope N) :
    Summable (fun n => f (n+50)) ∧ (∑' n, f (n+50)) ≤ 2 * envelope 50 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (envelope 50)
  have hl (n : ℕ) := (ht (n+50) (by omega)).trans (envelope_geometric n)
  have hs := hg.summable.of_nonneg_of_le (fun _ => hp _) hl
  exact ⟨hs, (hs.tsum_le_tsum hl hg.summable).trans_eq
    (hg.tsum_eq.trans (by norm_num; ring))⟩

structure Allowance (f : ℕ → ℝ) (b : ℝ) : Prop where
  sum : Summable f
  bound : ∑' n, f n ≤ b

/-- The finite substitutions still required for a scalar series in M19.
For a parity sum the unused orders have price zero. The set s handles
the j = 0 convention of each of the five formulas (line 1575). -/
structure MatrixTest (f : ℕ → ℝ) (b : ℝ) : Prop where
  pos : ∀ n, 0 ≤ f n
  head : (∑ n ∈ range 50, f n) + 2 * envelope 50 ≤ b
  words : ∃ (d : ℕ) (A : Blocks (Fin d)), ∀ N, 50 ≤ N →
    ∃ s ⊆ range (N-2+1), f N ≤ 100 * ((N:ℝ)+2) * (∑ j ∈ s, A.word (N-2) j)

theorem MatrixTest.allowance {f : ℕ → ℝ} {b : ℝ} (h : MatrixTest f b) :
    Allowance f b := by
  obtain ⟨d,A,ha⟩ := h.words
  obtain ⟨hs,hb⟩ := omitted h.pos fun N hn => by
    obtain ⟨s,hsub,ht⟩ := ha N hn
    exact ht.trans (A.price hsub)
  have hu := (summable_nat_add_iff 50).mp hs
  refine ⟨hu,?_⟩
  rw [← hu.sum_add_tsum_nat_add 50]
  exact (add_le_add le_rfl hb).trans h.head

end C710.NoBLE
