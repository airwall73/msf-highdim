module

public import C710.Proofs.PlacedExteriors

@[expose] public section


/-! Combining the marked local sums with both exteriors, at fixed order. -/

noncomputable section
namespace C710.Isolation

open Blocks Marks Routes Packing Lace
open scoped ENNReal

variable {d n : ℕ} {S : Set (Site d)} {p : unitInterval} {a b : ℝ} {e f : Tag}
  {W : PositiveKernel d} {r M : ℝ≥0∞}

/-- L10, lines 211–213. Exhaustive locations of the first mark, including order one. -/
theorem locations (h : e.1 < 2*n+3) :
    e.1 = 0 ∨ e.1 = 2*n+2 ∨ (∃ i ≤ n, e.1 = 2*i+1) ∨ (∃ i < n, e.1 = 2*i+2) := by
  by_cases hp : e.1 % 2 = 1
  · exact Or.inr (Or.inr (Or.inl ⟨e.1/2, by omega,by omega⟩))
  by_cases hl : e.1 = 0
  · exact .inl hl
  by_cases hr : e.1 = 2*n+2
  · exact .inr (.inl hr)
  exact Or.inr (Or.inr (Or.inr ⟨(e.1-2)/2,by omega,by omega⟩))

/-- LADDER, lines 211–226. Each of the four cuts has the same bound,
with at most three lost factors, including short and reversed chains. -/
theorem placement (h : Admissible S) (hb : blockBound S p r) (hM : 1 ≤ M) (hr : r ≤ 1)
    (hp : (e,f) ∈ positions n)
    (hl : PiecesAt (placed S p n a b e f) W n e (fun _ _ z => z ≤ M)) :
    (∑' x, W x * (placed S p n a b e f).full n 0 x) ≤ M^5 * r^(n-3) := by
  let K := placed S p n a b e f
  have hL := placed_front h hb hM hr hl
  have hR := placed_back h hb hM hr hl
  have ht := back_moves S p n a b e f
  rcases locations (position hp).1 with he|he|⟨i,hi,he⟩|⟨i,hi,he⟩
  · rw [Chain.at_left]
    exact (pull_right (g := fun _ => (K.left ◇ K.P 0) 0)
      (hR 0 n (by omega) (by omega)) (ht 0 n) (hl.initial he)).trans (end_loss hM hr)
  · rw [Chain.at_right]
    exact (pull_left (g := K.right ◇ rev (K.P n)) (hL n le_rfl (by omega))
      (hl.terminal he)).trans (end_loss hM hr)
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
    have hcut := K.at_first i j
    rw [← hj] at hcut
    change (∑' x, W x * K.full n 0 x) ≤ _
    rw [hcut]
    exact (pull_both (hL i hi (by omega)) (hR i j hj.symm (by omega)) (ht i j)
      (hl.first i hi he)).trans (two_losses M hr (by omega))
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
    have hcut := K.at_second i j
    rw [show i+j+1 = n by omega] at hcut
    change (∑' x, W x * K.full n 0 x) ≤ _
    rw [hcut]
    exact (pull_both (hL i hi.le (by omega)) (hR (i+1) j hj.symm (by omega)) (ht (i+1) j)
      (hl.second i hi he)).trans (two_losses M hr (by omega))

end C710.Isolation
