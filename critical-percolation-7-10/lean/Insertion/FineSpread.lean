module

public import Insertion.FineCover

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Bound each impulse by three times the row-specific geometric rate. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

open Factors

theorem cover_feed (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point)
    {v : Factors} (hv : v.Good) : nextFeed p A (v.value p) ≤ (refineStep v j).value p := by
  rw [refineStep,fine_prices_value]
  exact (visit_costs h hw hr A hv).fine_step h

theorem cover_output (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A S : Finset Point)
    (n : ℕ) : massAtEnd p A S (n+1) ≤ scaled (rhythm j n) ((coverRow j).value p) := by
  induction n with
  | zero =>
    rw [massAtEnd_succ,rhythm,pow_zero]
    have ht := end_dom h A S
    rw [← last_value] at ht
    exact (next_le h A ht).trans ((cover_feed h hw hr A (last_good j)).trans
      (within_value (cover_first j).1 p))
  | succ n ih =>
    have ht := (cover_feed h hw hr A (cover_first j).2).trans (within_value (cover_again j) p)
    rw [massAtEnd_succ]
    apply (next_le h A ih).trans
    intro i u b
    unfold nextFeed scaled
    rw [transfer_factor]
    exact (mul_le_mul_of_nonneg_left (ht i u b) (rhythm_nn _ _)).trans_eq
      (by rw [scaled,rhythm_next,mul_assoc])

def nearRate (j : Fin 6) (n : ℕ) := rhythm j n * visitRate j (coverRow j)
def farRate (j : Fin 6) : ℕ → ℝ
  | 0 => feeAfter j (last j)
  | n+1 => rhythm j n * feeAfter j (coverRow j)

theorem fine_spread (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (A S : Finset Point) (n : ℕ) :
    Nonempty (SpreadCost p A (massAtEnd p A S (n+1)) (nearRate j n) (farRate j n)) := by
  have hi := (cover_first j).2
  have hl := visit_costs h hw hr A hi
  have hh : ∃ k, Nonempty (SpreadCost p A (massAtEnd p A S (n+1)) k (farRate j n)) := by
    cases n with
    | zero => exact ⟨_,spread_mass h hw hr A S 1⟩
    | succ n =>
      obtain ⟨hf⟩ := spread_step h hw hr A hi
      have ht : massAtEnd p A S (n+2) ≤
          scaled (rhythm j n) (nextFeed p A ((coverRow j).value p)) := by
        rw [massAtEnd_succ]
        apply (next_le h A (cover_output h hw hr A S n)).trans
        intro i u b
        unfold nextFeed scaled
        rw [transfer_factor]
      exact ⟨_,⟨(hf.scale (rhythm_nn j n)).lower ht⟩⟩
  obtain ⟨_,⟨he⟩⟩ := hh
  refine ⟨he.tighten (mul_nonneg (rhythm_nn j n) (hl.sp.trans (le_max_left _ _))) ?_⟩
  intro B u z
  apply (visit_dom p A B u z (cover_output h hw hr A S n)).trans
  unfold scaled
  simp only [visit,arrive_scale,← mul_sum,mul_left_comm (p:ℝ) (rhythm j n)]
  exact mul_le_mul_of_nonneg_left (hl.both B u z) (rhythm_nn _ _)

theorem fine_prices (j : Fin 6) (n : ℕ) :
    nearRate j n ≤ rhythm j n * (2/1000) ∧
    farRate j n ≤ rhythm j n * (12/1000) := by
  refine ⟨mul_le_mul_of_nonneg_left (cover_fee j).1 (rhythm_nn j n),?_⟩
  cases n with
  | zero => simpa [farRate,rhythm] using (gap_price_one j).1
  | succ n =>
    rw [farRate,rhythm_next,mul_assoc]
    exact mul_le_mul_of_nonneg_left (cover_fee j).2 (rhythm_nn j n)

theorem fine_charge (j : Fin 6) (n : ℕ) :
    chargeRate (nearRate j n) (farRate j n) ≤ rhythm j n * 3 := by
  unfold chargeRate loose zMax
  obtain ⟨a,b⟩ := fine_prices j n
  linarith only [a,b,rhythm_nn j n]

end C710.NoBLE.Directed.Spatial.Cut.Strip
