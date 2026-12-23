module

public import Insertion.RapidMass

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Propagate the improved mass bound, including its average and its single-direction contribution. -/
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

namespace Rapid
open Factors

theorem weighted_output (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A S : Finset Point)
    (n : ℕ) : massAtEnd p A S (n+1) ≤ scaled (rhythm j n * weight0 j) ((coverRow j).value p) := by
  induction n with
  | zero =>
    rw [massAtEnd_succ,rhythm,pow_zero,one_mul]
    have ht := end_dom h A S
    rw [← last_value] at ht
    exact (next_le h A ht).trans ((cover_feed h hw hr A (last_good j)).trans
      (within_value (first j) p))
  | succ n ih =>
    have ht := (cover_feed h hw hr A (cover_first j).2).trans (within_value (cover_again j) p)
    rw [massAtEnd_succ]
    apply (next_le h A ih).trans
    intro i u b
    unfold nextFeed scaled
    rw [transfer_factor]
    exact (mul_le_mul_of_nonneg_left (ht i u b) (mul_nonneg (rhythm_nn _ _) (positive _))).trans_eq
      (by rw [scaled,rhythm_next]; ring)

def near (j : Fin 6) (n : ℕ) := rhythm j n * weight0 j * visitRate j (coverRow j)
def far (j : Fin 6) : ℕ → ℝ
  | 0 => feeAfter j (last j)
  | n+1 => rhythm j n * weight0 j * feeAfter j (coverRow j)

theorem spread (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (A S : Finset Point) (n : ℕ) :
    Nonempty (SpreadCost p A (massAtEnd p A S (n+1)) (near j n) (far j n)) := by
  have hi := (cover_first j).2
  have hl := visit_costs h hw hr A hi
  have hh : ∃ k, Nonempty (SpreadCost p A (massAtEnd p A S (n+1)) k (far j n)) := by
    cases n with
    | zero => exact ⟨_,spread_mass h hw hr A S 1⟩
    | succ n =>
      obtain ⟨hf⟩ := spread_step h hw hr A hi
      have ht : massAtEnd p A S (n+2) ≤
          scaled (rhythm j n * weight0 j) (nextFeed p A ((coverRow j).value p)) := by
        rw [massAtEnd_succ]
        apply (next_le h A (weighted_output h hw hr A S n)).trans
        intro i u b
        unfold nextFeed scaled
        rw [transfer_factor]
      exact ⟨_,⟨(hf.scale (mul_nonneg (rhythm_nn j n) (positive j))).lower ht⟩⟩
  obtain ⟨_,⟨he⟩⟩ := hh
  refine ⟨he.tighten (mul_nonneg (mul_nonneg (rhythm_nn j n) (positive j)) (hl.sp.trans (le_max_left _ _))) ?_⟩
  intro B u z
  apply (visit_dom p A B u z (weighted_output h hw hr A S n)).trans
  unfold scaled
  simp only [visit,arrive_scale,← mul_sum,mul_left_comm (p:ℝ) (rhythm j n * weight0 j)]
  exact mul_le_mul_of_nonneg_left (hl.both B u z) (mul_nonneg (rhythm_nn _ _) (positive _))

theorem by_order (j : Fin 6) (n : ℕ) :
    near j n ≤ rhythm j n * kTop j ∧ far j n ≤ rhythm j n * lTop j := by
  obtain ⟨ha,hb,hc⟩ := spread_table j
  refine ⟨by rw [near,mul_assoc]; exact mul_le_mul_of_nonneg_left ha (rhythm_nn j n),?_⟩
  cases n with
  | zero => simpa [far,rhythm] using hb
  | succ n =>
    rw [far,rhythm_next,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (rhythm_nn j n)

theorem ready (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A S : Finset Point)
    (n : ℕ) :
    Nonempty (SpreadCost p A (massAtEnd p A S (n+1)) (rhythm j n*kTop j) (rhythm j n*lTop j)) := by
  obtain ⟨q⟩ := spread h hw hr A S n
  obtain ⟨hk,hl⟩ := by_order j n
  exact ⟨⟨q.slope,q.pos,fun x => (q.ceiling x).trans hk,fun V x => (q.along V x).trans hl,q.any⟩⟩

theorem pivot_mass (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A S : Finset Point)
    (n : ℕ) (i : Dir) :
    stripCharge p A (massAtEnd p A S (n+1)) i ≤ rhythm j n * kTop j/20 := by
  have hc := (pair_costs h hw hr A (cover_first j).2).same ∅ 0 i
  let t := rhythm j n * weight0 j
  have hn : 0 ≤ t := mul_nonneg (rhythm_nn _ _) (positive _)
  apply le_trans (b:=t * stripCharge p A ((coverRow j).value p) i)
  · simp only [stripCharge,leg_unfold,mul_left_comm t (p:ℝ)]
    apply mul_le_mul_of_nonneg_left _ p.property.1
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [mul_left_comm t]
    exact mul_le_mul_of_nonneg_left (weighted_output h hw hr A S n _ _ b) (res_nn _ _ _ _)
  apply (mul_le_mul_of_nonneg_left hc hn).trans
  have hh : t*(coverRow j).meet j ≤ rhythm j n*kTop j := (mul_le_mul_of_nonneg_left
    (show (coverRow j).meet j ≤ visitRate j (coverRow j) by exact le_max_left _ _) hn).trans (by_order j n).1
  linarith only [hh]

end Rapid

end C710.NoBLE.Directed.Spatial.Cut.Strip
