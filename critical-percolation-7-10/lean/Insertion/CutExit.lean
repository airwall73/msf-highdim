module

public import Insertion.CutBatch

@[expose] public section


/-! N29, lines 749–750, 1571–1577. Every outgoing kernel is bounded by p times the stopped kernel. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

namespace Batch

variable {p : unitInterval} (b : Batch p)

def stopAt (y : Point) := ∑' a, b.w a * X p (b.state a) y

theorem stop_nn (y : Point) : 0 ≤ b.stopAt y :=
  tsum_nonneg fun a => mul_nonneg (b.pos a) measureReal_nonneg

theorem stop_sum (y : Point) : Summable (fun a => b.w a * X p (b.state a) y) :=
  b.bounded (fun _ => measureReal_nonneg) fun _ =>
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem x_sum (hp : p < pc nnSteps) : Summable b.stopAt := by
  have h := b.joint (f:=fun a => X p (b.state a)) (M:=chi p)
    (fun _ _ => measureReal_nonneg) (fun a => by
      let q := b.state a
      have h := tau_shift hp q.origin
      have he (u) : X p q u ≤ (law p).real (connection q.origin u) := stop_le q.block q.via q.origin u p
      have hs := h.1.of_nonneg_of_le (fun _ => measureReal_nonneg) he
      exact ⟨hs,(hs.tsum_le_tsum he h.1).trans_eq h.2⟩)
  exact h.prod_symm.prod

def entry (p : unitInterval) (q : Node) (i : Dir) (u : Point) :=
  ∑' C, P p q (i,u,C)

def exitAt (i : Dir) (u : Point) := ∑' a, b.w a * entry p (b.state a) i u

theorem entry_nn (p : unitInterval) (q : Node) (i : Dir) (u : Point) :
    0 ≤ entry p q i u := tsum_nonneg fun C =>
  weight_nonneg q.block q.via q.origin p (i,u,C)

theorem entry_le (p : unitInterval) (q : Node) (i : Dir) (u : Point) :
    entry p q i u ≤ (p:ℝ) * X p q u := mass_le q.block q.via q.origin u p i

theorem exit_nn (i : Dir) (u : Point) : 0 ≤ b.exitAt i u :=
  tsum_nonneg fun a => mul_nonneg (b.pos a) (entry_nn p _ _ _)

theorem exit_le (i : Dir) (u : Point) : b.exitAt i u ≤ (p:ℝ) * b.stopAt u := by
  have hs := (b.stop_sum u).mul_left (p:ℝ)
  have he (a) : b.w a * entry p (b.state a) i u ≤ (p:ℝ) * (b.w a * X p (b.state a) u) := by
    rw [mul_left_comm (p:ℝ)]
    exact mul_le_mul_of_nonneg_left (entry_le p _ _ _) (b.pos a)
  have ha := hs.of_nonneg_of_le (fun a => mul_nonneg (b.pos a) (entry_nn p _ _ _)) he
  exact (ha.tsum_le_tsum he hs).trans_eq tsum_mul_left

def stopped (hp : p < pc nnSteps) : K := ⟨b.stopAt,b.x_sum hp⟩
def outputAt (hp : p < pc nnSteps) (i : Dir) : K :=
  ⟨b.exitAt i,((b.x_sum hp).mul_left (p:ℝ)).of_nonneg_of_le (b.exit_nn i) (b.exit_le i)⟩

theorem single_stop (p : unitInterval) (q : Node) (y : Point) :
    (singleton p q).stopAt y = X p q y := by simp [stopAt,singleton]

theorem single_exit (p : unitInterval) (q : Node) (i : Dir) (y : Point) :
    (singleton p q).exitAt i y = entry p q i y := by simp [exitAt,singleton]

end Batch

end Cut

end C710.NoBLE.Directed.Spatial
