module

public import Insertion.CutBalance

@[expose] public section


/-! N29, line 749. Alternate the finite expansion, including the additional directed history at order one. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Batch
variable {p : unitInterval}

def tree (hp : p < pc nnSteps) (d : Option Dir) : ℕ → Batch p
  | 0 => Batch.singleton p (d.elim root start)
  | n+1 =>
    let b := (tree hp d n).grow hp
    match d, n with
    | some i, 0 => b.together (extra hp i)
    | _, _ => b

def offset (hp : p < pc nnSteps) (d : Option Dir) (y : Point) :=
  d.elim (0 : ℝ) (fun i => (freeTerm hp i).fn y)

def term (hp : p < pc nnSteps) (d : Option Dir) (n : ℕ) (y : Point) :=
  let b := tree hp d n
  b.stopAt y + (tensor (b.outputAt hp) (shifted hp)).fn y

theorem total_first (hp : p < pc nnSteps) (d : Option Dir) (y : Point) :
    tau nnSteps p y = offset hp d y + term hp d 0 y - (tree hp d 1).rem y := by
  have h := (tree hp d 0).balance hp y
  change _ = term hp d 0 y - _ at h
  conv at h => lhs; rw [show tree hp d 0 = Batch.singleton p (d.elim root start) by rfl,single_rem]
  cases d with
  | none =>
    change G p root y = _ at h
    rw [g_root] at h
    rw [show offset hp none y = 0 from rfl,zero_add]
    exact h
  | some i =>
    have he : (extra hp i).rem y = (freeTerm hp i).fn y + G p (start i) y -
        tau nnSteps p y := (extra_sum hp i y).tsum_eq
    change _ = (freeTerm hp i).fn y + _ -
      (((Batch.singleton p (start i)).grow hp).together (extra hp i)).rem y
    rw [together_rem,he]
    change G p (start i) y = _ - ((Batch.singleton p (start i)).grow hp).rem y at h
    linarith

theorem grow_succ (hp : p < pc nnSteps) (d : Option Dir) (n : ℕ) :
    tree hp d (n+2) = (tree hp d (n+1)).grow hp := by
  cases d <;> rw [tree] <;> simp

theorem telescope (hp : p < pc nnSteps) (d : Option Dir) (n : ℕ) (y : Point) :
    tau nnSteps p y - (offset hp d y + ∑ m ∈ range (n+1), (-1:ℝ)^m * term hp d m y) =
      (-1:ℝ)^(n+1) * (tree hp d (n+1)).rem y := by
  induction n with
  | zero =>
    rw [sum_range_succ,sum_range_zero,pow_zero,one_mul,zero_add,pow_one]
    linarith [total_first hp d y]
  | succ n ih =>
    have h : (tree hp d (n+1)).rem y = term hp d (n+1) y - (tree hp d (n+2)).rem y := by
      rw [grow_succ]
      exact (tree hp d (n+1)).balance hp y
    rw [h] at ih
    rw [sum_range_succ,pow_succ _ (n+1)]
    linarith

theorem bound_last (hp : p < pc nnSteps) (d : Option Dir) {n : ℕ} (hn : 1 ≤ n) (y : Point) :
    |tau nnSteps p y - (offset hp d y + ∑ m ∈ range (n+1), (-1:ℝ)^m * term hp d m y)| ≤
      (tensor ((tree hp d n).outputAt hp) (shifted hp)).fn y := by
  rw [telescope,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg ((tree hp d (n+1)).rem_nn y)]
  obtain _|n := n
  · omega
  rw [grow_succ]
  exact (tree hp d (n+1)).last_le hp y

end Cut

end C710.NoBLE.Directed.Spatial
