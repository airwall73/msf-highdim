module

public import Insertion.CutCompare
public import Insertion.MatrixCaps

@[expose] public section


/-! N29, lines 749–750 and 1558–1577. Sum the positive stopped-event diagrams. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

variable {p : unitInterval}

theorem bind {f : ℕ → K} {a c v : ℝ} {m : Finite.Inputs} {i : Fin 5}
    (hc : Computed (Finite.matrixRate m i) c) (ht : a+c ≤ v)
    (hl : (∑' x, |(f 0).fn x|) + (∑' x, |(f 1).fn x|) ≤ a)
    (hb : ∀ n, (∑' x, |(f (n+2)).fn x|) ≤ (Finite.atOrder m n i:ℝ)) :
    Bound f v := by
  let g := fun n => if n < 2 then ∑' x, |(f n).fn x| else 0
  have hg : Computed g a := by
    apply Computed.table 2 (fun n hn => ite_eq_right (not_lt.mpr hn))
    simpa [g,sum_range_succ] using hl
  refine ⟨_,(hg.add hc).raise ht,fun n => ?_⟩
  by_cases hn : n < 2
  · simp only [g,Finite.matrixRate,ite_eq_left hn,add_zero,le_refl]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
  simpa [g,Finite.matrixRate,hn] using hb r

/-- Remaining positive comparisons at lines 1558–1575. The first two
orders have a shared allowance. Subsequent orders compare directly to
the two unweighted entries in the exact matrix recurrence. -/
structure MassTests (hp : p < pc nnSteps) (j : Fin 6) : Prop where
  rootLow : (∑' x, |(actual hp 0).xi.fn x|) + (∑' x, |(actual hp 1).xi.fn x|) ≤ 11/400
  branchLow : ∀ i, (∑' x, |((actual hp 0).directed i).fn x|) +
    (∑' x, |((actual hp 1).directed i).fn x|) ≤ 29/5000
  rootHigh : ∀ n, (∑' x, |(actual hp (n+2)).xi.fn x|) ≤
    (Finite.atOrder (Finite.inputs j) n 0:ℝ)
  branchHigh : ∀ i n, (∑' x, |((actual hp (n+2)).directed i).fn x|) ≤
    (Finite.atOrder (Finite.inputs j) n 1:ℝ)

theorem MassTests.bounds {j : Fin 6} {hp : p < pc nnSteps} (t : MassTests hp j)
    (h : 0 < (p:ℝ)) (hu : (p:ℝ) ≤ 3/50) : Bounds p (actual hp) (3/500) :=
  from_masses hp h hu
    (bind (Finite.root_price j) (a:=11/400) (by norm_num) t.rootLow t.rootHigh)
    (fun i => bind (Finite.branch_price j) (a:=29/5000) (by norm_num) (t.branchLow i)
      (t.branchHigh i))

end Cut

end C710.NoBLE.Directed.Spatial
