module

public import Insertion.CutAxis
public import Insertion.DiagramBudget

@[expose] public section


/-! M14–M19, lines 1558–1577. Compare the first coordinate to fixed rational prices in each box. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

/-- Preserve the distinction between the shifted moment (3) and the
directed moment about the origin (4). -/
def figures (j : Fin 6) : Figures :=
  ⟨Finite.combined j 0,Finite.combined j 1,Finite.combined j 2,
    Finite.combined j 4,Finite.combined j 3⟩

/-- Positive diagram comparisons. Orders zero and one use lines 1558–1569.
The matrices in lines 1571–1575 pay every subsequent order. -/
structure Column (j : Fin 6) (i : Fin 5) (u : ℕ → K) (w : Point → ℝ) : Prop where
  zero : ∀ s : Finset Point, ∑ x ∈ s, |(u 0).fn x| * w x ≤ Finite.lowZero j i
  one : ∀ s : Finset Point, ∑ x ∈ s, |(u 1).fn x| * w x ≤ Finite.lowOne j i
  later : ∀ n, ∀ s : Finset Point, ∑ x ∈ s, |(u (n+2)).fn x| * w x ≤
    (Finite.atOrder (Finite.inputs j) n i : ℝ)

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

theorem Column.sample {i : Fin 5} {u : ℕ → K} {w : Point → ℝ} (h : Column j i u w) :
    Sample j i u w (Finite.combined j i) :=
  ⟨⟨_,_,h.zero,h.one,le_rfl⟩,h.later⟩

/-- The actual event comparisons left at lines 1159–1533 and 1558–1575. -/
structure FiveTests (hp : p < pc nnSteps) (j : Fin 6) : Prop where
  root : Column j 0 (fun n => (actual hp n).xi) (fun _ => 1)
  branch : Column j 1 (fun n => (actual hp n).directed firstDir) (fun _ => 1)
  square : Column j 2 (fun n => (actual hp n).xi) (fun x => euclidean x^2)
  edgeSquare : Column j 3 (fun n => (actual hp n).directed firstDir) (displaced firstDir)
  origin : Column j 4 (fun n => (actual hp n).directed firstDir) (fun x => euclidean x^2)

theorem FiveTests.axis (t : FiveTests hp j) : AxisTests hp j (figures j) :=
  ⟨t.root.sample,t.branch.sample,t.square.sample,t.edgeSquare.sample,t.origin.sample,
    (Finite.combined_mass j).1,(Finite.combined_mass j).2.1,(Finite.combined_mass j).2.2⟩

end Cut

end C710.NoBLE.Directed.Spatial
