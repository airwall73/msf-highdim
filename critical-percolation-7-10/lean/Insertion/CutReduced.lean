module

public import Insertion.CutOrigin
public import Insertion.CutDisjoint
public import Insertion.CutStages
public import Insertion.CutDetour

@[expose] public section


/-! M13–M19, lines 1556–1575. At zero use the root double connection
and one open path. At positive orders four columns suffice. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

open Continuation

/-- The first comparison uses lines 1558–1569, the rest 1571–1575. -/
structure PositiveOrders (j : Fin 6) (i : Fin 5) (u : ℕ → K) (w : Point → ℝ) : Prop where
  one : ∀ s : Finset Point, ∑ x ∈ s, |(u 1).fn x| * w x ≤ Finite.lowOne j i
  later : ∀ n, ∀ s : Finset Point, ∑ x ∈ s, |(u (n+2)).fn x| * w x ≤
    (Finite.atOrder (Finite.inputs j) n i : ℝ)

/-- Remaining percolation estimates in one box, lines 1159–1533
and 1556–1575. The first field covers both root estimates of line 1556. -/
structure EventBounds (hp : p < pc nnSteps) (j : Fin 6) : Prop where
  double : Flow.DoublePrices p j
  root : PositiveOrders j 0 (fun n => (actual hp n).xi) (fun _ => 1)
  branch : PositiveOrders j 1 (fun n => (actual hp n).directed firstDir) (fun _ => 1)
  square : PositiveOrders j 2 (fun n => (actual hp n).xi) (fun x => euclidean x^2)
  shifted : PositiveOrders j 3 (fun n => (actual hp n).directed firstDir) (displaced firstDir)

theorem EventBounds.tests (b : EventBounds hp j) (hu : u0 p ≤ Gate.detourPrice j) : FiveTests hp j := by
  have hd := (Flow.double_prices_iff hp).mp b.double
  have H := Gate.direct_zero hd hu
  refine ⟨⟨?_,b.root.one,b.root.later⟩,⟨fun s => (H s).1,b.branch.one,b.branch.later⟩,
    ⟨hd.trace,b.square.one,b.square.later⟩,
    ⟨fun s => (H s).2.1,b.shifted.one,b.shifted.later⟩,⟨fun s => (H s).2.2,?_,?_⟩⟩
  · intro s
    simp only [mul_one]
    exact (((actual hp 0).xi.sum.abs).sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans hd.size
  · exact fun s => Origin.moment (by norm_num : (0:ℝ) < 2) s _
      (b.branch.one s) (b.shifted.one s) (Origin.first j)
  exact fun n s => Origin.moment (by positivity : (0:ℝ) < ((n+2+1:ℕ):ℝ)) s _
    (b.branch.later n s) (b.shifted.later n s) (Origin.order_cost _ _)

/-- INIT, P04 (576, 664–677, 749–755, 769–795), using the same
stopped events at the start and on each of the five segments. -/
structure EventEstimates : Prop where
  start : EventBounds NoSquare.start_below 0
  rows : ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → EventBounds h.2.2 i.succ

theorem EventEstimates.stopped (b : EventEstimates) (bk : ∀ p, Tails.ConnectionBK nnSteps p) :
    StoppedDiagrams :=
  ⟨b.start.tests Detour.initial,
    fun i hi p h s => (b.rows i hi p h s).tests (Detour.on_row h s (bk p))⟩

end C710.NoBLE.Directed.Spatial.Cut
