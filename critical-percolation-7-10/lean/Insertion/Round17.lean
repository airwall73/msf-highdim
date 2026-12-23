module

public import Insertion.Round16
public import Insertion.StripReduction

@[expose] public section


/-! M13–M19, 1159–1173 and 1556–1575. Exact scope of the remaining
THM input. Both double-connection estimates are proved in every box.
All four positive-order comparisons are still required. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Continuation Lace Percolation Continuation.Derivative

/-- M13 at the initial point and on the complete continuation intervals. -/
theorem all_double_prices :
    Flow.DoublePrices StartingPoint.start 0 ∧
    ∀ i, ∀ p, OnRow i p → Segment i p → Flow.DoublePrices p i.succ :=
  ⟨Strip.double_start,fun _ _ h s => Strip.double_row h s⟩

/-- The only open columns of EventEstimates are at positive order.
The quantifiers over parameters and finite sets are unchanged. -/
theorem event_estimates_iff_positive_orders :
    let positive := fun {p : unitInterval} (h : p < pc nnSteps) (j : Fin 6) =>
      PositiveOrders j 0 (fun n => (actual h n).xi) (fun _ => 1) ∧
      PositiveOrders j 1 (fun n => (actual h n).directed firstDir) (fun _ => 1) ∧
      PositiveOrders j 2 (fun n => (actual h n).xi) (fun x => euclidean x^2) ∧
      PositiveOrders j 3 (fun n => (actual h n).directed firstDir) (displaced firstDir)
    EventEstimates ↔ positive NoSquare.start_below 0 ∧
      ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → positive h.2.2 i.succ := by
  constructor
  · intro h
    refine ⟨⟨h.start.root,h.start.branch,h.start.square,h.start.shifted⟩,?_⟩
    intro i hi p h₀ s
    have b := h.rows i hi p h₀ s
    exact ⟨b.root,b.branch,b.square,b.shifted⟩
  rintro ⟨⟨a,b,c,d⟩,rows⟩
  refine ⟨⟨Strip.double_start,a,b,c,d⟩,?_⟩
  intro i hi p h s
  obtain ⟨u,v,w,z⟩ := rows i hi p h s
  exact ⟨Strip.double_row h s,u,v,w,z⟩

/-- Both directions use the local finite-witness argument on the
continuation intervals. The criterion's literature inputs are unchanged. -/
theorem event_estimates_iff_stopped : EventEstimates ↔ StoppedDiagrams := by
  constructor
  · intro b
    refine ⟨b.start.tests Detour.initial,?_⟩
    intro i hi p h s
    have hb : (p:ℝ) ≤ 1/2 := by linarith [(row_window h s).hi]
    exact (b.rows i hi p h s).tests (Detour.on_row h s (Strip.local_bk hb))
  intro b
  refine ⟨⟨Strip.double_start,⟨b.start.root.one,b.start.root.later⟩,
    ⟨b.start.branch.one,b.start.branch.later⟩,⟨b.start.square.one,b.start.square.later⟩,
    ⟨b.start.edgeSquare.one,b.start.edgeSquare.later⟩⟩,?_⟩
  intro i hi p h s
  have t := b.rows i hi p h s
  exact ⟨Strip.double_row h s,⟨t.root.one,t.root.later⟩,⟨t.branch.one,t.branch.later⟩,
    ⟨t.square.one,t.square.later⟩,⟨t.edgeSquare.one,t.edgeSquare.later⟩⟩

end C710.NoBLE.Directed.Spatial.Cut
