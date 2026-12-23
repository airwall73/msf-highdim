module

public import Insertion.CostTail

@[expose] public section


/-! M17–M19, 1159–1533, 1571–1575. The high-order tail is
independent of every remaining short-order comparison. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Continuation Lace Percolation Continuation.Derivative Strip

theorem all_large_orders :
    (∀ n, 310 ≤ n → TraceAt NoSquare.start_below 0 n) ∧
    ∀ i, ∀ p, ∀ h : OnRow i p, Segment i p → ∀ n, 310 ≤ n → TraceAt h.2.2 i.succ n :=
  ⟨fun _ => large_order Zone.start pin_start strong_start avg_start,
    fun _ _ h s _ => large_order (Zone.row h s) (pin_row h s) (strong_row h s) (avg_row h s)⟩

theorem traces_iff_short {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
    (ht : ∀ n, 310 ≤ n → TraceAt hp j n) :
    (∀ n, TraceAt hp j n) ↔ ∀ n : Fin 310, TraceAt hp j n := by
  refine ⟨fun h n => h n,fun h n => ?_⟩
  rcases lt_or_ge n 310 with hn|hn
  · exact h ⟨n,hn⟩
  exact ht n hn

theorem event_estimates_iff_short :
    EventEstimates ↔ (∀ n : Fin 310, TraceAt NoSquare.start_below 0 n) ∧
      ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → ∀ n : Fin 310, TraceAt h.2.2 i.succ n := by
  apply event_estimates_iff_traces.trans
  exact and_congr (traces_iff_short all_large_orders.1)
    (forall_congr' fun i => forall_congr' fun _ => forall_congr' fun p =>
      forall_congr' fun h => forall_congr' fun s => traces_iff_short (all_large_orders.2 i p h s))

end C710.NoBLE.Directed.Spatial.Cut
