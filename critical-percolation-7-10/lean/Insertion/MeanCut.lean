module

public import Insertion.MeanMass

@[expose] public section


/-! M17–M19, lines 1159–1533, 1571–1575. Both mass comparisons
are proved for every order. Only the two moments remain. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Continuation Lace Percolation Continuation.Derivative Strip

theorem all_matrix_masses :
    (∀ n, MassAt NoSquare.start_below 0 n) ∧
    ∀ i, ∀ p, ∀ h : OnRow i p, Segment i p → ∀ n, MassAt h.2.2 i.succ n :=
  ⟨matrix_masses Zone.start pin_start strong_start,
    fun _ _ h s => matrix_masses (Zone.row h s) (pin_row h s) (strong_row h s)⟩

theorem later_iff_traces {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
    (hm : ∀ n, MassAt hp j n) : LaterPrices hp j ↔ ∀ n, TraceAt hp j n :=
  ⟨fun h n s => (h n s).2.2,fun h n s => ⟨(hm n s).1,(hm n s).2,h n s⟩⟩

theorem event_estimates_iff_traces :
    EventEstimates ↔ (∀ n, TraceAt NoSquare.start_below 0 n) ∧
      ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → ∀ n, TraceAt h.2.2 i.succ n := by
  apply event_estimates_iff_later.trans
  exact and_congr (later_iff_traces all_matrix_masses.1)
    (forall_congr' fun i => forall_congr' fun _ => forall_congr' fun p =>
      forall_congr' fun h => forall_congr' fun s => later_iff_traces (all_matrix_masses.2 i p h s))

end C710.NoBLE.Directed.Spatial.Cut
