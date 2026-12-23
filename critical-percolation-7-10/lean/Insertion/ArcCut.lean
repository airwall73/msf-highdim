module

public import Insertion.ArcLow
public import Insertion.ArcFront

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Only the intervening orders can still fail either second moment. The same range applies to each finite endpoint set. -/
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

namespace Arc

def Middle {p : unitInterval} (hp : p < pc nnSteps) (j : Fin 6) :=
  ∀ n : Fin (limit j - 2), TraceAt hp j (n.val+2)

theorem middle_iff (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j) :
    (∀ n, TraceAt h.sub j n) ↔ Middle h.sub j := by
  refine ⟨fun ht n => ht _,fun ht n => ?_⟩
  rcases lt_or_ge n 2 with hn|hn
  · exact first_two h hw hr ha hn
  rcases lt_or_ge n (limit j) with hh|hh
  · simpa only [Nat.sub_add_cancel hn] using ht ⟨n-2,by omega⟩
  exact order h hw hr ha hh

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip

namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Continuation Lace Percolation Continuation.Derivative Strip

theorem event_estimates_iff_arc :
    EventEstimates ↔ Arc.Middle NoSquare.start_below 0 ∧
      ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → Arc.Middle h.2.2 i.succ := by
  apply event_estimates_iff_traces.trans
  exact and_congr (Arc.middle_iff Zone.start pin_start strong_start avg_start)
    (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun h => forall_congr' fun s =>
        Arc.middle_iff (Zone.row h s) (pin_row h s) (strong_row h s) (avg_row h s))

end C710.NoBLE.Directed.Spatial.Cut
