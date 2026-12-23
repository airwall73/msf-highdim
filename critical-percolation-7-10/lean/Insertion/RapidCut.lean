module

public import Insertion.RapidTrace

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The middle ranges reduce to ten pairs. At the start and on the final continuation segment every order is covered. -/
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

def positions (j : Fin 6) : Finset ℕ :=
  ![∅,{2,3,4,5,6},{2,4},{2,4},{2},∅] j

theorem missed (j : Fin 6) {n : ℕ} (ha : 2 ≤ n) (hb : n < Arc.limit j)
    (hc : n ∉ positions j) : Finite.Down.gap j n = false := by
  fin_cases j <;> norm_num [Arc.limit] at hb
  all_goals interval_cases n <;> first | exact (hc (by decide)).elim | decide

theorem all_except (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j)
    {n : ℕ} (hc : n ∉ positions j) : TraceAt h.sub j n := by
  rcases lt_or_ge n 2 with hu|hu
  · exact Arc.first_two h hw hr ha hu
  rcases lt_or_ge n (Arc.limit j) with hv|hv
  · exact order h hw hr ha (Finite.Down.checked j hu hv (missed j hu hv hc))
  exact Arc.order h hw hr ha hv

theorem residual (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j) :
    (∀ n, TraceAt h.sub j n) ↔ ∀ n ∈ positions j, TraceAt h.sub j n := by
  refine ⟨fun ht n _ => ht n,fun ht n => ?_⟩
  by_cases hn : n ∈ positions j
  · exact ht n hn
  exact all_except h hw hr ha hn

end Rapid

end C710.NoBLE.Directed.Spatial.Cut.Strip

namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Continuation Lace Percolation Continuation.Derivative Strip

theorem start_all (n : ℕ) : TraceAt NoSquare.start_below 0 n :=
  Rapid.all_except Zone.start pin_start strong_start avg_start (by simp [Rapid.positions])

theorem last_all (p : unitInterval) (h : OnRow 4 p) (s : Segment 4 p) (n : ℕ) :
    TraceAt h.2.2 (4:Fin 5).succ n :=
  Rapid.all_except (Zone.row h s) (pin_row h s) (strong_row h s) (avg_row h s)
    (by change n ∉ (∅ : Finset ℕ); simp)

theorem event_estimates_iff_rapid :
    EventEstimates ↔ ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p →
      ∀ n ∈ Rapid.positions i.succ, TraceAt h.2.2 i.succ n := by
  apply event_estimates_iff_traces.trans
  rw [and_iff_right start_all]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun h => forall_congr' fun s =>
      Rapid.residual (Zone.row h s) (pin_row h s) (strong_row h s) (avg_row h s)

end C710.NoBLE.Directed.Spatial.Cut
