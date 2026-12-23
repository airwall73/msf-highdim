module

public import Insertion.Round17
public import Insertion.SpanPhysical

@[expose] public section


/-! M14–M19 (1558–1575). All first-order columns hold for the
actual coefficients without any input from the matrix comparison. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Continuation Lace Percolation Continuation.Derivative

theorem all_first_masses :
    Strip.MassOne NoSquare.start_below 0 ∧
    ∀ i, ∀ p, ∀ h : OnRow i p, Segment i p → Strip.MassOne h.2.2 i.succ :=
  ⟨Strip.mass_start,fun _ _ h s => Strip.mass_row h s⟩

def LaterPrices {p : unitInterval} (hp : p < pc nnSteps) (j : Fin 6) : Prop :=
  ∀ n, ∀ s : Finset Point,
    let cost := fun k => (Finite.atOrder (Finite.inputs j) n k : ℝ)
    (∑ x ∈ s, |(actual hp (n+2)).xi.fn x| * 1) ≤ cost 0 ∧
    (∑ x ∈ s, |((actual hp (n+2)).directed firstDir).fn x| * 1) ≤ cost 1 ∧
    (∑ x ∈ s, |(actual hp (n+2)).xi.fn x| * euclidean x^2) ≤ cost 2 ∧
    (∑ x ∈ s, |((actual hp (n+2)).directed firstDir).fn x| * displaced firstDir x) ≤ cost 3

def MomentPrices {p : unitInterval} (hp : p < pc nnSteps) (j : Fin 6) : Prop :=
  ∀ s : Finset Point,
    (∑ x ∈ s, |(actual hp 1).xi.fn x| * euclidean x^2) ≤ Finite.lowOne j 2 ∧
    (∑ x ∈ s, |((actual hp 1).directed firstDir).fn x| * displaced firstDir x) ≤ Finite.lowOne j 3

theorem event_estimates_iff_moments_and_later :
    let goals := fun {p : unitInterval} (h : p < pc nnSteps) (j : Fin 6) =>
      MomentPrices h j ∧ LaterPrices h j
    EventEstimates ↔ goals NoSquare.start_below 0 ∧
      ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → goals h.2.2 i.succ := by
  have he {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6} (hm : Strip.MassOne hp j) :
      (PositiveOrders j 0 (fun n => (actual hp n).xi) (fun _ => 1) ∧
       PositiveOrders j 1 (fun n => (actual hp n).directed firstDir) (fun _ => 1) ∧
       PositiveOrders j 2 (fun n => (actual hp n).xi) (fun x => euclidean x^2) ∧
       PositiveOrders j 3 (fun n => (actual hp n).directed firstDir) (displaced firstDir)) ↔
      MomentPrices hp j ∧ LaterPrices hp j := by
    constructor
    · rintro ⟨a,b,c,d⟩
      exact ⟨fun s => ⟨c.one s,d.one s⟩, fun n s =>
        ⟨a.later n s,b.later n s,c.later n s,d.later n s⟩⟩
    rintro ⟨w,v⟩
    exact ⟨⟨fun s => (hm s).1, fun n s => (v n s).1⟩,
      ⟨fun s => (hm s).2, fun n s => (v n s).2.1⟩,
      ⟨fun s => (w s).1, fun n s => (v n s).2.2.1⟩,
      ⟨fun s => (w s).2, fun n s => (v n s).2.2.2⟩⟩
  apply event_estimates_iff_positive_orders.trans
  exact and_congr (he Strip.mass_start) (forall_congr' fun i => forall_congr' fun _ =>
    forall_congr' fun p => forall_congr' fun h => forall_congr' fun s => he (Strip.mass_row h s))

theorem all_first_moments :
    MomentPrices NoSquare.start_below 0 ∧
    ∀ i, ∀ p, ∀ h : OnRow i p, Segment i p → MomentPrices h.2.2 i.succ :=
  ⟨Strip.trace_start,fun _ _ h s => Strip.trace_row h s⟩

/-- M17–M19, lines 1159–1533 and 1571–1575. Both earlier orders are closed. -/
theorem event_estimates_iff_later :
    EventEstimates ↔ LaterPrices NoSquare.start_below 0 ∧
      ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → LaterPrices h.2.2 i.succ := by
  apply event_estimates_iff_moments_and_later.trans
  constructor
  · exact fun h => ⟨h.1.2,fun i hi p h₀ s => (h.2 i hi p h₀ s).2⟩
  exact fun h => ⟨⟨all_first_moments.1,h.1⟩,
    fun i hi p h₀ s => ⟨all_first_moments.2 _ _ h₀ s,h.2 i hi p h₀ s⟩⟩

end C710.NoBLE.Directed.Spatial.Cut
