module

public import Insertion.FourthCheck
public import Insertion.ChainPhysical

@[expose] public section


/-! M17–M19 (1159–1533 and 1571–1575). Exact remaining
physical cut after both masses at N = 2, 3 and directed mass at N = 4. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Continuation Lace Percolation Continuation.Derivative Strip

def MassAt {p : unitInterval} (hp : p < pc nnSteps) (j : Fin 6) (n : ℕ) :=
  ∀ s : Finset Point,
    (∑ x ∈ s, |(actual hp (n+2)).xi.fn x| * 1) ≤ rate j n 0 ∧
    (∑ x ∈ s, |((actual hp (n+2)).directed firstDir).fn x| * 1) ≤ rate j n 1

def TraceAt {p : unitInterval} (hp : p < pc nnSteps) (j : Fin 6) (n : ℕ) :=
  ∀ s : Finset Point,
    (∑ x ∈ s, |(actual hp (n+2)).xi.fn x| * euclidean x^2) ≤ rate j n 2 ∧
    (∑ x ∈ s, |((actual hp (n+2)).directed firstDir).fn x| * displaced firstDir x) ≤ rate j n 3

def RootAt {p : unitInterval} (hp : p < pc nnSteps) (j : Fin 6) (n : ℕ) :=
  ∀ s : Finset Point, (∑ x ∈ s, |(actual hp (n+2)).xi.fn x| * 1) ≤ rate j n 0

def DirectedAt {p : unitInterval} (hp : p < pc nnSteps) (j : Fin 6) (n : ℕ) :=
  ∀ s : Finset Point, (∑ x ∈ s, |((actual hp (n+2)).directed firstDir).fn x| * 1) ≤ rate j n 1

def NextPrices {p : unitInterval} (hp : p < pc nnSteps) (j : Fin 6) :=
  (∀ n, RootAt hp j (n+2)) ∧ (∀ n, DirectedAt hp j (n+3)) ∧ (∀ n, TraceAt hp j n)

theorem first_matrix_masses :
    (MassAt NoSquare.start_below 0 0 ∧ MassAt NoSquare.start_below 0 1) ∧
    ∀ i, ∀ p, ∀ h : OnRow i p, Segment i p → MassAt h.2.2 i.succ 0 ∧ MassAt h.2.2 i.succ 1 :=
  ⟨⟨Factors.order_two Zone.start pin_start strong_start,
    Factors.order_three Zone.start pin_start strong_start⟩,
    fun _ _ h s => ⟨Factors.order_two (Zone.row h s) (pin_row h s) (strong_row h s),
      Factors.order_three (Zone.row h s) (pin_row h s) (strong_row h s)⟩⟩

theorem fourth_directed_mass :
    DirectedAt NoSquare.start_below 0 2 ∧
    ∀ i, ∀ p, ∀ h : OnRow i p, Segment i p → DirectedAt h.2.2 i.succ 2 :=
  ⟨Factors.order_four_directed Zone.start pin_start strong_start,
    fun _ _ h s => Factors.order_four_directed (Zone.row h s) (pin_row h s) (strong_row h s)⟩

theorem later_iff_next {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
    (hm : MassAt hp j 0 ∧ MassAt hp j 1) (hd : DirectedAt hp j 2) :
    LaterPrices hp j ↔ NextPrices hp j := by
  constructor
  · intro h
    exact ⟨fun n s => (h (n+2) s).1,fun n s => (h (n+3) s).2.1,fun n s => (h n s).2.2⟩
  rintro ⟨ra,ma,tr⟩ n s
  have h (k : ℕ) : MassAt hp j k := by
    match k with
    | 0 => exact hm.1
    | 1 => exact hm.2
    | 2 => exact fun s => ⟨ra 0 s,hd s⟩
    | k+3 => exact fun s => ⟨ra (k+1) s,ma k s⟩
  exact ⟨(h n s).1,(h n s).2,tr n s⟩

theorem event_estimates_iff_next :
    EventEstimates ↔ NextPrices NoSquare.start_below 0 ∧
      ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → NextPrices h.2.2 i.succ := by
  apply event_estimates_iff_later.trans
  exact and_congr (later_iff_next first_matrix_masses.1 fourth_directed_mass.1)
    (forall_congr' fun i => forall_congr' fun _ =>
    forall_congr' fun p => forall_congr' fun h => forall_congr' fun s =>
      later_iff_next (first_matrix_masses.2 i p h s) (fourth_directed_mass.2 i p h s))

end C710.NoBLE.Directed.Spatial.Cut
