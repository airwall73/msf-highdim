module

public import Insertion.ArcInitial
public import Insertion.ArcDrive
public import Insertion.ArcVisit

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Bound the three physical moment prices by the smaller affine functions at all depths. -/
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
open Factors

theorem inductive_bound (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (A S : Finset Point) (n : ℕ) :
    Travel p A S (n+1) (rateS j n) (rateD j n) (rateC j n) ∧
    atPivot p A S (n+1) (rateS j n) := by
  induction n with
  | zero =>
    have hi := Arc.visits h hr ha (fun D E => spread_mass h hw hr D E 0) le_rfl le_rfl A S
    obtain ⟨a,b,c⟩ := Arc.entry_table j
    obtain ⟨hd,hc⟩ := starts_fit j
    simp only [rateS,rateD,rateC,price,rhythm,pow_zero,incrementAt,Nat.cast_zero,
      zero_mul,add_zero,one_mul]
    exact (Arc.terminal_visit h hw ha hr A S).1.fine_push h hw hr hi a (b.trans hd) (c.trans hc)
  | succ n ih =>
    obtain ⟨a,b,c⟩ := next_table j
    obtain ⟨x,y,z⟩ := fine_contract j
    have ht := affine j n
    dsimp only at ht
    apply ih.1.fine_push h hw hr (by_mass h hw hr ha A S n)
    · rw [ht.1]
      exact propagate a x n
    · rw [ht.2.1]
      exact propagate b y n
    rw [ht.2.2]
    exact propagate c z n

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
