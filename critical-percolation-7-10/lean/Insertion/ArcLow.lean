module

public import Insertion.ArcInitial
public import Insertion.ArcNumeric
public import Insertion.ArcVisit
public import Insertion.ArcSecond

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Both moment comparisons at orders two and three, before the affine induction begins. -/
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

theorem bottom (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j)
    (A S : Finset Point) {n : ℕ} (hn : n < 2) :
    Travel p A S (n+1) (nearS j n) (nearD j n) (nearC j n) ∧
      atPivot p A S (n+1) (nearS j n) := by
  have hi := visits h hr ha (fun D E => spread_mass h hw hr D E 0) le_rfl le_rfl A S
  obtain ⟨a,b,c⟩ := entry_table j
  have ht := (terminal_visit h hw ha hr A S).1.fine_push h hw hr hi a b c
  interval_cases n
  · exact ht
  obtain ⟨x,y,z⟩ := second_prices j
  have hh := by_mass h hw hr ha A S 0
  simp only [rhythm,pow_zero,one_mul] at hh
  exact ht.1.fine_push h hw hr hh x y z

theorem first_two (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j)
    {n : ℕ} (hn : n < 2) : TraceAt h.sub j n := by
  apply trace_from_finite h hw hr n
  intro A S _
  obtain ⟨hu,hv⟩ := bottom h hw hr ha A S hn
  obtain ⟨hq⟩ := fine_spread h hw hr A S n
  obtain ⟨hk,hl⟩ := Local.by_order j n
  obtain ⟨hx,hy⟩ := small_rows j hn
  refine ⟨_,_,_,_,_,hu,hv,hq.surface,?_,?_⟩
  · apply le_trans _ hx
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold rootEstimate rootBill
    linarith only [hk,hl]
  apply le_trans _ hy
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold directedEstimate deletedBill insideBill bondBill
  linarith only [hk,hl]

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
