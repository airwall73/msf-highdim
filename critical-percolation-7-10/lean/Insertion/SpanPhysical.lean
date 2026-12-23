module

public import Insertion.SpanBranch

@[expose] public section


/-! M15–M16, line 1569. Pass to the physical moment sums.
These estimates use the original finite-test quantifiers. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Filter

theorem branch_product_trace (h : Zone p j) (hw : pinned p j) (ha : avgBound p j)
    (A s : Finset Point) :
    ∑ y ∈ s, products p A 1 (start firstDir) east y * displaced firstDir y ≤ freeDir j := by
  apply le_trans _ (batch_transition h (q:=start firstDir) rfl east A A (weightedEnds p s east)
    (weighted_nn p s east) (quoteAt p j east) (quote_nn h east)
    (service_price h A s bondBlock east) (branch_service h hw ha A))
  simp only [products,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun b _ => by simp only [weightedEnds,mul_assoc,← mul_sum]; exact le_rfl

def TraceOne (hp : p < pc nnSteps) (j : Fin 6) : Prop := ∀ s : Finset Point,
    (∑ x ∈ s, |(actual hp 1).xi.fn x| * R x) ≤ Finite.lowOne j 2 ∧
    (∑ x ∈ s, |((actual hp 1).directed firstDir).fn x| * displaced firstDir x) ≤ Finite.lowOne j 3

theorem residual_trace (h : Zone p j) (hw : pinned p j) (ha : avgBound p j) (s : Finset Point) :
    (∑ y ∈ s, away p y * R y) ≤ freeRoot j ∧
    (∑ y ∈ s, future p 1 (start firstDir) y * displaced firstDir y) ≤ freeDir j := by
  constructor
  · by_contra! hh
    obtain ⟨A,hA,_⟩ := (residual_products h.sub h.half s R R_nn (sub_pos.mpr hh)).exists
    linarith only [hA,root_product_trace h ha A s]
  by_contra! hh
  obtain ⟨A,_,hB⟩ := (residual_products h.sub h.half s (displaced firstDir)
    (fun _ => sq_nonneg _) (sub_pos.mpr hh)).exists
  have ht := branch_product_trace h hw ha A s
  unfold east at ht
  linarith only [hB,ht]

theorem trace_one (h : Zone p j) (hw : pinned p j) (ha : avgBound p j) (hc : priced p j) :
    TraceOne h.sub j := by
  intro s
  obtain ⟨a,b⟩ := moment_allowance h hc s
  obtain ⟨hu,hv⟩ := residual_trace h hw ha s
  exact ⟨by linarith only [a,hu],by linarith only [b,hv]⟩

theorem trace_start : TraceOne NoSquare.start_below 0 :=
  trace_one Zone.start pin_start avg_start priced_start

theorem trace_row {i : Fin 5} (h : Continuation.OnRow i p) (s : Continuation.Segment i p) :
    TraceOne h.2.2 i.succ := trace_one (Zone.row h s) (pin_row h s) (avg_row h s) (priced_row h s)

end C710.NoBLE.Directed.Spatial.Cut.Strip
