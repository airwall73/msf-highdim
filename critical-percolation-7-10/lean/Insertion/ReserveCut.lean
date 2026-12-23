module

public import Insertion.ReserveEdge

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Apply the stronger matrix inequality to both moment columns, at the start and on the segments. -/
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

namespace Budget
open Local

theorem limitBill_eq (j : Fin 6) (n : ℕ) :
    limitBill j n = rhythm j n*(levelA j+(n:ℝ)*levelB j) + decay j n/500 := by
  unfold limitBill credit Finite.Floor.Reserve.curve rhythm tempo decay
  rw [mul_pow]
  ring

theorem covers_table (j : Fin 6) :
    covers (originS j) (originD j) (kTop j) (lTop j) (levelA j) ∧
    covers (adder j/105*ss j) (adder j/105*dd j) 0 0 (levelB j) := by
  fin_cases j <;> norm_num [covers,originS,originD,adder,levelA,levelB,kTop,lTop,ss,dd,
    rootBill,deletedBill,insideBill,bondBill]

theorem front_output (j : Fin 6) (n : ℕ) :
    rootEstimate (rateS j n) (rateD j n) (nearRate j n) (farRate j n) ≤ limitBill j n ∧
    directedEstimate (rateS j n) (rateD j n) (nearRate j n) (farRate j n) (massFloor j n) ≤
      37/500*limitBill j n := by
  obtain ⟨⟨ha,hb,hc⟩,⟨hx,hy,hz⟩⟩ := covers_table j
  have hu := rhythm_nn j n
  have hv := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hu
  have ht : rateS j n ≤ rateD j n := by
    unfold rateS rateD Local.price incrementAt
    linarith only [mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hx hv]
  obtain ⟨hk,hl⟩ := by_order j n
  have hm := mul_le_mul_of_nonneg_right (show (Finite.Floor.base j:ℝ) ≤ 2/1000 by fin_cases j <;> norm_num [Finite.Floor.base]) (decay_nn j n)
  simp only [rootEstimate,directedEstimate,max_eq_right ht]
  unfold rootBill at hb hy
  unfold deletedBill insideBill bondBill at hc hz
  rw [limitBill_eq]
  unfold rateS rateD Local.price incrementAt rootBill deletedBill insideBill bondBill massFloor
  constructor
  · linarith only [hk,hl,decay_nn j n,mul_le_mul_of_nonneg_left hb hu,mul_le_mul_of_nonneg_left hy hv]
  linarith only [hk,hl,hm,decay_nn j n,mul_le_mul_of_nonneg_left hc hu,mul_le_mul_of_nonneg_left hz hv]

theorem order (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j)
    {n : ℕ} (hn : limit j ≤ n) : TraceAt h.sub j n := by
  apply trace_from_finite h hw hr n
  intro A S _
  obtain ⟨hu,hv⟩ := inductive_bound h hw hr ha A S n
  obtain ⟨hq⟩ := fine_spread h hw hr A S n
  obtain ⟨hc,hd⟩ := bound j hn
  obtain ⟨hx,hy⟩ := front_output j n
  exact ⟨_,_,_,_,_,hu,hv,hq.surface,(mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (n:ℝ)+3)).trans hc,
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (n:ℝ)+3)).trans hd⟩

end Budget

end C710.NoBLE.Directed.Spatial.Cut.Strip

namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Continuation Lace Percolation Continuation.Derivative Strip

theorem budget_tails :
    (∀ n, Budget.limit 0 ≤ n → TraceAt NoSquare.start_below 0 n) ∧
    ∀ i, ∀ p, ∀ h : OnRow i p, Segment i p → ∀ n, Budget.limit i.succ ≤ n → TraceAt h.2.2 i.succ n :=
  ⟨fun _ => Budget.order Zone.start pin_start strong_start avg_start,
    fun _ _ h s _ => Budget.order (Zone.row h s) (pin_row h s) (strong_row h s) (avg_row h s)⟩

theorem traces_iff_budget {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
    (ht : ∀ n, Budget.limit j ≤ n → TraceAt hp j n) :
    (∀ n, TraceAt hp j n) ↔ ∀ n : Fin (Budget.limit j), TraceAt hp j n := by
  refine ⟨fun h n => h n,fun h n => ?_⟩
  rcases lt_or_ge n (Budget.limit j) with hn|hn
  · exact h ⟨n,hn⟩
  exact ht n hn

theorem event_estimates_iff_budget :
    EventEstimates ↔ (∀ n : Fin (Budget.limit 0), TraceAt NoSquare.start_below 0 n) ∧
      ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → ∀ n : Fin (Budget.limit i.succ), TraceAt h.2.2 i.succ n := by
  apply event_estimates_iff_traces.trans
  exact and_congr (traces_iff_budget budget_tails.1)
    (forall_congr' fun i => forall_congr' fun _ => forall_congr' fun p =>
      forall_congr' fun h => forall_congr' fun s => traces_iff_budget (budget_tails.2 i p h s))

end C710.NoBLE.Directed.Spatial.Cut
