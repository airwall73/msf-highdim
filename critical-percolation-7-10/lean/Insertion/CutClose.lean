module

public import Insertion.CutTable
public import Insertion.CutHead
public import Insertion.CutExpansion
public import Insertion.SpatialTests

@[expose] public section


/-! INIT, N29, P04. Assemble the actual percolation kernels from five diagram columns and the leading conversion terms. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {d : Figures} {j : Fin 6}
    {h : Bounds p (actual hp) (3/500)} {a c M R e S : ℝ}

/-- Open low conversion orders, lines 749–755 and 1577–1592.
The radius and numerator tests concern Φ₀ alone. The signed and
absolute tests concern the denominator orders 0 and 1. -/
structure Leading (d : Figures) (h : Bounds p (actual hp) (3/500)) (a c M R e S : ℝ) : Prop where
  radius : Head (fun n x => |center (U h) c n x|) 1 (d.radius p) (d.q p) e
  numerator : Head (fun n x => |U h n x| * euclidean x^2) 1 (d.phi p) (d.q p) M
  absolute : Head (fun n x => |correction (V h) a n x| * euclidean x^2) 2
    (d.den p) (d.q p) R
  signed : Head (fun n x => correction (V h) a n x * euclidean x^2) 2
    (d.den p) (d.q p) S

theorem Leading.costs {l : Finite.Limits} (u : Leading d h a c M R e S)
    (hr : Range p) (t : Diagrams hp j d) (hm : M ≤ 1) (hb : R ≤ 1) (ha : |a| ≤ 2)
    (hl : Finite.val l.floor ≤ c ∧ c ≤ Finite.val l.cap ∧ e ≤ Finite.error l ∧
      Finite.val l.slope ≤ a ∧ S ≤ Finite.val l.trace) :
    Costs (U h) (V h) l 16 a S c e := by
  have hc := t.controls h hr
  obtain ⟨hu,hv⟩ := t.tests.masses h hr
  exact ⟨Motion.numerator_iso h,Motion.denominator_iso h,
    bracket_test hu (hc.numerator u.numerator) (by linarith),
    bracket_test hv (den_trace (hc.absolute u.absolute)) (by linarith),
    hc.radius u.radius,hc.signed u.signed,hl⟩

set_option maxHeartbeats 850000 in
theorem margins (i : Fin 5) :
    fine (budget i).B ≤ 1 ∧ fine (budget i).r ≤ 1 ∧ fine (budget i).a ≤ 2 ∧
    fine (budget i).e ≤ Finite.error (Finite.limits i) ∧
    Finite.val (Finite.limits i).slope ≤ fine (budget i).floor ∧
    fine (budget i).S ≤ Finite.val (Finite.limits i).trace := by
  fin_cases i <;> norm_num [fine,budget,Finite.error,Finite.limits,Finite.val]

theorem Leading.row {i : Fin 5}
    (u : Leading d h a c (fine (budget i).B) (fine (budget i).r)
      (fine (budget i).e) (fine (budget i).S))
    (hr : Range p) (t : Diagrams hp j d) (ha : |a| ≤ fine (budget i).a)
    (hf : fine (budget i).floor ≤ a)
    (hl : Finite.val (Finite.limits i).floor ≤ c ∧ c ≤ Finite.val (Finite.limits i).cap) :
    RowCosts (U h) (V h) i 16 a (fine (budget i).S) c (fine (budget i).e) := by
  obtain ⟨hm,hb,hu,he,hf',hs⟩ := margins i
  have hc := t.controls h hr
  exact ⟨u.costs hr t hm hb (ha.trans hu) ⟨hl.1,hl.2,he,hf'.trans hf,hs⟩,
    hc.numerator u.numerator,hc.absolute u.absolute,ha,le_rfl,hf,le_rfl⟩

open Continuation

theorem start_range : Range StartingPoint.start := by
  constructor <;> norm_num [StartingPoint.start,pTwo]

theorem row_range {i : Fin 5} (h : OnRow i p) : Range p := by
  constructor
  · apply lt_of_lt_of_le _ (show (left i : ℝ) ≤ (p:ℝ) from h.1)
    fin_cases i <;> norm_num [left,Numeric.endpoint,pTwo,width]
  apply h.2.1.trans
  fin_cases i <;> norm_num [right,Numeric.endpoint,pTwo,width]

/-- Remaining initial tests, lines 576, 749–755, 784 and 1558–1592. -/
def Initial : Prop :=
  ∃ (t : FiveTests NoSquare.start_below 0) (a c : ℝ),
    |a| ≤ 2 ∧ Finite.val Finite.startLimits.slope ≤ a ∧
    Finite.val Finite.startLimits.floor ≤ c ∧ c ≤ Finite.val Finite.startLimits.cap ∧
    Leading (figures 0) (t.axis.diagrams.tests.bounds start_range.lo start_range.hi) a c 1 1
      (Finite.error Finite.startLimits) (Finite.val Finite.startLimits.trace)

/-- Remaining row tests, lines 664–677, 749–755, 769–795 and 1558–1592. -/
def Rows : Prop :=
  ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p →
    ∃ (t : FiveTests h.2.2 i.succ) (a c : ℝ),
      |a| ≤ fine (budget i).a ∧ fine (budget i).floor ≤ a ∧
      (Finite.val (Finite.limits i).floor ≤ c ∧ c ≤ Finite.val (Finite.limits i).cap) ∧
      Leading (figures i.succ) (t.axis.diagrams.tests.bounds (row_range h).lo (row_range h).hi) a c
        (fine (budget i).B) (fine (budget i).r) (fine (budget i).e) (fine (budget i).S)

theorem Initial.spatial (h : Initial) : StartInput := by
  obtain ⟨t,a,c,ha,hf,hl,hu,hc⟩ := h
  exact ⟨_,_,t.axis.diagrams.tests.bounds start_range.lo start_range.hi,finite _ start_range.lo,
    _,_,_,_,_,hc.costs start_range t.axis.diagrams le_rfl le_rfl ha ⟨hl,hu,le_rfl,hf,le_rfl⟩⟩

theorem Rows.spatial (h : Rows) : RowInput := by
  refine ⟨16,by norm_num,fun i hi p hp hs => ?_⟩
  obtain ⟨t,a,c,ha,hf,hl,hc⟩ := h i hi p hp hs
  exact ⟨_,_,t.axis.diagrams.tests.bounds (row_range hp).lo (row_range hp).hi,finite _ (row_range hp).lo,
    _,_,_,_,hc.row (row_range hp) t.axis.diagrams ha hf hl⟩

end Cut

end C710.NoBLE.Directed.Spatial
