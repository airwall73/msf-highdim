module

public import Insertion.SpatialExpansion
public import Insertion.DirectedRows
public import Insertion.OrbitProof

@[expose] public section


/-! INIT and P04, lines 576, 664–677, 749–755, 769–795 and 1571–1592. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

open Continuation Continuation.Derivative

variable {p : unitInterval} {b : OrdersAt} {B I a S c e : ℝ} {j : Fin 5}
  {l : Finite.Limits}

/-- Open coefficient comparisons at 576, 749–755, 1571–1592.
The two arrays supplied below are fixed spatial convolutions of b. -/
structure Costs (u v : Orders) (l : Finite.Limits) (B a S c e : ℝ) : Prop where
  iso : ∀ n, Criterion.Isotropic (u n)
  symm : ∀ n, Criterion.Isotropic (v n)
  phiCost : OrderBound (fun n x => bracket x^2 * |u n x|) B
  denCost : OrderBound (fun n x => bracket x^2 * |v n x|) B
  radius : OrderBound (fun n x => |center u c n x|) e
  signed : OrderBound (fun n x => correction v a n x * euclidean x^2) S
  limits : Finite.val l.floor ≤ c ∧ c ≤ Finite.val l.cap ∧ e ≤ Finite.error l ∧
    Finite.val l.slope ≤ a ∧ S ≤ Finite.val l.trace

theorem Costs.tests {hp : p < pc nnSteps} (he : FiniteExpansion hp b)
    {h : Bounds p b I} (hc : Costs (U h) (V h) l B a S c e) :
    Tests p B l (modes b) (U h) (V h) a S c e :=
  ⟨he.transform_bound,⟨I,h.diagrams⟩,U_hat h,V_hat h,hc.iso,hc.symm,hc.phiCost,
    hc.denCost,hc.radius,hc.signed,hc.limits⟩

/-- Open absolute and signed comparisons on the outer rows at lines
664–677, 749–755, 769–795 and 1571–1592. -/
structure RowCosts (u v : Orders) (j : Fin 5) (B a S c e : ℝ) : Prop
    extends Costs u v (Finite.limits j) B a S c e where
  numeratorTrace : OrderBound (fun n x => |u n x| * euclidean x^2) (fine (budget j).B)
  absoluteTrace : OrderBound (fun n x => |correction v a n x| * euclidean x^2) (fine (budget j).r)
  linear : |a| ≤ fine (budget j).a
  radiusPrice : e ≤ fine (budget j).e
  slopePrice : fine (budget j).floor ≤ a
  tracePrice : S ≤ fine (budget j).S

theorem RowCosts.tests {hp : p < pc nnSteps} (he : FiniteExpansion hp b)
    {h : Bounds p b I} (hc : RowCosts (U h) (V h) j B a S c e) :
    Row p j B (modes b) (U h) (V h) a S c e :=
  ⟨hc.toCosts.tests he,hc.numeratorTrace,hc.absoluteTrace,hc.linear,hc.radiusPrice,
    hc.slopePrice,hc.tracePrice⟩

/-- Open initial spatial input, 576, 749–750, 784 and 1571–1592. -/
def StartInput : Prop :=
  ∃ (b : OrdersAt) (I : ℝ) (h : Bounds StartingPoint.start b I),
    FiniteExpansion NoSquare.start_below b ∧
      ∃ B a S c e, Costs (U h) (V h) Finite.startLimits B a S c e

/-- Open uniform spatial input, 664–677, 749–755, 769–795, 1571–1592. -/
def RowInput : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ j, Earlier j → ∀ p, ∀ hp : OnRow j p, Segment j p →
    ∃ (b : OrdersAt) (I : ℝ) (h : Bounds p b I), FiniteExpansion hp.2.2 b ∧
      ∃ a S c e, RowCosts (U h) (V h) j B a S c e

theorem StartInput.tests (h : StartInput) : InitialTests := by
  obtain ⟨b,I,hd,he,B,a,S,c,e,hc⟩ := h
  exact ⟨B,modes b,U hd,V hd,a,S,c,e,hc.tests he⟩

theorem RowInput.tests (h : RowInput) : RowTests := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,fun j hj p hp hs => ?_⟩
  obtain ⟨b,I,hd,he,a,S,c,e,hc⟩ := h j hj p hp hs
  exact ⟨modes b,U hd,V hd,a,S,c,e,hc.tests he⟩

theorem StartInput.expansion (h : StartInput) : Finite.StartExpansion :=
  Directed.start h.tests

theorem RowInput.expansion (h : RowInput) : Finite.RowExpansion :=
  Directed.rows h.tests

theorem RowInput.differentiated (h : RowInput) : SegmentBounds := Directed.segments h.tests

theorem RowInput.pivot (h : RowInput) : PivotPrices :=
  Derivative.prices orbit_inputs h.differentiated

end C710.NoBLE.Directed.Spatial
