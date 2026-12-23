module

public import Insertion.MeanDiagonal

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The improved visit prices give a positive
linear upper bound for a transition on any finite box. -/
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

namespace Factors

def meet (v : Factors) (j : Fin 6) :=
  v.deleted * coreMass j + v.openOne * (zMax*costPair j) +
    (v.openTwo * (zMax*costCube j) + v.openThree * (zMax*shortFour j))

def apart (v : Factors) (j : Fin 6) :=
  v.deleted * (zMax*costP j) + v.openOne * (zMax*(costU j+costQ j)) +
    (v.openTwo * (zMax*(costQ j+costC j)) + v.openThree * (zMax*(costC j+meanFour j)))

def pastPrice (v : Factors) (j : Fin 6) :=
  v.deleted * (zMax*costU j) + v.openOne * (zMax*costU j) +
    (v.openTwo * (zMax*costQ j) + v.openThree * (zMax*costC j))

def advance (v : Factors) (j : Fin 6) := fromPrices j (v.meet j) (v.apart j) (v.pastPrice j)

theorem pair_costs (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point) {v : Factors} (hv : v.Good) :
    TwoPrices p A (v.value p) (v.meet j) (v.apart j) := by
  have ht := ((mean_zero h hr hw A).combine (mean_one h hr A) hv.1 hv.2.1).combine
    ((mean_two h hr A).combine (mean_three h hr A) hv.2.2.1 hv.2.2.2) zero_le_one zero_le_one
  simp only [one_mul] at ht
  exact ht

theorem visit_costs (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point) {v : Factors}
    (hv : v.Good) : Response p A (v.value p) (v.meet j) (v.apart j) (v.pastPrice j) := by
  have h₁ := mean_past_zero h hr A
  have h₂ := past_leg h A (n:=1) (by decide) (fun hx => (adj_cost h hr hx).1)
  have h₃ := past_leg h A (n:=2) (by decide) (fun hx => (adj_cost h hr hx).2.1)
  have h₄ := past_leg h A (n:=3) (by decide) (fun hx => (adj_cost h hr hx).2.2.1)
  have ht := past_add (past_add h₁ h₂ hv.1 hv.2.1) (past_add h₃ h₄ hv.2.2.1 hv.2.2.2)
    zero_le_one zero_le_one
  simp only [one_mul] at ht
  have ho : past p A (v.value p) (v.pastPrice j) := ht
  have hh := pair_costs h hw hr A hv
  refine hh.previous ?_ ho
  apply le_trans _ (ho 0 0)
  exact mul_nonneg p.property.1 (sum_nonneg fun i _ => sum_nonneg fun b _ =>
    ite_nonneg (hh.nn _ _ _) le_rfl)

theorem advance_good (h : Zone p j) (hw : pinned p j) (hr : Strong p j) {v : Factors} (hv : v.Good) :
    (v.advance j).Good := by
  have he := visit_costs h hw hr ∅ hv
  have hs := he.sp
  have hd := he.dp
  have hc := he.cp
  have ha := mD_nn j
  have hb := mass_nn j
  have ht := (reduced_nn _ _ _).trans (cube_tight h (Plaquette.ne_zero firstDir))
  have hl := (reduced_nn _ _ _).trans (cube_origin h)
  unfold advance Good
  simp only [fromPrices,commonBase,splitBase]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

def initial (j : Fin 6) : Factors := (last j).advance j

def within (v w : Factors) (k : ℝ) :=
  v.deleted ≤ k * w.deleted ∧ v.openOne ≤ k * w.openOne ∧
    v.openTwo ≤ k * w.openTwo ∧ v.openThree ≤ k * w.openThree

theorem within_value {v w : Factors} {k : ℝ} (hv : v.within w k) (p : unitInterval) :
    v.value p ≤ scaled k (w.value p) := by
  intro i u b
  obtain ⟨hd,h₁,h₂,h₃⟩ := hv
  simp only [scaled,value,combineRows,one_mul,mul_add,← mul_assoc]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hd (limb_nn _ _ i u b))
    (mul_le_mul_of_nonneg_right h₁ (limb_nn _ _ i u b)))
    (add_le_add (mul_le_mul_of_nonneg_right h₂ (limb_nn _ _ i u b))
      (mul_le_mul_of_nonneg_right h₃ (limb_nn _ _ i u b)))

theorem feed_le (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point)
    {v : Factors} (hv : v.Good) : nextFeed p A (v.value p) ≤ (v.advance j).value p := by
  rw [advance,prices_value]
  exact (visit_costs h hw hr A hv).step h

end Factors

end C710.NoBLE.Directed.Spatial.Cut.Strip
