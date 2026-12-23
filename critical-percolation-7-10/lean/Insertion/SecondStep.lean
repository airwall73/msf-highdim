module

public import Insertion.SecondData
public import Insertion.SecondPast

@[expose] public section


/-! M17–M19, 1571–1575. All three response bounds and the
four-row recurrence on elementary factors. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor

namespace Factors

theorem response (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point) {v : Factors}
    (hv : v.Good) : Response p A (v.value p) (v.same j) (v.other j) (v.old j) := by
  have h₁ := past_zero h A
  have h₂ := past_leg h A (n:=1) (by decide) (fun hx => (adj_open h hx).1)
  have h₃ := past_leg h A (n:=2) (by decide) (fun hx => (adj_open h hx).2.1)
  have h₄ := past_leg h A (n:=3) (by decide) (fun hx => (adj_open h hx).2.2.1)
  have ht := past_add (past_add h₁ h₂ hv.1 hv.2.1) (past_add h₃ h₄ hv.2.2.1 hv.2.2.2)
    zero_le_one zero_le_one
  simp only [one_mul] at ht
  have ho : past p A (v.value p) (v.old j) := ht
  have hh := two h hw hr A hv
  refine hh.previous ?_ ho
  apply le_trans _ (ho 0 0)
  exact mul_nonneg p.property.1 (sum_nonneg fun i _ => sum_nonneg fun b _ =>
    ite_nonneg (hh.nn _ _ _) le_rfl)

theorem good_step (h : Zone p j) (hw : pinned p j) (hr : Strong p j) {v : Factors} (hv : v.Good) :
    (v.step j).Good := by
  have he := response h hw hr ∅ hv
  have hs := he.sp
  have hd := he.dp
  have hc := he.cp
  have ha := mD_nn j
  have hb := mass_nn j
  have ht := (reduced_nn _ _ _).trans (cube_tight h (Plaquette.ne_zero firstDir))
  have hl := (reduced_nn _ _ _).trans (cube_origin h)
  unfold step Good
  simp only [fromPrices,commonBase,splitBase]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

def sequence (j : Fin 6) : ℕ → Factors
  | 0 => last j
  | n+1 => (sequence j n).step j

theorem sequence_good (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (n : ℕ) : (sequence j n).Good := by
  induction n with
  | zero => exact last_good j
  | succ n ih => exact good_step h hw hr ih

theorem step_bound (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point) (n : ℕ) :
    nextFeed p A ((sequence j n).value p) ≤ (sequence j (n+1)).value p := by
  rw [sequence,step,prices_value]
  exact (response h hw hr A (sequence_good h hw hr n)).step h

theorem output_bound (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point) (n : ℕ)
    (S : Finset Point) :
    (fun i u b => ∑ y ∈ S, output p A n y i u b * 1) ≤ (sequence j n).value p := by
  induction n with
  | zero =>
    rw [sequence,last_value]
    intro i u b
    simp only [mul_one]
    exact (chain_end h S i u b).1
  | succ n ih =>
    apply le_trans _ (step_bound h hw hr A n)
    intro i u b
    change ∑ y ∈ S, transfer A (body p i u b) (output p A n y) * 1 ≤ _
    rw [transfer_sum]
    exact transfer_mono (w:=body p i u b) (weights_nn h _ _) (fun k x _ z _ => ih k x z)

end Factors
end C710.NoBLE.Directed.Spatial.Cut.Strip
