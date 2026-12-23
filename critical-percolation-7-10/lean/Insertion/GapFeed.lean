module

public import Insertion.GapStep
public import Insertion.GapSurface

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Bound the unweighted charge at every shifted gap after one step. -/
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

open Filter Topology
variable {A S : Finset Point} {n : ℕ} {s d c : ℝ}
variable {H F : Feed} {k l t : ℝ}

theorem visit_dom (p : unitInterval) (A : Finset Point) (B : Config) (u z : Point)
    (hf : F ≤ H) : visit p A F B u z ≤ visit p A H B u z := by
  simp only [visit,leg_unfold]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hf i u b) (res_nn _ _ _ _)) p.property.1

theorem previous_dom (p : unitInterval) (A : Finset Point) (u z : Point)
    (hf : F ≤ H) : previous p A F u z ≤ previous p A H u z := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun b _ => ?_) p.property.1
  split
  · exact hf i u b
  exact le_rfl

def SpreadCost.lower (hf : SpreadCost p A H k l) (hh : F ≤ H) : SpreadCost p A F k l :=
  ⟨hf.slope,hf.pos,hf.ceiling,hf.along,fun B u z => (visit_dom _ _ _ _ _ hh).trans (hf.any B u z)⟩

def SpreadCost.scale (hf : SpreadCost p A H k l) (ht : 0 ≤ t) :
    SpreadCost p A (scaled t H) (t*k) (t*l) := by
  refine ⟨fun x => t*hf.slope x,fun _ => mul_nonneg ht (hf.pos _),
    fun _ => mul_le_mul_of_nonneg_left (hf.ceiling _) ht,?_,?_⟩
  · intro D x
    simp only [mul_left_comm (puncture p _) t,← mul_sum]
    exact mul_le_mul_of_nonneg_left (hf.along D x) ht
  intro B u z
  unfold scaled
  simp only [visit,arrive_scale,← mul_sum,mul_left_comm (p:ℝ) t]
  exact mul_le_mul_of_nonneg_left (hf.any B u z) ht

open Factors

def visitRate (j : Fin 6) (v : Factors) := max (v.meet j) (v.apart j)

theorem Response.both (hr : Response p A H s d c) (B : Config) (u z : Point) :
    Strip.visit p A H B u z ≤ max s d := by
  by_cases he : z = u
  · subst z
    exact (hr.same _ _).trans (le_max_left _ _)
  exact (hr.other _ _ _ he).trans (le_max_right _ _)

def feeAfter (j : Fin 6) (v : Factors) :=
  zMax*stepBand j (v.meet j) (v.apart j) (v.pastPrice j)

theorem spread_step (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point)
    {v : Factors} (hv : v.Good) :
    Nonempty (SpreadCost p A (nextFeed p A (v.value p)) (visitRate j (v.advance j)) (feeAfter j v)) := by
  have hh := visit_costs h hw hr A hv
  have ht := visit_costs h hw hr A (advance_good h hw hr hv)
  apply (hh.cover h).spread h (fun D => step_layers h hh.sp hh.dp hh.cp _)
    (step_mono h hh.dp _ _ _) (fun D => step_band h hr hh.sp hh.dp hh.cp _)
    (ht.sp.trans (le_max_left _ _))
  intro B u z
  exact (visit_dom _ _ _ _ _ (feed_le h hw hr A hv)).trans (ht.both _ _ _)

end C710.NoBLE.Directed.Spatial.Cut.Strip
