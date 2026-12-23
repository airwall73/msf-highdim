module

public import Insertion.BoundDelete
public import Insertion.BoundBudget

@[expose] public section


/-! M14–M16 (1558–1569). Charge the two vertex-deleted legs
to the existing bridge estimate, excluding the two endpoints. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal

def pinned (p : unitInterval) (j : Fin 6) :=
  weights p 0 ≤ ENNReal.ofReal (weightCap j)

theorem pin_start : pinned StartingPoint.start 0 :=
  Continuation.checked_shells.columns.weights_le 0

theorem pin_row {i : Fin 5} (h : Continuation.OnRow i p) (s : Continuation.Segment i p) :
    pinned p i.succ := by
  have hc : weightCap i.succ = Continuation.limits i 0 := by fin_cases i <;> rfl
  rw [pinned,hc]
  exact ((s p ⟨h.1,le_rfl⟩).2 0).2

theorem bridge_pair (h : Zone p j) (hw : pinned p j) (s : Finset Point) :
    ∑ z ∈ s, right p firstDir z * left p firstDir z ≤ 121/10000 := by
  have hr (i : Dir) (x : Point) : bridge p i ((align i).a x) = bridge p firstDir x := by
    simpa only [maps_first] using rotate p (align i) firstDir x
  obtain ⟨t,ht⟩ := averaged s (bridge p) (bridge_nn p) hr
  have hu := ht.trans ((bridge_bound h.sub h.lo h.hi h.ir h.win h.detour hw t).1.trans
    ((fit_mass j).trans (global_prices j).2.2))
  simp only [bridge,mul_assoc,← mul_sum] at hu
  have hl : pTwo ≤ (p:ℝ) := h.lo
  have hc := mul_le_mul_of_nonneg_right hl (sum_nonneg (s:=s) fun z _ =>
    mul_nonneg (show 0 ≤ right p firstDir z from measureReal_nonneg)
      (show 0 ≤ left p firstDir z from measureReal_nonneg))
  unfold pTwo at hc
  linarith only [hu,hc]

theorem bond_total (h : Zone p j) (hw : pinned p j) (s : Finset Point) :
    ∑ z ∈ s, bondPair p z ≤ 13/1000 := by
  apply (sum_le_sum fun z _ => bond_cost h z).trans
  rw [sum_add_distrib,← mul_sum,sum_add_distrib]
  have ht := mul_le_mul_of_nonneg_left (add_le_add (open_square h s east) (open_square h s 0))
    (show 0 ≤ u0 p from measureReal_nonneg)
  linarith only [ht,bridge_pair h hw s,h.detour.trans (global_prices j).2.1]

end C710.NoBLE.Directed.Spatial.Cut.Strip
