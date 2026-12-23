module

public import Insertion.StripRotate
public import Insertion.StripFit

@[expose] public section


/-! M14–M16 (1558–1569). Direct prices for the specified part of
both order-one coefficients, including the shifted second moment. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

def core (p : unitInterval) (j : Fin 6) := ∀ s : Finset Point,
  (∑ x ∈ s, ∑ i, inside p i x) ≤ coreMass j ∧
  (∑ x ∈ s, inside p firstDir x) ≤ coreMass j /20 ∧
  (∑ x ∈ s, (∑ i, inside p i x) * R x) ≤ coreSquare j ∧
  (∑ x ∈ s, inside p firstDir x * displaced firstDir x) ≤ coreSquare j /20

theorem core_le (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hw : Window p) (hd : u0 p ≤ Gate.detourPrice j)
    (hc : weights p 0 ≤ ENNReal.ofReal (weightCap j)) : core p j := by
  intro s
  have hh := bridge_bound hp h hu hf hw hd hc
  have he (x : Point) : ∑ i, inside p i x ≤ ∑ i, bridge p i x :=
    sum_le_sum fun _ _ => inside_le p _ x
  refine ⟨(sum_le_sum fun x _ => he x).trans ((hh s).1.trans (fit_mass j)),?_,
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (he x) (R_nn x)).trans
      ((hh s).2.trans (fit_square j)),?_⟩
  · have hr (i : Dir) (x : Point) : bridge p i ((align i).a x) = bridge p firstDir x := by
      simpa only [maps_first] using rotate p (align i) firstDir x
    obtain ⟨t,ht⟩ := averaged s (bridge p) (bridge_nn p) hr
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<20),mul_comm]
    exact (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => inside_le p firstDir x)
      (by norm_num)).trans (ht.trans ((hh t).1.trans (fit_mass j)))
  obtain ⟨t,ht⟩ := turn p s
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<20),mul_comm]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (inside_le p firstDir x) (show 0 ≤ displaced firstDir x from sq_nonneg _))
      (by norm_num)).trans (ht.trans ((hh t).2.trans (fit_square j)))

theorem core_start : core StartingPoint.start 0 :=
  core_le NoSquare.start_below le_rfl (by norm_num [StartingPoint.start,Numeric.endpoint])
    (.inl rfl) start_window Detour.initial (Continuation.checked_shells.columns.weights_le 0)

theorem core_row {i : Fin 5} (h : Continuation.OnRow i p) (s : Continuation.Segment i p) :
    core p i.succ := by
  have hw := row_window h s
  have hc : weightCap i.succ = Continuation.limits i 0 := by fin_cases i <;> rfl
  exact core_le h.2.2 (row_lo h) h.2.1 (.inr (row_hi h s)) hw
    (Detour.on_row h s (local_bk (by linarith [hw.hi])))
    (by rw [hc]; exact ((s p ⟨h.1,le_rfl⟩).2 0).2)
end C710.NoBLE.Directed.Spatial.Cut.Strip
