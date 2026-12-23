module

public import Insertion.StripResidual

@[expose] public section


/-! M14–M16 (1558–1569). Only histories with a nonzero first cut,
different terminal visits or a deleted initial bond remain to be
estimated. Display their exact unused budgets. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

def remaining (j : Fin 6) : Fin 5 → ℝ := fun i =>
  Finite.lowOne j i - ![amount j,amount j/20,spread j,spread j/20,0] i

set_option maxHeartbeats 1800000 in
theorem reserves_shared (j : Fin 6) :
    4002/10^6 ≤ remaining j 0 ∧ 687/10^6 ≤ remaining j 1 ∧
    18836/10^6 ≤ remaining j 2 ∧ 4529/10^6 ≤ remaining j 3 := by
  fin_cases j <;> norm_num [remaining,amount,spread,coreMass,coreSquare,
    Finite.lowOne,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale]

theorem priced_start : priced StartingPoint.start 0 := by
  have hb : (StartingPoint.start:ℝ) ≤ 1/2 := by norm_num [StartingPoint.start,pTwo]
  exact shared_prices NoSquare.start_below hb (allocation NoSquare.start_below le_rfl
    (by norm_num [StartingPoint.start,Numeric.endpoint]) (.inl rfl) start_window
    Detour.initial (Continuation.checked_shells.columns.weights_le 0))

theorem priced_row {i : Fin 5} (h : Continuation.OnRow i p) (s : Continuation.Segment i p) :
    priced p i.succ := by
  have hw := row_window h s
  have hb : (p:ℝ) ≤ 1/2 := by linarith [hw.hi]
  have hc : weightCap i.succ = Continuation.limits i 0 := by fin_cases i <;> rfl
  exact shared_prices h.2.2 hb (allocation h.2.2 (row_lo h) h.2.1 (.inr (row_hi h s)) hw
    (Detour.on_row h s (local_bk hb)) (by rw [hc]; exact ((s p ⟨h.1,le_rfl⟩).2 0).2))

theorem overrun (hp : p < pc nnSteps) (h : priced p j) (s : Finset Point) :
    (∑ x ∈ s, |(actual hp 1).xi.fn x| * 1) - Finite.lowOne j 0 ≤
      (∑ x ∈ s, rootRest p x) - remaining j 0 ∧
    (∑ x ∈ s, |((actual hp 1).directed firstDir).fn x| * 1) - Finite.lowOne j 1 ≤
      (∑ x ∈ s, branchRest p firstDir x) - remaining j 1 ∧
    (∑ x ∈ s, |(actual hp 1).xi.fn x| * R x) - Finite.lowOne j 2 ≤
      (∑ x ∈ s, rootRest p x * R x) - remaining j 2 ∧
    (∑ x ∈ s, |((actual hp 1).directed firstDir).fn x| * displaced firstDir x)
      - Finite.lowOne j 3 ≤
      (∑ x ∈ s, branchRest p firstDir x * displaced firstDir x) - remaining j 3 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h s
  have ha := sum_le_sum (s:=s) fun x _ => split_root hp x
  have hb := sum_le_sum (s:=s) fun x _ => split_branch hp firstDir x
  have hc := sum_le_sum (s:=s) fun x _ => mul_le_mul_of_nonneg_right (split_root hp x)
    (show 0 ≤ R x from R_nn _)
  have hd := sum_le_sum (s:=s) fun x _ => mul_le_mul_of_nonneg_right (split_branch hp firstDir x)
    (show 0 ≤ displaced firstDir x from sq_nonneg _)
  simp only [add_mul,sum_add_distrib] at ha hb hc hd
  rw [show remaining j 0 = Finite.lowOne j 0 - amount j from rfl,
    show remaining j 1 = Finite.lowOne j 1 - amount j/20 from rfl,
    show remaining j 2 = Finite.lowOne j 2 - spread j from rfl,
    show remaining j 3 = Finite.lowOne j 3 - spread j/20 from rfl]
  simp only [mul_one]
  exact ⟨by linarith only [ha,h₀],by linarith only [hb,h₁],
    by linarith only [hc,h₂],by linarith only [hd,h₃]⟩
end C710.NoBLE.Directed.Spatial.Cut.Strip
