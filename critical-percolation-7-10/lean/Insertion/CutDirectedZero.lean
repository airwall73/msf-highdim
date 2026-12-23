module

public import Insertion.CutGateShift

@[expose] public section


/-! M13–M14, line 1556. The single open path price and the two
root estimates give all three directed estimates of order zero. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Gate

/-- A sufficient price for τ₃(e₁) in units of 10⁻¹⁸. -/
def detourPrice (j : Fin 6) : ℝ :=
  ![3966503524032301,4032038828820677,4061828551161655,4092487324444122,
    4124751729095469,4158498351371054] j / 10^18

set_option maxHeartbeats 1200000 in
theorem zero_prices (j : Fin 6) :
    detourPrice j * (1+Finite.lowZero j 0) ≤ Finite.lowZero j 1 ∧
    detourPrice j * Finite.lowZero j 2 ≤ Finite.lowZero j 3 ∧
    detourPrice j * (Finite.lowZero j 2 + (1+Finite.lowZero j 0)) ≤ Finite.lowZero j 4 := by
  fin_cases j <;> norm_num [detourPrice,Finite.lowZero,Finite.diagramBudget,Finite.values,
    Finite.units,Finite.scale]

def basic (hp : p < pc nnSteps) := (tree hp none 0).stopped hp

theorem basic_charge (h : Charge (actual hp 0).xi (Finite.lowZero j 0) (Finite.lowZero j 2)) :
    Charge (basic hp) (1+Finite.lowZero j 0) (Finite.lowZero j 2) := by
  have he := delta_charge.plus h
  rw [zero_add] at he
  apply he.mono
  intro x
  change |(basic hp).fn x| ≤ |(K.delta 1).fn x + (-1:ℝ)^0*((basic hp).fn x-(K.delta 1).fn x)|
  simp

theorem basic_symm (hp : p < pc nnSteps) : Symmetric (basic hp) := by
  let g := Motion.signed (Equiv.refl _) (fun _ => true)
  exact fun x => (g.root_history hp 0).stop x

theorem shift_le (hp : p < pc nnSteps) (w : Point → ℝ) (hw : ∀ x, 0 ≤ w x)
    (s : Finset Point) :
    ∑ x ∈ s, |((actual hp 0).directed firstDir).fn x| * w x ≤
      u0 p * ∑ x ∈ s.map (Equiv.subRight (edge firstDir)).toEmbedding,
        |(basic hp).fn x| * w (x+edge firstDir) := by
  rw [sum_map,mul_sum]
  exact sum_le_sum fun x _ => by
    simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,sub_add_cancel,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (directed_le hp _ _) (hw _)

theorem direct_zero (h : Charge (actual hp 0).xi (Finite.lowZero j 0) (Finite.lowZero j 2))
    (hu : u0 p ≤ detourPrice j) (s : Finset Point) :
    (∑ x ∈ s, |((actual hp 0).directed firstDir).fn x| * 1) ≤ Finite.lowZero j 1 ∧
    (∑ x ∈ s, |((actual hp 0).directed firstDir).fn x| * displaced firstDir x) ≤ Finite.lowZero j 3 ∧
    (∑ x ∈ s, |((actual hp 0).directed firstDir).fn x| * euclidean x^2) ≤ Finite.lowZero j 4 := by
  have hc := basic_charge h
  obtain ⟨ha,hb,hd⟩ := zero_prices j
  have hn : 0 ≤ u0 p := measureReal_nonneg
  have H {A B C : ℝ} (ha' : detourPrice j * B ≤ C) (hb' : A ≤ B) (hB : 0 ≤ B) :
      u0 p * A ≤ C := (mul_le_mul_of_nonneg_left hb' hn).trans
        ((mul_le_mul_of_nonneg_right hu hB).trans ha')
  refine ⟨(shift_le hp _ (fun _ => zero_le_one) s).trans (H ha ?_ hc.nonneg.1),
    (shift_le hp _ (fun _ => sq_nonneg _) s).trans (H hb ?_ hc.nonneg.2),
    (shift_le hp _ (fun _ => sq_nonneg _) s).trans (H hd ?_ (add_nonneg hc.nonneg.2 hc.nonneg.1))⟩
  · simp only [mul_one]
    exact (((basic hp).sum.abs).sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans hc.size
  · simp only [add_sub_cancel_right]
    exact hc.trace _
  obtain ⟨hs,ht⟩ := hc.shift (basic_symm hp) (edge firstDir)
  rw [Plaquette.unit_sq,mul_one] at ht
  exact (hs.sum_le_tsum _ (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))).trans ht

end Gate

end C710.NoBLE.Directed.Spatial.Cut
