module

public import Insertion.StripWindow
public import Insertion.StripRates

@[expose] public section


/-! M13 (1091–1155 and 1556). Charge all longer pairs when the
sum of the exposed lengths first reaches ten. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams

def atTen (j : Fin 6) : ℝ := 20^10*(alpha*(104875/10^9)+d j*(L^2*(1095/10^6)))
def pairTen (j : Fin 6) : ℝ := 20^10*(alpha^2*(421767/10^9)+2*d j*(L^3*(5500/10^6)))

theorem ten (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hb : (p:ℝ) ≤ 1/2) :
    nb 10 (T p) 0 ≤ atTen j ∧ nb 10 (pair p) 0 ≤ pairTen j := by
  have hd := step_nn h
  have bk := local_bk hb
  constructor
  · apply (nb_mono (first_line hp h bk) 10 0).trans
    rw [nb_add,nb_mul,nb_mul,Pi.add_apply]
    have hv := v_step hp hu hf (by decide : 2 ≤ 4) (by decide : 2*5 ≤ 1+10) bound2_10 0
    refine (add_le_add (mul_le_mul_of_nonneg_left bound1 alpha_nn)
      (mul_le_mul_of_nonneg_left (nb_walk (v_nn p 2 1) 10 0) hd)).trans ?_
    rw [walk_v hp,atTen,mul_add,mul_left_comm (20^10:ℝ) alpha,
      mul_left_comm (rise p) (20^10)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by norm_num))
  apply (nb_mono (pair_line hp h bk) 10 0).trans
  rw [nb_add,nb_mul,nb_mul,Pi.add_apply]
  have hv := v_step hp hu hf (by decide : 3 ≤ 4) (by decide : 2*5 ≤ 1+10) bound3_10 0
  refine (add_le_add (mul_le_mul_of_nonneg_left bound2 (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (nb_walk (v_nn p 3 1) 10 0) (by positivity))).trans ?_
  rw [walk_v hp,pairTen,mul_add,mul_left_comm (20^10:ℝ) (alpha^2),
    mul_left_comm (2*rise p) (20^10),mul_assoc 2,mul_assoc 2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (by norm_num)) (by norm_num))

def massCap (j : Fin 6) : ℝ :=
  let z := Numeric.endpoint j
  360*z^4 + 91800*z^6 + 17695800*z^8 + z^10*(6*atTen j + pairTen j)

set_option maxHeartbeats 1500000 in
theorem mass_numbers (j : Fin 6) : massCap j ≤ 2*(Finite.lowZero j 0-Witness.nearPrice j) := by
  fin_cases j <;> norm_num [massCap,atTen,pairTen,d,L,alpha,Numeric.endpoint,pTwo,width,
    Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,Witness.nearPrice]

theorem charge_le (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hb : (p:ℝ) ≤ 1/2) :
    charge p 6 ≤ massCap j := by
  rw [charge_eq]
  have ht := ten hp h hu hf hb
  have hv (n : ℕ) := pow_le_pow_left₀ p.property.1 hu n
  refine add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hv 4) (by norm_num))
    (mul_le_mul_of_nonneg_left (hv 6) (by norm_num)))
    (mul_le_mul_of_nonneg_left (hv 8) (by norm_num))) ?_
  have h₁ := nb_nn (T_nn p) 10 0
  have h₂ := nb_nn (show 0 ≤ pair p from pair_pos p) 10 0
  have hz := p.property.1.trans hu
  exact mul_le_mul (hv 10) (add_le_add (mul_le_mul_of_nonneg_left ht.1 (by norm_num)) ht.2)
    (add_nonneg (mul_nonneg (by norm_num) h₁) h₂) (by positivity)

theorem mass (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hb : (p:ℝ) ≤ 1/2) :
    Witness.Outside p j (fun _ => 1) (Finite.lowZero j 0) := by
  intro s _ hs
  exact ((ordered_bill hb hs 6).trans (bill_le hp s 6)).trans
    ((charge_le hp h hu hf hb).trans (mass_numbers j))

end C710.NoBLE.Directed.Spatial.Cut.Strip
