module

public import Insertion.TollKernel

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Spend the second copy of the exterior moment only for a nonzero displacement of the double connection. -/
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

namespace Toll
variable {A : Finset Point} {H : Feed} {k l : ℝ}

variable {I : Finset Dir} {r w g : Point}

def factor (c : Point) : ℝ := if c = 0 then 1 else 2

theorem fee (r w g a c v : Point) :
    shiftFee g (a+c) (a+v) ≤ factor c*R (a+lead r w g v-g) + 2*R c := by
  have hf : 1 ≤ factor c := by unfold factor; split <;> norm_num
  by_cases he : g = w
  · subst g
    simp only [lead,ite_true,add_zero]
    apply (min_le_left _ _).trans
    rw [show a+c-w=a-w+c by abel]
    by_cases hc : c = 0
    · simp [hc,R_zero,factor]
    rw [factor,ite_eq_right hc]
    linarith only [R_twice (a-w) c]
  simp only [lead,ite_eq_right he]
  exact (min_le_right _ _).trans ((le_mul_of_one_le_left (R_nn _) hf).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (R_nn _))))

def price (c : Point) := factor c*(14/100)+2*R c*(109/100)

theorem factor_nn (c : Point) : 0 ≤ factor c := by unfold factor; split <;> norm_num

theorem price_nn (c : Point) : 0 ≤ price c :=
  add_nonneg (mul_nonneg (factor_nn c) (by norm_num))
    (mul_nonneg (mul_nonneg (by norm_num) (R_nn c)) (by norm_num))

theorem price_sum (h : Zone p j) (C : Finset Point) :
    ∑ c ∈ C, X p root c * price c ≤ 202/1000 := by
  have he (c) : X p root c * factor c ≤ X p root c + twinExtra p 0 c := by
    by_cases hc : c = 0 <;> simp [factor,hc,twinExtra]
    linarith
  have hh := sum_le_sum (s:=C) fun c _ => he c
  rw [sum_add_distrib] at hh
  have hm := full_mass h C 0
  have ht := moment_at h C 0
  simp only [sub_zero] at hm ht
  have hx : ∑ c ∈ C, X p root c * factor c ≤ 1018/1000 := by
    linarith only [hh,hm,twinExtra_sum h C 0,(global_prices j).1]
  have heq (c) : X p root c * price c =
      X p root c * factor c * (14/100) + X p root c * R c * (218/100) := by unfold price; ring
  simp only [heq,sum_add_distrib,← sum_mul]
  linarith only [hx,ht,(quote_prices j).1]

theorem lead_total (hv : View I r w g) (h : Zone p j) (ha : avgBound p j)
    (S : Finset Point) (c v : Point) :
    ∑ i ∈ I, ∑ a ∈ S, costAt p w (next i r) g a v c v ≤ (I.card:ℝ)*price c := by
  have ht := (hv.square h ha (fun _ => S) v).trans
    (mul_le_mul_of_nonneg_left (unitCost_upper j _ _) (Nat.cast_nonneg _))
  have hh (i) : ∑ a ∈ S, joint p w (next i r) a v ≤ 109/100 := by
    simp only [joint_shift]
    simpa only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply] using
      joined_flat h (next i r-w-v) (S.map (Equiv.subRight w).toEmbedding)
  have hx := sum_le_sum (s:=I) fun i _ => hh i
  rw [sum_const,nsmul_eq_mul] at hx
  apply (sum_le_sum fun i _ => sum_le_sum (s:=S) fun a _ =>
    mul_le_mul_of_nonneg_left (fee r w g a c v) (joint_nn p w (next i r) a v)).trans
  simp only [price,mul_add,sum_add_distrib,mul_left_comm (joint _ _ _ _ _) (factor c),
    ← mul_sum,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_left ht (factor_nn c),
    mul_le_mul_of_nonneg_right hx (R_nn c)]

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
