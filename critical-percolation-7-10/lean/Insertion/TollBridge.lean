module

public import Insertion.TollKernel

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Use the missing atom of the exterior line for a uniform bridge bound. This bound will pay for the double connection and its internal marks. -/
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

theorem mixed (h : Zone p j) (A : Finset Point) (w x : Point) :
    ∑ a ∈ A, T p (a-w) * puncture p (a-x) ≤ 91/1000 := by
  have ht : ∑ a ∈ A, puncture p (a-x)*atom (a-w) ≤ puncture p (w-x) :=
    trace_atom (fun a => puncture_nn p (a-x)) A w
  have hh := open_join h A w x
  simp only [K_delta,add_mul,sum_add_distrib,mul_comm (atom _) _]
  by_cases he : x = w
  · subst x
    simp only [sub_self,show puncture p 0 = 0 by simp [puncture]] at ht hh
    linarith only [ht,hh,bubble_zero h]
  linarith only [ht,hh,(small h (w-x)).1,price_two_out h (sub_ne_zero.mpr he)]

theorem mixed_trace (h : Zone p j) (A : Finset Point) (w x : Point) :
    ∑ a ∈ A, T p (a-w) * puncture p (a-x) * R (a-x) ≤ 14/100 := by
  have ht := weighted_pair h.sub h.hi h.weight (A.map (Equiv.subRight x).toEmbedding) (w-x)
  simp only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply,sub_sub_sub_cancel_right] at ht
  apply le_trans _ (ht.trans (quote_prices j).2.2.1)
  refine sum_le_sum fun a _ => ?_
  rw [← neg_sub a w,even_T]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (puncture_le p (a-x)) (T_nn p (a-w))) (R_nn _)).trans_eq (by ring)

variable {I : Finset Dir} {r w g : Point}

theorem bridge (hv : View I r w g) (h : Zone p j) (ha : avgBound p j)
    (A : Finset Point) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    ∑ i ∈ I, ∑ a ∈ A, T p (a-w)*puncture p (a-next i r)*(d*R (a-g)+e) ≤
      (I.card:ℝ)*(d*(14/100)+e*(91/1000)) := by
  have hs : ∑ i ∈ I, ∑ a ∈ A, T p (a-w)*puncture p (a-next i r)*R (a-g) ≤
      (I.card:ℝ)*(14/100) := by
    apply le_trans _ ((hv.square h ha (fun _ => A) 0).trans
      (mul_le_mul_of_nonneg_left (unitCost_upper j g w) (Nat.cast_nonneg _)))
    simp only [lead,ite_self,add_zero,joint]
    exact sum_le_sum fun i _ => sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (puncture_le _ _) (T_nn _ _)) (R_nn _)
  have ht := sum_le_sum (s:=I) fun i _ => mixed h A w (next i r)
  rw [sum_const,nsmul_eq_mul] at ht
  simp only [mul_add,sum_add_distrib,mul_left_comm (T _ _ * puncture _ _) d,← mul_sum,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_left hs hd,mul_le_mul_of_nonneg_right ht he]

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
