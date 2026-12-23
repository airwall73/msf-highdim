module

public import Insertion.ArcSquare

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Sum the exceptional displacements as a single site and one translated set of directions. -/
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

namespace Arc
open Toll Local
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

def rareCost (r w : Point) : ℝ := if r = w then 1 else 5/4

theorem rare_total (h : Zone p j) (hr : Strong p j) (V : Finset Point) (r w : Point) :
    ∑ v ∈ V, (if rare r w v then T p v else 0) ≤ rareCost r w := by
  have hm : ∑ v ∈ V, atom (v-0) ≤ (1:ℝ) := by
    simpa using trace_atom (f:=fun _ => 1) (fun _ => zero_le_one) V 0
  by_cases he : r = w
  · rw [rareCost,ite_eq_left he]
    apply le_trans _ hm
    refine sum_le_sum fun v _ => ?_
    by_cases hv : v = 0
    · simp [rare,he,hv,atom,K_delta,puncture]
    simp [rare,he,hv,atom]
  let d := r-w
  have ha (x) := trace_atom (puncture_nn p) V x
  have hb : ∑ v ∈ V, ∑ i, puncture p v * atom (v-(d-edge i)) ≤ 20*costU j := by
    rw [sum_comm]
    apply (sum_le_sum (s:=univ) fun i _ => ha (d-edge i)).trans
    have hf : lineN p 1 = puncture p := by
      funext y
      by_cases hv : y = 0 <;> simp [lineN,reduce_one,puncture,hv]
    simpa only [hf,adj,d] using (adj_cost h hr (sub_ne_zero.mpr he)).1
  have hc : 20*costU j ≤ 18/100 := by
    fin_cases j <;> norm_num [costU,incU,stepFee,Strip.d,Numeric.endpoint,pTwo,width,zMax,alpha,rowFourier,Continuation.outer]
  have hs (v) : (if rare r w v then T p v else 0) ≤ atom (v-0) +
      puncture p v * atom (v-d) + ∑ i, puncture p v * atom (v-(d-edge i)) := by
    have ht (x) : 0 ≤ puncture p v * atom (v-x) := mul_nonneg (puncture_nn _ _)
      (by unfold atom; split <;> norm_num)
    have hu := sum_nonneg (s:=univ) fun i _ => ht (d-edge i)
    split
    next hv =>
      rw [K_delta,sub_zero]
      rw [rare,ite_eq_right he] at hv
      rcases hv with hz|⟨i,hi⟩
      · have hv' : v = d := (sub_eq_zero.mp hz).symm
        rw [show atom (v-d) = 1 by simp [atom,hv'],mul_one]
        exact le_add_of_nonneg_right hu
      have hh : v-(d-edge i) = 0 := by rw [show v-(d-edge i) = -(r-w-v-edge i) by unfold d; abel,hi,neg_zero]
      have hl := single_le_sum (s:=univ) (f:=fun k => puncture p v * atom (v-(d-edge k)))
        (fun k _ => ht _) (mem_univ i)
      rw [hh,show atom 0 = 1 by simp [atom],mul_one] at hl
      linarith only [hl,ht d]
    exact add_nonneg (add_nonneg (by unfold atom; split <;> norm_num) (ht d)) hu
  apply (sum_le_sum fun v _ => hs v).trans
  rw [sum_add_distrib,sum_add_distrib,rareCost,ite_eq_right he]
  linarith only [hm,ha d,hb,hc,(small h d).1]

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
