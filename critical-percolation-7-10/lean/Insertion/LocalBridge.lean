module

public import Insertion.LocalAverage

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Bound the unweighted exterior pair with both punctures at equality and one puncture on all other visits. -/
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

namespace Local
open Toll
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

theorem bridge_flat (h : Zone p j) (hr : Strong p j) (D : Dir → Finset Point)
    (r w : Point) (hd : ∀ i, r ∉ D i) :
    ∑ i, ∑ a ∈ D i, T p (a-w)*puncture p (a-next i r) ≤ 20*(28/1000) := by
  by_cases he : r = w
  · subst w
    have ht (i) : ∑ a ∈ D i, T p (a-r)*puncture p (a-next i r) ≤ 28/1000 := by
      have hh : next i r - r ≠ 0 := by
        rw [next,show r-edge i-r= -edge i by abel]
        exact neg_ne_zero.mpr (Plaquette.ne_zero _)
      apply le_trans _ ((open_join h (D i) r (next i r)).trans
        ((price_two_out h hh).trans (by norm_num)))
      exact sum_le_sum fun a ha => by
        rw [show puncture p (a-r) = T p (a-r) by simp [puncture,sub_ne_zero.mpr
          (show a ≠ r from fun hr => hd i (hr ▸ ha))]]
    have hh := sum_le_sum (s:=univ) fun i _ => ht i
    rw [sum_const,nsmul_eq_mul,dir_count] at hh
    exact hh
  have ht (i) : ∑ a ∈ D i, T p (a-w)*puncture p (a-next i r) ≤
      puncture p (r-w-edge i) + reduced p 2 (r-w-edge i) := by
    have hv := trace_atom (fun a => puncture_nn p (a-next i r)) (D i) w
    rw [show w-next i r= -(r-w-edge i) by unfold next; abel,puncture_neg] at hv
    have hu := open_join h (D i) w (next i r)
    rw [show next i r-w=r-w-edge i by unfold next; abel] at hu
    simp only [K_delta,add_mul,sum_add_distrib,mul_comm (atom _) _]
    exact add_le_add hv hu
  apply (sum_le_sum (s:=univ) fun i _ => ht i).trans
  rw [sum_add_distrib]
  have he' : lineN p 1 = puncture p := by
    funext x
    by_cases hx : x = 0 <;> simp [lineN,hx,reduce_one,puncture]
  have hb := (adj_cost h hr (sub_ne_zero.mpr he)).1
  rw [he'] at hb
  apply (add_le_add hb (big_means h hr (r-w)).1).trans
  fin_cases j <;> norm_num [costU,incU,bigQ,costPair,stepFee,d,Numeric.endpoint,pTwo,width,
    zMax,alpha,rowFourier,Continuation.outer]

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
