module

public import Insertion.SpanPhysical
public import Insertion.FloorOrders

@[expose] public section


/-! M17–M19 (1159–1205 and 1571–1575). Uniform terminal costs
at all incoming nodes. Keep the deleted leg for the common visit
and sum out the second arm of the distinct visit. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor Filter Topology

abbrev Feed := Dir → Point → Point → ℝ
def massEnd (p : unitInterval) (j : Fin 6) : Feed := fun i u b =>
  if b = u then 0 else
  restricted p (touch {u}) (next i u) b * mD j +
  (puncture p (b-next i u) + reduced p 2 (b-next i u)) * (15/1000)

def traceEnd (p : unitInterval) (j : Fin 6) : Feed := fun i u b =>
  if b = u then 0 else
  restricted p (touch {u}) (next i u) b * tD j +
  (puncture p (b-next i u) + reduced p 2 (b-next i u)) * (fullCap j/2)

theorem fork_mark (h : Zone p j) (q : Node) (s : Finset Point) (b t : Point) :
    ∑ y ∈ s, forkTerm p (tagged q b) y b t * R (y-b) ≤
      T p (t-q.origin) * puncture p (b-t) * fullCap j := by
  let D := s.map (Equiv.subRight b).toEmbedding
  have hc := mul_nonneg (show 0 ≤ T p (t-q.origin) from T_nn _ _)
    (show 0 ≤ puncture p (b-t) from puncture_nn _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (weighted_pair h.sub h.hi h.weight D (t-b)) hc)
  unfold D
  rw [sum_map,mul_sum]
  refine sum_le_sum fun y _ => ?_
  simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,
    show t-b-(y-b)=t-y by abel,← neg_sub y t,even_T]
  have hf := arm_factors p q b b t y
  simp only [sides,legs,sub_self,sub_zero,show q.origin-b-(t-b)=q.origin-t by abel,
    show t-b-(y-b)=t-y by abel,show T p 0 = 1 by simp [K_delta,atom,puncture],one_mul] at hf
  rw [← neg_sub t q.origin,even_T,← neg_sub b t,puncture_neg,← neg_sub y t,puncture_neg] at hf
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul (puncture_le p (y-b)) (puncture_le p (y-t))
    (puncture_nn _ _) (T_nn _ _)) hc
  exact (mul_le_mul_of_nonneg_right (hf.trans hu) (R_nn (y-b))).trans_eq (by ring)

theorem fork_at_mark (h : Zone p j) (q : Node) (s : Finset Point) (b : Point) :
    ∑ y ∈ s, forkSum p (tagged q b) y b * R (y-b) ≤
      (puncture p (b-q.origin) + reduced p 2 (b-q.origin)) * fullCap j := by
  apply le_of_tendsto' (tendsto_finsetSum s fun y _ =>
    (fork_sum h.sub (tagged q b) y b).hasSum.mul_const (R (y-b)))
  intro A
  simp only [sum_mul]
  rw [sum_comm]
  apply (sum_le_sum fun t _ => fork_mark h q s b t).trans
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (full_nn j)
  simpa only [reduce_one] using fold_full h.sub 1 A q.origin b

theorem chain_end (h : Zone p j) (s : Finset Point) (i : Dir) (u b : Point) :
    ends p s i u b ≤ massEnd p j i u b ∧
    weightedEnds p s b i u b ≤ traceEnd p j i u b := by
  by_cases he : b = u
  · subst b
    simp [ends,weightedEnds,massEnd,traceEnd,at_source]
  have ht := last_split h (incoming i u) s b
  have hw := fork_at_mark h (incoming i u) s b
  have hc : (endNode i u b).block = touch {u} := rfl
  have hv : (endNode i u b).origin = next i u := rfl
  have hx : (incoming i u).origin = next i u := rfl
  rw [hx] at ht hw
  simp only [ends,weightedEnds,lastCost,hc,hv,massEnd,traceEnd,ite_eq_right he,
    sum_add_distrib,add_mul,div_mul_eq_mul_div,mul_assoc,← sum_div,← mul_sum]
  have hn := res_nn p (touch {u}) (next i u) b
  constructor
  · apply add_le_add (mul_le_mul_of_nonneg_left (full_mass h s b) hn)
    unfold endNode
    linarith only [ht]
  apply add_le_add (mul_le_mul_of_nonneg_left (moment_at h s b) hn)
  unfold endNode
  linarith only [hw]

end C710.NoBLE.Directed.Spatial.Cut.Strip
