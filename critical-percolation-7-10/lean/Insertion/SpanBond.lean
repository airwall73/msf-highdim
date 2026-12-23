module

public import Insertion.SpanValues

@[expose] public section


/-! M15–M16 (1569). At the deleted bond, also price the moment
of the attachment site relative to the distinguished neighbour. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

theorem weighted_open_square (h : Zone p j) (s : Finset Point) (a : Point) :
    ∑ z ∈ s, puncture p (z-a)^2 * R (z-a) ≤ fullCap j := by
  have ht := closed_fold h.sub h.hi h.weight (s.map (Equiv.subRight a).toEmbedding)
  rw [sum_map] at ht
  apply le_trans _ ht
  refine sum_le_sum fun z _ => ?_
  simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,weight]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (puncture_nn p (z-a))
    (puncture_le p (z-a)) 2) (R_nn (z-a))).trans_eq (by ring)

theorem bridge_moment (h : Zone p j) (hw : pinned p j) (s : Finset Point) :
    ∑ z ∈ s, right p firstDir z * left p firstDir z * R (z-east) ≤ 19/20*coreSquare j := by
  obtain ⟨t,ht⟩ := turn p s
  have hu := ht.trans ((bridge_bound h.sub h.lo h.hi h.ir h.win h.detour hw t).2.trans
    (fit_square j))
  simp only [bridge,mul_assoc,← mul_sum] at hu
  have hl : pTwo ≤ (p:ℝ) := h.lo
  have hc := mul_le_mul_of_nonneg_right hl (sum_nonneg (s:=s) fun z _ =>
    mul_nonneg (show 0 ≤ right p firstDir z from measureReal_nonneg)
      (mul_nonneg (show 0 ≤ left p firstDir z from measureReal_nonneg) (R_nn (z-east))))
  simp only [mul_assoc]
  change 20*((p:ℝ)*∑ z ∈ s, right p firstDir z * (left p firstDir z * R (z-east))) ≤ coreSquare j at hu
  unfold pTwo at hc
  have hn : 0 ≤ coreSquare j := by fin_cases j <;> norm_num [coreSquare]
  linarith only [hu,hc,hn]

theorem bond_trace (h : Zone p j) (hw : pinned p j) (s : Finset Point) :
    ∑ z ∈ s, bondPair p z * R (z-east) ≤ bondTraceRate j := by
  have ht : ∑ z ∈ s, puncture p (z-0)^2 * R (z-east) ≤ 2*(fullCap j+9/100) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (add_le_add (weighted_open_square h s 0) (open_square h s 0)) (by norm_num : (0:ℝ) ≤ 2))
    rw [← sum_add_distrib,mul_sum]
    exact sum_le_sum fun z _ => by
      rw [sub_zero]
      linarith only [mul_le_mul_of_nonneg_left (edge_sum z firstDir) (sq_nonneg (puncture p z))]
  apply (sum_le_sum (s:=s) fun z _ => mul_le_mul_of_nonneg_right (bond_cost h z)
    (R_nn (z-east))).trans
  simp only [add_mul,mul_assoc (u0 p),sum_add_distrib,← mul_sum]
  apply add_le_add (bridge_moment h hw s)
  exact mul_le_mul (h.detour.trans (global_prices j).2.1)
    ((add_le_add (weighted_open_square h s east) ht).trans_eq (by ring))
    (add_nonneg (sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (R_nn _))
      (sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (R_nn _))) (by norm_num)

end C710.NoBLE.Directed.Spatial.Cut.Strip
