module

public import Insertion.SpanSides

@[expose] public section


/-! M15–M16, 1569. Apply the reflected-gap estimate to the
distinct terminal visits, uniformly over the finite truncations. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Filter Topology

def differences (Y A : Finset Point) := A.biUnion fun b => Y.map (Equiv.subRight b).toEmbedding

theorem sum_difference {A : Finset Point} (Y : Finset Point) {b : Point} (hb : b ∈ A)
    {F G : Test} (hg : 0 ≤ G) (h : ∀ y, F y ≤ G (y-b)) :
    ∑ y ∈ Y, F y ≤ ∑ t ∈ differences Y A, G t := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=G)
    (subset_biUnion_of_mem (fun b => Y.map (Equiv.subRight b).toEmbedding) hb)
    (fun t _ _ => hg t))
  rw [sum_map]
  exact sum_le_sum fun y _ => h y

theorem arm_factors (p : unitInterval) (q : Node) (z b t y : Point) :
    T p (b-z) * forkTerm p (tagged q b) y b t ≤
      sides p (q.origin-z) (t-b) (b-z) * legs p (t-b) (y-b) := by
  simp only [forkTerm,tagged,Set.mem_singleton_iff]
  split
  · rename_i hh
    have ht := (res_tau p q.block q.origin t).trans_eq (Lace.translate nn p _ _)
    have ha := mul_le_mul ht (mul_le_mul (mul_le_mul
      (restrict_open p q.block hh.2.1) (restrict_open p q.block (Ne.symm hh.1))
      (res_nn _ _ _ _) (puncture_nn _ _)) (restrict_open p q.block hh.2.2) (res_nn _ _ _ _)
      (mul_nonneg (puncture_nn _ _) (puncture_nn _ _)))
      (mul_nonneg (mul_nonneg (res_nn _ _ _ _) (res_nn _ _ _ _)) (res_nn _ _ _ _)) (T_nn _ _)
    apply (mul_le_mul_of_nonneg_left ha (T_nn p (b-z))).trans_eq
    rw [sides,legs,show q.origin-z-(t-b)-(b-z)=q.origin-t by abel,
      show t-b-(y-b)=t-y by abel,← neg_sub t q.origin,even_T,← neg_sub b t,puncture_neg,
      ← neg_sub y t,puncture_neg]
    ring
  rw [mul_zero]
  exact mul_nonneg (sides_nn _ _ _ _) (legs_nn _ _ _)

theorem fork_finite_trace (h : Zone p j) (q : Node) (z a : Point) (A B Y : Finset Point) :
    ∑ b ∈ A, T p (b-z) * (∑ y ∈ Y, (∑ t ∈ B, forkTerm p (tagged q b) y b t) * R (y-a)) ≤
      fanCost p j (z-a) (q.origin-z) := by
  let L := A.map (Equiv.subRight z).toEmbedding
  let G := differences B A
  let D := differences Y A
  let F := fun g l => sides p (q.origin-z) g l * arch p D (z-a+l) g
  have hn (g l) : 0 ≤ F g l := mul_nonneg (sides_nn _ _ _ _) (arch_nn _ _ _ _)
  have ht : ∑ g ∈ G, ∑ l ∈ L, F g l ≤ fanCost p j (z-a) (q.origin-z) :=
    arch_total h D G L _ _
  rw [sum_comm] at ht
  unfold L at ht
  rw [sum_map] at ht
  apply le_trans _ ht
  refine sum_le_sum fun b hb => ?_
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_difference B hb (fun g => hn g (b-z)) fun t => ?_
  simp only [F,arch,mul_sum,Equiv.coe_toEmbedding,Equiv.subRight_apply]
  refine sum_difference Y hb (fun w => mul_nonneg (sides_nn _ _ _ _)
    (mul_nonneg (legs_nn _ _ _) (R_nn _))) fun y => ?_
  rw [← mul_assoc,← mul_assoc,show z-a+(b-z)+(y-b)=y-a by abel]
  exact mul_le_mul_of_nonneg_right (arm_factors p q z b t y) (R_nn _)

theorem fork_trace (h : Zone p j) (q : Node) (z a : Point) (A Y : Finset Point) :
    ∑ b ∈ A, T p (b-z) * (∑ y ∈ Y, forkSum p (tagged q b) y b * R (y-a)) ≤
      fanCost p j (z-a) (q.origin-z) := by
  have ht (b y : Point) : Tendsto (fun B : Finset Point =>
      (∑ t ∈ B, forkTerm p (tagged q b) y b t)*R (y-a)) atTop
      (𝓝 (forkSum p (tagged q b) y b*R (y-a))) :=
    (fork_sum h.sub (tagged q b) y b).hasSum.mul_const _
  apply le_of_tendsto' (tendsto_finsetSum A fun b _ =>
    (tendsto_finsetSum Y fun y _ => ht b y).const_mul (T p (b-z)))
  exact fun B => fork_finite_trace h q z a A B Y

end C710.NoBLE.Directed.Spatial.Cut.Strip
