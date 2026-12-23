module

public import Insertion.BoundPhysical

@[expose] public section


/-! M15–M16 (1569). Use the shifted return bounds to sharpen
the zero-source contribution. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal

theorem sharp_gaps (h : Zone p j) (D : Finset Point) :
    ∑ d ∈ D, gapCost p d ≤ closedPrice j := by
  have ht := cube_origin h
  rw [← ENNReal.ofReal_le_ofReal_iff ((reduced_nn _ _ _).trans ht),
    ENNReal.ofReal_sum_of_nonneg (fun d _ => gap_nn _ _)]
  apply le_trans _ ((congrFun (reduced_eq h.sub 3) 0).le.trans (ENNReal.ofReal_le_ofReal ht))
  rw [convPow,Spread.pow_two,conv]
  apply le_trans _ (ENNReal.sum_le_tsum D)
  exact sum_le_sum fun d _ => by rw [zero_sub]; exact ENNReal.ofReal_toReal_le

theorem sharp_channels (h : Zone p j) (i : Dir) (A B : Finset Point) :
    ∑ a ∈ A, ∑ v ∈ B, channel p i a v ≤ neighborPair j + nearPrice j := by
  have ht := fold_full h.sub 2 B (edge i) 0
  rw [zero_sub,← opposite] at ht
  apply le_trans _ (ht.trans (add_le_add (paired_neighbor h _) (cube_edge h (edge_mem _))))
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  simp only [channel,← sum_mul,zero_sub,two_flip]
  rw [mul_comm,← neg_sub v (edge i),even_T]
  apply mul_le_mul_of_nonneg_left _ (T_nn _ _)
  simpa only [sub_zero] using open_two h.sub A 0 v

def sharpFactor (j : Fin 6) := neighborPair j + nearPrice j + closedPrice j

theorem sharp_nn (h : Zone p j) : 0 ≤ sharpFactor j :=
  add_nonneg ((sum_nonneg (s:=∅) fun a _ => sum_nonneg fun v _ => channel_nn p firstDir a v).trans
    (sharp_channels h firstDir ∅ ∅)) ((reduced_nn _ _ _).trans (cube_origin h))

theorem sharp_spending (h : Zone p j) (i : Dir) (A : Finset Point) :
    (∑ a ∈ A, ∑ v ∈ A, spending p j i a v) ≤ sharpFactor j * fullCap j := by
  let D := A.biUnion fun a => A.map (Equiv.subRight a).toEmbedding
  let f := fun a d => R a * T p a * T p (edge i-d-a) * gapCost p d
  have ht (a) (ha : a ∈ A) :
      ∑ v ∈ A, R a * T p a * T p (edge i-v) * gapCost p (v-a) ≤ ∑ d ∈ D, f a d := by
    have hh : A.map (Equiv.subRight a).toEmbedding ⊆ D :=
      subset_biUnion_of_mem (fun a => A.map (Equiv.subRight a).toEmbedding) ha
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hh (fun d _ _ => show 0 ≤ f a d from
      mul_nonneg (mul_nonneg (mul_nonneg (R_nn _) (T_nn _ _)) (T_nn _ _)) (gap_nn _ _)))
    rw [sum_map]
    exact le_of_eq (sum_congr rfl fun v _ => by
      simp only [f,Equiv.coe_toEmbedding,Equiv.subRight_apply,show edge i-(v-a)-a = edge i-v by abel])
  simp only [spending,sum_add_distrib,← sum_mul]
  have hn := full_nn j
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (sharp_channels h i A A) hn)
    (sum_le_sum ht)) ?_
  rw [sum_comm (f:=f)]
  have hg : (∑ d ∈ D, ∑ a ∈ A, f a d) ≤ closedPrice j * fullCap j := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (sharp_gaps h D) hn)
    rw [sum_mul]
    refine sum_le_sum fun d _ => ?_
    unfold f
    rw [← sum_mul,mul_comm (gapCost p d)]
    exact mul_le_mul_of_nonneg_right (weighted_pair h.sub h.hi h.weight A (edge i-d)) (gap_nn _ _)
  rw [sharpFactor,add_mul (_+_) _]
  exact add_le_add le_rfl hg

end C710.NoBLE.Directed.Spatial.Cut.Strip
