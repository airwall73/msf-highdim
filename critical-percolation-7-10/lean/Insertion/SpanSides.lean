module

public import Insertion.SpanGap

@[expose] public section


/-! M15–M16 (1569). Sum both exterior arms and the nontrivial
gap. The two atom placements each leave an open pair. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def sidesCost (p : unitInterval) (q : Point) :=
  puncture p q + 2*reduced p 2 q + reduced p 3 q

theorem sidesCost_nn (p : unitInterval) (q : Point) : 0 ≤ sidesCost p q :=
  add_nonneg (add_nonneg (puncture_nn _ _) (mul_nonneg (by norm_num) (reduced_nn _ _ _)))
    (reduced_nn _ _ _)

theorem open_full (hp : p < pc nnSteps) (S : Finset Point) (q : Point) :
    ∑ g ∈ S, puncture p g * T p (q-g) ≤ puncture p q + reduced p 2 q := by
  have ht := fold_full hp 1 (S.map (Equiv.subLeft q).toEmbedding) 0 q
  rw [sum_map,reduce_one,sub_zero] at ht
  simpa only [Equiv.coe_toEmbedding,Equiv.subLeft_apply,sub_zero,sub_sub_cancel,
    mul_comm (T p _)] using ht

theorem sum_sides (hp : p < pc nnSteps) (G A : Finset Point) (q : Point) :
    ∑ g ∈ G, ∑ l ∈ A, sides p q g l ≤ sidesCost p q := by
  have ht (l : Point) : ∑ g ∈ G, sides p q g l ≤
      T p l * (puncture p (q-l) + reduced p 2 (q-l)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (open_full hp G (q-l)) (T_nn _ _))
    rw [mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [sides,show q-g-l=q-l-g by abel,mul_assoc,mul_comm (T p (q-l-g))]
  rw [sum_comm]
  apply (sum_le_sum fun l _ => ht l).trans
  have ha := fold_full hp 1 A 0 q
  have hb := fold_full hp 2 A 0 q
  simp only [sub_zero,reduce_one,Nat.reduceAdd] at ha hb
  simp only [mul_add,sum_add_distrib,sidesCost]
  linarith only [ha,hb]

def fanCost (p : unitInterval) (j : Fin 6) (c q : Point) :=
  sidesCost p q * (fullCap j + 3/100 * middle c q) + fullCap j * closedPrice j

theorem arch_total (h : Zone p j) (Y G A : Finset Point) (c q : Point) :
    ∑ g ∈ G, ∑ l ∈ A, sides p q g l * arch p Y (c+l) g ≤ fanCost p j c q := by
  let D := G.biUnion (fun g => mirror A (q-g))
  have ht : (∑ g ∈ G, ∑ l ∈ mirror A (q-g), sides p q g l) ≤ sidesCost p q := by
    apply le_trans _ (sum_sides h.sub G D q)
    exact sum_le_sum fun g hg => sum_le_sum_of_subset_of_nonneg
      (subset_biUnion_of_mem (fun g => mirror A (q-g)) hg) (fun l _ _ => sides_nn _ _ _ _)
  apply (sum_le_sum fun g _ => arch_row h Y A c q g).trans
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right ht
    (add_nonneg (full_nn _) (mul_nonneg (by norm_num) (middle_nn _ _))))
    (mul_le_mul_of_nonneg_left (sharp_gaps h G) (full_nn j))

end C710.NoBLE.Directed.Spatial.Cut.Strip
