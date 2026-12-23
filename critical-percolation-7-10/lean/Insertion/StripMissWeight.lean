module

public import Insertion.StripPaired
public import Insertion.StripExtra

@[expose] public section


/-! M15–M16 (1569). Price the moment of the histories with distinct
terminal visits after a zero cut. Sum over both the split vertex
and the underlying cluster using the established summability. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Filter Topology
open scoped ENNReal

theorem weighted_bill (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hw : weights p 2 ≤ ENNReal.ofReal (openCap j)) (hb : (p:ℝ) ≤ 1/2)
    (i : Dir) (A s : Finset Point) :
    (∑ y ∈ s, (∑ a ∈ A, left p i a * forkSum p (exitNode i a) y a) * R y)
      ≤ 282/1000 * fullCap j := by
  have ht (y a : Point) : Tendsto (fun B : Finset Point =>
      left p i a * ∑ v ∈ B, forkTerm p (exitNode i a) y a v) atTop
      (𝓝 (left p i a * forkSum p (exitNode i a) y a)) :=
    (fork_sum hp (exitNode i a) y a).hasSum.const_mul _
  apply le_of_tendsto' (tendsto_finsetSum s fun y _ =>
    (tendsto_finsetSum A fun a _ => ht y a).mul_const (R y))
  intro B
  let D := mirror (A ∪ B) (edge i)
  have ha : A ⊆ D := subset_union_left.trans subset_union_left
  have hv : B ⊆ D := subset_union_right.trans subset_union_left
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply le_trans _ ((paired_sum hp hu hf hw i s (A ∪ B)).trans
    (spending_limit hp h hu hf hw hb i D))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun a => ∑ v ∈ D, endWeight p i s a v)
    ha (fun a _ _ => sum_nonneg (fun v _ => end_nn _ _ _ _ _)))
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  exact sum_le_sum_of_subset_of_nonneg hv (fun v _ _ => end_nn p i s a v)

def distinctCost (j : Fin 6) := 532/10000 / 2 * (282/1000 * fullCap j)

theorem missing_weight (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hw : weights p 2 ≤ ENNReal.ofReal (openCap j)) (hb : (p:ℝ) ≤ 1/2)
    (i : Dir) (s : Finset Point) :
    (∑ y ∈ s, missing p i y * R y) ≤ distinctCost j := by
  have hh (y : Point) := (any_sum hp (fun C => remainder (cut i C) y) i).hasSum
  apply le_of_tendsto' (tendsto_finsetSum s fun y _ => (hh y).mul_const (R y))
  intro I
  apply (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (missing_finite hp hb i y I)
    (R_nn y)).trans
  simp only [mul_assoc,← mul_sum]
  have hu' : (p:ℝ) ≤ 532/10000 := by
    apply hu.trans
    fin_cases j <;> norm_num [Numeric.endpoint,pTwo,width]
  apply (mul_le_mul_of_nonneg_left (weighted_bill hp h hu hf hw hb i (I.biUnion id) s)
    (div_nonneg p.property.1 (by norm_num : (0:ℝ) ≤ 2))).trans
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu' (by norm_num))
    (mul_nonneg (by norm_num) (full_nn _))

theorem missing_nn (p : unitInterval) (i : Dir) (x : Point) : 0 ≤ missing p i x :=
  tsum_nonneg fun _ => mul_nonneg (weight_nonneg _ _ _ _ _) measureReal_nonneg

theorem missing_shift (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hw : weights p 2 ≤ ENNReal.ofReal (openCap j)) (hb : (p:ℝ) ≤ 1/2)
    (s : Finset Point) :
    (∑ y ∈ s, missing p firstDir y * displaced firstDir y) ≤
      2*(distinctCost j + 94/10^6) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (missing_weight hp h hu hf hw hb firstDir s)
    (missing_mass hp h hu hf hb firstDir s)) (by norm_num : (0:ℝ) ≤ 2))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun y _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (move 1 y) (missing_nn p firstDir y)]

end C710.NoBLE.Directed.Spatial.Cut.Strip
