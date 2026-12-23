module

public import Insertion.BoundClosed

@[expose] public section


/-! M15–M16, line 1569. Remaining moment budgets after
charging the sharpened estimates at the first source zero. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open Filter Topology

theorem sharp_weighted_bill (h : Zone p j)
    (i : Dir) (A s : Finset Point) :
    (∑ y ∈ s, (∑ a ∈ A, left p i a * forkSum p (exitNode i a) y a) * R y)
      ≤ sharpFactor j * fullCap j := by
  have ht (y a : Point) : Tendsto (fun B : Finset Point =>
      left p i a * ∑ v ∈ B, forkTerm p (exitNode i a) y a v) atTop
      (𝓝 (left p i a * forkSum p (exitNode i a) y a)) :=
    (fork_sum h.sub (exitNode i a) y a).hasSum.const_mul _
  apply le_of_tendsto' (tendsto_finsetSum s fun y _ =>
    (tendsto_finsetSum A fun a _ => ht y a).mul_const (R y))
  intro B
  let D := mirror (A ∪ B) (edge i)
  have ha : A ⊆ D := subset_union_left.trans subset_union_left
  have hv : B ⊆ D := subset_union_right.trans subset_union_left
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply le_trans _ ((paired_sum h.sub h.hi h.ir h.weight i s (A ∪ B)).trans
    (sharp_spending h i D))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun a => ∑ v ∈ D, endWeight p i s a v)
    ha (fun a _ _ => sum_nonneg (fun v _ => end_nn _ _ _ _ _)))
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  exact sum_le_sum_of_subset_of_nonneg hv (fun v _ _ => end_nn p i s a v)

def sharpCost (j : Fin 6) := 532/10000 / 2 * (sharpFactor j * fullCap j)

theorem sharp_missing (h : Zone p j)
    (i : Dir) (s : Finset Point) :
    (∑ y ∈ s, missing p i y * R y) ≤ sharpCost j := by
  have hh (y : Point) := (any_sum h.sub (fun C => remainder (cut i C) y) i).hasSum
  apply le_of_tendsto' (tendsto_finsetSum s fun y _ => (hh y).mul_const (R y))
  intro I
  apply (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (missing_finite h.sub h.half i y I)
    (R_nn y)).trans
  simp only [mul_assoc,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (sharp_weighted_bill h i (I.biUnion id) s)
    (div_nonneg p.property.1 (by norm_num : (0:ℝ) ≤ 2))).trans
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h.rate (by norm_num))
    (mul_nonneg (sharp_nn h) (full_nn _))

theorem sharp_shift (h : Zone p j)
    (s : Finset Point) :
    (∑ y ∈ s, missing p firstDir y * displaced firstDir y) ≤
      2*(sharpCost j + 94/10^6) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (sharp_missing h firstDir s)
    (missing_mass h.sub h.lo h.hi h.ir h.half firstDir s)) (by norm_num : (0:ℝ) ≤ 2))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun y _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (move 1 y) (missing_nn p firstDir y)]


def freeRoot (j : Fin 6) := remaining j 2 - 20*sharpCost j
def freeDir (j : Fin 6) := remaining j 3 - 2*(sharpCost j + 94/10^6)

theorem moment_allowance (h : Zone p j) (hc : priced p j) (s : Finset Point) :
    (∑ x ∈ s, |(actual h.sub 1).xi.fn x| * R x) - Finite.lowOne j 2 ≤
      (∑ x ∈ s, away p x * R x) - freeRoot j ∧
    (∑ x ∈ s, |((actual h.sub 1).directed firstDir).fn x| * displaced firstDir x)
      - Finite.lowOne j 3 ≤
      (∑ x ∈ s, future p 1 (start firstDir) x * displaced firstDir x) - freeDir j := by
  have hd := sharp_shift h s
  have he : ∑ x ∈ s, (∑ i, missing p i x) * R x ≤ 20*sharpCost j := by
    simp only [sum_mul]
    rw [sum_comm]
    apply (sum_le_sum fun i _ => sharp_missing h i s).trans
    norm_num [Dir]
  obtain ⟨_,_,h₂,h₃⟩ := overrun h.sub hc s
  simp only [rootRest,branchRest,add_mul,sum_add_distrib] at h₂ h₃
  unfold away freeRoot freeDir
  exact ⟨by linarith only [h₂,he],by linarith only [h₃,hd]⟩

end C710.NoBLE.Directed.Spatial.Cut.Strip
