module

public import Insertion.CostFold

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Reindex both kinds of mark, keeping the common term separate from the erased split sum. -/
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

variable {A : Finset Point} {H : Feed} {k l : ℝ} (q : SpreadCost p A H k l)

theorem lineToll_nonneg (hn : 0 ≤ H) {o : Node} {e : MarkPrice} {m : ℝ} {f : Test}
    (he : PriceCap e m f) (g r u : Point) (Z : Finset Point) :
    0 ≤ lineToll p A H g o r u e Z :=
  add_nonneg (mul_nonneg he.pn (mul_nonneg (shiftFee_nn _ _ _) (old_positive p hn _ _ _)))
    (sum_nonneg fun z _ => mul_nonneg (le_min zero_le_one (ite_nonneg he.pn (he.mn z)))
      (mul_nonneg (shiftFee_nn _ _ _) (visit_nn hn _ _ _ _ _)))

theorem impulse_nonneg (h : Zone p j) (hn : 0 ≤ H) (A : Finset Point) (g : Point)
    (K Z : Finset Point) : 0 ≤ impulse p A H g K Z := by
  intro i r a
  rw [impulse]
  split
  · exact le_rfl
  refine add_nonneg (sum_nonneg fun u _ =>
    lineToll_nonneg hn (common_frame h _ _ _) _ _ _ _) (div_nonneg
      (sum_nonneg fun t _ => sum_nonneg fun u _ => ?_) (by norm_num))
  rw [forkToll]
  split
  · exact lineToll_nonneg hn (split_frame _ _ _ _ _) _ _ _ _
  exact le_rfl

theorem frame_placed (h : Zone p j) (hn : 0 ≤ H) (i : Dir) (r w g : Point)
    (K Z D : Finset Point) {a : Point} (ha : a ∈ D) :
    T p (a-w)*impulse p A H g K Z i r a ≤
      ∑ b ∈ differences (K ∪ D) D, ∑ c ∈ differences A D,
        fullCostRow q w (next i r) g a b c (differences Z D) := by
  let o := incoming i r
  let F := fun b c => fullCostRow q w o.origin g a b c (differences Z D)
  let M := fun b => ∑ c ∈ differences A D, F b c
  have hf (b c) : 0 ≤ F b c := fullCostRow_nn _ _ _ _ _ _ _ _
  have hm (b) : 0 ≤ M b := sum_nonneg fun _ _ => hf _ _
  rw [impulse]
  split
  · rw [mul_zero]
    exact sum_nonneg fun b _ => hm b
  have hc : T p (a-w)*jointToll p A H g o r a Z ≤ M (a-a) := by
    rw [jointToll,mul_sum]
    refine sum_difference A ha (hf (a-a)) ?_
    exact fun u => frame_cost q hn (common_frame h o a u) w g r Z D ha
  have hb (t : Point) : T p (a-w)*(∑ u ∈ A, forkToll p A H g o r a u t Z)/2 ≤ M (t-a) := by
    rw [mul_sum]
    apply le_trans _ (show M (t-a) * 2 / 2 ≤ M (t-a) by linarith)
    refine div_le_div_of_nonneg_right (le_trans ?_ (show M (t-a) ≤ M (t-a) * 2 by
      linarith only [hm (t-a)])) (by norm_num)
    apply sum_difference A ha (hf (t-a))
    intro u
    rw [forkToll]
    split
    · exact frame_cost q hn (split_frame p o a t u) w g r Z D ha
    rw [mul_zero]
    exact hf _ _
  rw [mul_add,← mul_div_assoc,branchToll,mul_sum,sum_div]
  apply (add_le_add hc (sum_le_sum (s:=K.erase a) fun t _ => hb t)).trans
  rw [← sum_insert (notMem_erase a K) (f:=fun t => M (t-a))]
  refine le_trans ?_ (sum_difference (K ∪ D) ha (F:=fun t => M (t-a)) hm (fun _ => le_rfl))
  exact sum_le_sum_of_subset_of_nonneg
    (Finset.insert_subset (mem_union_right K ha) (Subset.trans (erase_subset a K) subset_union_left))
    (fun t _ _ => hm _)

end C710.NoBLE.Directed.Spatial.Cut.Strip
