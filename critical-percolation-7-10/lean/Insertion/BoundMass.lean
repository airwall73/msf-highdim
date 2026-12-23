module

public import Insertion.BoundBatch

@[expose] public section


/-! M14, paper lines 1558–1569. Numerical domination of both
first-order mass remainders by their exact rational reserves. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

set_option maxHeartbeats 2200000 in
theorem root_reserve (j : Fin 6) :
    9/1000 * sameFee + (9/1000 + closedPrice j) * otherFee ≤ reserve j 0 := by
  fin_cases j <;> norm_num [reserve,remaining,amount,coreMass,sameFee,otherFee,closedPrice,
    tripleRise,d,L,alpha,Numeric.endpoint,pTwo,width,Finite.lowOne,Finite.lowZero,
    Finite.diagramBudget,Finite.values,Finite.units,Finite.scale]

theorem root_total (h : Zone p j) (A Z : Finset Point) :
    ∑ u ∈ A.erase 0, ∑ z ∈ Z,
      pointPrice (visitLine p root 0 u) root.origin z * fee u z ≤ reserve j 0 := by
  apply (sum_le_sum fun u hu => root_price p (mem_erase.mp hu).1 Z).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul,sum_add_distrib]
  have hm := (double_mass h (notMem_erase 0 A)).trans (global_prices j).1
  exact (add_le_add (mul_le_mul_of_nonneg_right hm (by norm_num [sameFee] : 0 ≤ sameFee))
    (mul_le_mul_of_nonneg_right (add_le_add hm (loop_bound h _ _ _))
      (by norm_num [otherFee] : 0 ≤ otherFee))).trans (root_reserve j)

theorem branch_total (h : Zone p j) (hw : pinned p j) (A Z : Finset Point) :
    ∑ u ∈ A, ∑ z ∈ Z, firstMark p u z * fee u z ≤ reserve j 1 := by
  apply (sum_le_sum fun u _ => directed_price h hw u Z).trans
  simp only [directedBill,sum_add_distrib,← sum_mul,← mul_sum]
  have hn : 0 ≤ u0 p := measureReal_nonneg
  have hu := h.detour.trans (global_prices j).2.1
  have ht := (full_mass h A east).trans (add_le_add (le_refl 1) (global_prices j).1)
  have he := mul_le_mul_of_nonneg_left ht hn
  have ha := mul_le_mul_of_nonneg_left (add_le_add (nonTip_sum h A) (interior_sum h A Z)) hn
  have hb := mul_le_mul_of_nonneg_left ht (add_nonneg hn (by norm_num : (0:ℝ) ≤ 13/1000))
  unfold sameFee otherFee
  linarith only [he,ha,hb,hu,(reserve_minima j).2.1]

theorem root_product_mass (h : Zone p j) (A s : Finset Point) :
    ∑ y ∈ s, awayProducts p A y ≤ reserve j 0 := by
  apply le_trans _ (batch_transition h (q:=root) rfl 0 A (A.erase 0) (ends p s)
    (ends_nn p s) fee fee_nn (terminal_budget h A s root.block) (root_total h A))
  unfold awayProducts
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  have ht (f : Point → ℝ) (hf : f 0 = 0) : ∑ u ∈ A, f u = ∑ u ∈ A.erase 0, f u := by
    by_cases h₀ : 0 ∈ A
    · rw [← sum_erase_add _ _ h₀,hf,add_zero]
    rw [erase_eq_of_notMem h₀]
  rw [ht _ (by simp)]
  refine sum_le_sum fun u hu => ?_
  simp only [ite_eq_right (mem_erase.mp hu).1]
  rw [sum_comm]
  exact sum_le_sum fun b _ => by rw [← mul_sum]; exact le_rfl

theorem branch_product_mass (h : Zone p j) (hw : pinned p j) (A s : Finset Point) :
    ∑ y ∈ s, products p A 1 (start firstDir) east y ≤ reserve j 1 := by
  apply le_trans _ (batch_transition h (q:=start firstDir) rfl east A A (ends p s)
    (ends_nn p s) fee fee_nn (terminal_budget h A s bondBlock) (branch_total h hw A))
  simp only [products]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun b _ => by rw [← mul_sum]; exact le_rfl

end C710.NoBLE.Directed.Spatial.Cut.Strip
