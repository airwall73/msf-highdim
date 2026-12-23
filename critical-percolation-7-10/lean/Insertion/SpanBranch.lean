module

public import Insertion.SpanTip

@[expose] public section


/-! M15–M16 (1569). Put the four directed visit cases back
together, keeping the coefficient of the detour explicit. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def portion (p : unitInterval) (j : Fin 6) (u z : Point) :=
  (if z = u then X p root (u-east) * service p j (u-east) 0 else 0) +
  (if z = east then nonTip p u * service p j 0 (u-east) else 0) +
  (if z = 0 then X p root (u-east) * scatter j u 0 else 0) +
  interior p u z * quoteAt p j east u z

theorem portion_nn (h : Zone p j) (ha : avgBound p j) (u z : Point) :
    (if z = u then X p root (u-east) * service p j (u-east) 0 else 0) ≤ portion p j u z := by
  have hd : 0 ≤ X p root (u-east) := measureReal_nonneg
  unfold portion
  apply le_add_of_le_of_nonneg _ (mul_nonneg (interior_nn _ _ _) (quote_nn h _ _ _))
  apply le_add_of_le_of_nonneg
  · apply le_add_of_nonneg_right
    split
    · exact mul_nonneg (nonTip_nn _ _) (service_nn h _ _)
    exact le_rfl
  split
  · exact mul_nonneg hd (scatter_nn h ha _ _)
  exact le_rfl

theorem branch_point (h : Zone p j) (ha : avgBound p j) (u z : Point) :
    firstMark p u z * quoteAt p j east u z ≤
      u0 p * portion p j u z + bondPair p z * (X p root (u-east) * scatter j u z) := by
  have hn : 0 ≤ u0 p := measureReal_nonneg
  have hd : 0 ≤ X p root (u-east) := measureReal_nonneg
  have ht := quote_nn h east u z
  by_cases hu : z = u
  · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (bond_nn p z)
      (mul_nonneg hd (scatter_nn h ha u z))))
    apply le_trans _ (mul_le_mul_of_nonneg_left (portion_nn h ha u z) hn)
    apply (mul_le_mul_of_nonneg_right (mark_cap h u z) ht).trans_eq
    rw [ite_eq_left hu,quoteAt,hu,sub_self,mul_assoc]
  have hs := scatter_le h ha hu
  have h₀ : (if z = 0 then u0 p * X p root (u-east) else 0) * quoteAt p j east u z ≤
      u0 p * (if z = 0 then X p root (u-east) * scatter j u 0 else 0) := by
    split
    · subst z
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hd) hn
    simp
  have h₁ : (if z = east then u0 p * nonTip p u else 0) * quoteAt p j east u z =
      u0 p * (if z = east then nonTip p u * service p j 0 (u-east) else 0) := by
    split
    · subst z
      rw [quoteAt,sub_self,mul_assoc]
    simp
  apply (mul_le_mul_of_nonneg_right (mark_other h hu) ht).trans
  rw [portion,ite_eq_right hu,zero_add]
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left hs (mul_nonneg (bond_nn p z) hd)]

theorem portion_sum (h : Zone p j) (ha : avgBound p j) (A Z : Finset Point) :
    ∑ u ∈ A, ∑ z ∈ Z, portion p j u z ≤
      returnRate j (mD j) + initialRate j + shiftedRate j 1 1 + loopRate j + coincidentRate j := by
  have hd (u) : 0 ≤ X p root (u-east) := measureReal_nonneg
  simp only [portion,sum_add_distrib]
  rw [add_assoc (_+_+_) (loopRate j)]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (interior_service h ha A Z)
  · apply le_trans _ (return_sum h A east (full_mass h A east))
    exact sum_le_sum fun u _ => atom_total Z u (mul_nonneg (hd u) (service_nn h _ _))
  · apply le_trans _ (nonTip_service h ha A)
    exact sum_le_sum fun u _ => atom_total Z east (mul_nonneg (nonTip_nn _ _) (service_nn h _ _))
  apply le_trans _ (scatter_zero h ha A)
  exact sum_le_sum fun u _ => atom_total Z 0 (mul_nonneg (hd u) (scatter_nn h ha _ _))

theorem branch_service (h : Zone p j) (hw : pinned p j) (ha : avgBound p j) (A Z : Finset Point) :
    ∑ u ∈ A, ∑ z ∈ Z, firstMark p u z * quoteAt p j east u z ≤ freeDir j := by
  apply (sum_le_sum (s:=A) fun u _ => sum_le_sum (s:=Z) fun z _ => branch_point h ha u z).trans
  simp only [sum_add_distrib,← mul_sum]
  have hn (u z) : 0 ≤ portion p j u z := by
    apply le_trans _ (portion_nn h ha u z)
    split
    · exact mul_nonneg measureReal_nonneg (service_nn h _ _)
    exact le_rfl
  apply le_trans _ (branch_trace_arithmetic j)
  apply add_le_add _ (by simpa only [← mul_sum] using scatter_bond h hw ha A Z)
  exact mul_le_mul (h.detour.trans (global_prices j).2.1) (portion_sum h ha A Z)
    (sum_nonneg fun u _ => sum_nonneg fun z _ => hn _ _) (by norm_num)

end C710.NoBLE.Directed.Spatial.Cut.Strip
