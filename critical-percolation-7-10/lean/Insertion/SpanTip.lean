module

public import Insertion.SpanShift

@[expose] public section


/-! M15–M16 (1569). Account for the returns on the marked
double line at a coincident source. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

theorem nonTip_nn (p : unitInterval) (u : Point) : 0 ≤ nonTip p u := by
  rw [nonTip]
  split
  · exact le_rfl
  exact measureReal_nonneg

theorem nonTip_service (h : Zone p j) (ha : avgBound p j) (A : Finset Point) :
    ∑ u ∈ A, nonTip p u * service p j 0 (u-east) ≤ initialRate j := by
  have ht : ∑ u ∈ A, nonTip p u * service p j 0 (u-east) =
      ∑ u ∈ A.erase east, nonTip p u * service p j 0 (u-east) := by
    by_cases he : east ∈ A
    · rw [← sum_erase_add _ _ he]
      simp [nonTip]
    rw [erase_eq_of_notMem he]
  rw [ht]
  apply le_trans _ (initial_sum h ha (notMem_erase east A))
  exact sum_le_sum fun u hu => by rw [nonTip,ite_eq_right (mem_erase.mp hu).1]

theorem coincident_service (h : Zone p j) (ha : avgBound p j) (Z : Finset Point) :
    ∑ z ∈ Z, interior p east z * quoteAt p j east east z ≤ coincidentRate j := by
  have ht (z) : interior p east z * quoteAt p j east east z ≤
      puncture p (z-east)^2 * offBase j +
        (2*(puncture p (z-east)^2 * R (z-east)) + puncture p (z-east)^2)*offMove j := by
    by_cases he : z = east
    · simp [interior,he,puncture]
    rw [interior,ite_eq_left rfl]
    apply (mul_le_mul_of_nonneg_left (scatter_le h ha he) (sq_nonneg _)).trans_eq
    rw [scatter,sub_self,R_zero]
    ring
  apply (sum_le_sum fun z _ => ht z).trans
  simp only [sum_add_distrib,← sum_mul,← mul_sum]
  have hb := open_square h Z east
  exact add_le_add (mul_le_mul_of_nonneg_right hb (offBase_nn h ha))
    (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (weighted_open_square h Z east) (by norm_num : (0:ℝ) ≤ 2)) hb)
      (offMove_nn h ha))

theorem interior_service (h : Zone p j) (ha : avgBound p j) (A Z : Finset Point) :
    ∑ u ∈ A, ∑ z ∈ Z, interior p u z * quoteAt p j east u z ≤ loopRate j + coincidentRate j := by
  have ht (u : Point) :
      ∑ z ∈ Z, interior p u z * quoteAt p j east u z ≤
        (∑ z ∈ Z, loopPrice p east u z * service p j (z-east) (u-z)) +
        (if u = east then ∑ z ∈ Z, interior p east z * quoteAt p j east east z else 0) := by
    by_cases he : u = east
    · rw [ite_eq_left he,he]
      exact le_add_of_nonneg_left (sum_nonneg fun z _ => mul_nonneg (loop_nn _ _ _ _) (service_nn h _ _))
    simp only [ite_eq_right he,add_zero,interior,quoteAt,le_rfl]
  apply (sum_le_sum fun u _ => ht u).trans
  rw [sum_add_distrib]
  exact add_le_add (loop_service h ha _ _ _) ((atom_total A east (sum_nonneg (s:=Z)
    fun z _ => mul_nonneg (interior_nn p east z) (quote_nn h east east z))).trans
    (coincident_service h ha Z))

end C710.NoBLE.Directed.Spatial.Cut.Strip
