module

public import Insertion.SpanRoot
public import Insertion.SpanBond

@[expose] public section


/-! M15–M16 (1569). Sum the directed contribution of an
attachment at the initial endpoint or on the bond-deleted line. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def scatter (j : Fin 6) (u z : Point) :=
  offBase j + offMove j * (2*R (z-east)+(R (u-east)+1))

theorem scatter_nn (h : Zone p j) (ha : avgBound p j) (u z : Point) : 0 ≤ scatter j u z :=
  add_nonneg (offBase_nn h ha) (mul_nonneg (offMove_nn h ha) (add_nonneg
    (mul_nonneg (by norm_num) (R_nn _)) (add_nonneg (R_nn _) zero_le_one)))

theorem scatter_le (h : Zone p j) (ha : avgBound p j) {u z : Point} (he : z ≠ u) :
    quoteAt p j east u z ≤ scatter j u z := by
  rw [quoteAt,show u-z=(u-east)-(z-east) by abel]
  exact service_other h ha (fun ht => he (sub_left_inj.mp ht.symm))

theorem scatter_total (h : Zone p j) (ha : avgBound p j) (A : Finset Point) (z : Point) :
    ∑ u ∈ A, X p root (u-east) * scatter j u z ≤ shiftedRate j 1 (R (z-east)) := by
  have ht (u) : X p root (u-east) * scatter j u z =
      X p root (u-east) * offBase j +
      (2*R (z-east)*X p root (u-east) + (X p root (u-east)*R (u-east) +
        X p root (u-east)))*offMove j := by unfold scatter; ring
  have hm : ∑ u ∈ A, X p root (u-east) ≤ mD j := full_mass h A east
  simp only [ht,sum_add_distrib,← sum_mul,← mul_sum]
  have hu := mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (R_nn (z-east))))
    (add_le_add (moment_at h A east) hm)) (offMove_nn h ha)
  unfold shiftedRate
  linarith only [hu,mul_le_mul_of_nonneg_right hm (offBase_nn h ha)]

theorem scatter_zero (h : Zone p j) (ha : avgBound p j) (A : Finset Point) :
    ∑ u ∈ A, X p root (u-east) * scatter j u 0 ≤ shiftedRate j 1 1 := by
  have ht := scatter_total h ha A 0
  rwa [zero_sub,R_neg,show R east = 1 from Plaquette.unit_sq _] at ht

theorem scatter_bond (h : Zone p j) (hw : pinned p j) (ha : avgBound p j) (A Z : Finset Point) :
    ∑ u ∈ A, ∑ z ∈ Z, bondPair p z * (X p root (u-east)*scatter j u z) ≤
      shiftedRate j (13/1000) (bondTraceRate j) := by
  rw [sum_comm]
  have hv (z) : bondPair p z * shiftedRate j 1 (R (z-east)) =
      bondPair p z * (mD j * offBase j + (tD j + mD j) * offMove j) +
      2 * (bondPair p z * R (z-east)) * mD j * offMove j := by unfold shiftedRate; ring
  simp only [← mul_sum]
  apply (sum_le_sum fun z _ =>
    (mul_le_mul_of_nonneg_left (scatter_total h ha A z) (bond_nn p z)).trans_eq (hv z)).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (bond_total h hw Z) (add_nonneg
    (mul_nonneg (mD_nn j) (offBase_nn h ha))
    (mul_nonneg (add_nonneg (tD_nn j) (mD_nn j)) (offMove_nn h ha))))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bond_trace h hw Z) (by norm_num : (0:ℝ) ≤ 2)) (mD_nn _))
        (offMove_nn h ha))

end C710.NoBLE.Directed.Spatial.Cut.Strip
