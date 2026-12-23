module

public import Insertion.ChainEntry

@[expose] public section


/-! M17–M19 (1571–1575). Integrate the price of a new mark
over the initial deleted-bond line and the following double event. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
variable {d k l : ℝ}

def insideBill (d k l : ℝ) := (9/100 + 81/1000) * d + 14/100 * k + 13/100 * l
def bondBill (d k : ℝ) := 13/1000 * d + 48/1000 * k

theorem Quote.interior (q : Quote p d k l) (h : Zone p j) (A Z : Finset Point) :
    ∑ u ∈ A, ∑ z ∈ Z, interior p u z * q.atSite east u z ≤ insideBill d k l := by
  have ht (u z : Point) :
      Strip.interior p u z * q.atSite east u z ≤ (if u = east then
        puncture p (z-east)^2 * (d + R (z-east)*k) else 0) +
        loopPrice p east u z * q.atSite east u z := by
    rw [Strip.interior]
    split
    · exact (mul_le_mul_of_nonneg_left (q.cap _ _ _) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg (loop_nn _ _ _ _) (q.nn _ _ _)))
    rw [zero_add]
  apply (sum_le_sum (s:=A) fun u _ => sum_le_sum (s:=Z) fun z _ => ht u z).trans
  simp only [sum_add_distrib]
  rw [sum_comm (s:=A) (t:=Z) (f:=fun u z =>
    if u = east then puncture p (z-east)^2 * (d + R (z-east)*k) else 0)]
  have hi : ∑ z ∈ Z, puncture p (z-east)^2 * (d + R (z-east)*k) ≤ 9/100*d + 14/100*k := by
    simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (open_square h _ _) q.fee)
      (mul_le_mul_of_nonneg_right ((weighted_open_square h _ _).trans (quote_prices j).2.2.1) q.k_nn)
  apply (add_le_add ((sum_le_sum (s:=Z) fun z _ => atom_total A east
    (mul_nonneg (sq_nonneg _) (add_nonneg q.fee (mul_nonneg (R_nn _) q.k_nn)))).trans hi)
    (q.loop h _ _ _)).trans_eq
  unfold insideBill
  ring

theorem Quote.bond (q : Quote p d k l) (h : Zone p j) (hw : pinned p j) (Z : Finset Point)
    (u : Point) :
    ∑ z ∈ Z, bondPair p z * q.atSite east u z ≤ bondBill d k := by
  apply (sum_le_sum (s:=Z) fun z _ => mul_le_mul_of_nonneg_left (q.cap east u z) (bond_nn p z)).trans
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (bond_total h hw Z) q.fee)
    (mul_le_mul_of_nonneg_right ((bond_trace h hw Z).trans (quote_prices j).2.2.2) q.k_nn)

theorem Quote.deleted (q : Quote p d k l) (h : Zone p j) (hw : pinned p j)
    (Z : Finset Point) (u : Point) :
    ∑ z ∈ Z, firstMark p u z * q.atSite east u z ≤
      u0 p * (X p root (u-east)*q.atSite east u u + X p root (u-east)*(d+k) +
        nonTip p u * d + ∑ z ∈ Z, Strip.interior p u z * q.atSite east u z) +
        X p root (u-east)*bondBill d k := by
  have hn : 0 ≤ u0 p := measureReal_nonneg
  have hm : 0 ≤ X p root (u-east) := measureReal_nonneg
  have ht : 0 ≤ nonTip p u := by rw [nonTip]; split; exact le_rfl; exact hm
  have hu (z : Point) : firstMark p u z ≤
      (if z = u then u0 p * X p root (u-east) else 0) +
      (if z = 0 then u0 p * X p root (u-east) else 0) +
      (if z = east then u0 p * nonTip p u else 0) +
      X p root (u-east) * bondPair p z + u0 p * Strip.interior p u z := by
    by_cases he : z = u
    · rw [ite_eq_left he]
      apply (mark_cap h _ _).trans
      exact (((le_add_of_nonneg_right (ite_nonneg (mul_nonneg hn hm) le_rfl)).trans
        (le_add_of_nonneg_right (ite_nonneg (mul_nonneg hn ht) le_rfl))).trans
        (le_add_of_nonneg_right (mul_nonneg hm (bond_nn _ _)))).trans
        (le_add_of_nonneg_right (mul_nonneg hn (interior_nn _ _ _)))
    rw [ite_eq_right he,zero_add,mul_comm (X _ _ _) (bondPair _ _)]
    exact mark_other h he
  apply (sum_le_sum (s:=Z) fun z _ => mul_le_mul_of_nonneg_right (hu z) (q.nn _ _ _)).trans
  simp only [add_mul,sum_add_distrib]
  have h₁ := q.atom Z east u u (mul_nonneg hn hm)
  have h₂ := q.atom Z east u 0 (mul_nonneg hn hm)
  have h₃ := q.atom Z east u east (mul_nonneg hn ht)
  rw [q.anchor] at h₃
  have hh := q.cap east u 0
  rw [zero_sub,R_neg,show R east = 1 from Plaquette.unit_sq _,one_mul] at hh
  have h₄ := mul_le_mul_of_nonneg_left (q.bond h hw Z u) hm
  simp only [mul_assoc (X p root (u-east)),mul_assoc (u0 p) (Strip.interior p u _),← mul_sum]
  linarith only [h₁,h₂.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hn hm)),h₃,h₄]

end C710.NoBLE.Directed.Spatial.Cut.Strip
