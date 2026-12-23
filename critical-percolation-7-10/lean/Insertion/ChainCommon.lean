module

public import Insertion.ChainVisit
public import Insertion.ChainTwin

@[expose] public section


/-! M17–M19, 1159–1205 and 1571–1575. Sum over all new
sources in the common part. The bound retains the deleted
connection under the leading coefficient. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open Filter Topology
variable {A : Finset Point} {H : Feed} {s d c : ℝ}

theorem twinInner_sum (h : Zone p j) (a : Point) (A Z : Finset Point) :
    ∑ u ∈ A, ∑ z ∈ Z, twinInner p a u z ≤ 9/100 + closedPrice j := by
  have he (u z : Point) :
      twinInner p a u z ≤ (if u = a then puncture p (z-a)^2 else 0) + loopPrice p a u z := by
    rw [twinInner]
    split
    · exact le_add_of_nonneg_right (loop_nn _ _ _ _)
    rw [zero_add]
  apply (sum_le_sum fun u _ => sum_le_sum fun z _ => he u z).trans
  simp only [sum_add_distrib]
  apply add_le_add _ (loop_bound h A Z a)
  rw [sum_comm]
  exact (sum_le_sum fun z _ => atom_total A a (sq_nonneg (puncture p (z-a)))).trans
    (open_square h Z a)

def innerSum (p : unitInterval) (a u : Point) := ∑' z, twinInner p a u z

theorem twinInner_has (h : Zone p j) (a u : Point) : Summable (twinInner p a u) := by
  apply summable_of_sum_le (twinInner_nn _ _ _) (c:=9/100 + closedPrice j)
  intro Z
  simpa only [sum_singleton] using twinInner_sum h a {u} Z

theorem innerSum_total (h : Zone p j) (a : Point) (A : Finset Point) :
    ∑ u ∈ A, innerSum p a u ≤ 9/100 + closedPrice j :=
  le_of_tendsto' (tendsto_finsetSum A fun u _ => (twinInner_has h a u).hasSum)
    (twinInner_sum h a A)

def commonMarks (p : unitInterval) (q : Node) (a u : Point) :=
  commonWeight p q a u + restricted p q.block q.origin a * twinExtra p a u +
    reduced p 2 (a-q.origin) * X p root (u-a) + restricted p q.block q.origin a * innerSum p a u

theorem common_bill (h : Zone p j) (q : Node) (a u : Point) (Z : Finset Point) (hz : u ∉ Z) :
    ∑ z ∈ Z, pointPrice (commonLine p q a u) q.origin z ≤ commonMarks p q a u := by
  apply (sum_le_sum fun z ht => common_off p q a (u:=u) (z:=z) (fun he => hz (he ▸ ht))).trans
  simp only [sum_add_distrib,← sum_mul,← mul_sum]
  have hr := res_nn p q.block q.origin a
  have hd : 0 ≤ X p root (u-a) := measureReal_nonneg
  exact add_le_add (add_le_add (add_le_add (atom_total _ _ (mul_nonneg hr hd))
    (atom_total _ _ (mul_nonneg hr (twinExtra_nn _ _ _))))
    (mul_le_mul_of_nonneg_right (open_two h.sub Z _ _) hd))
    (mul_le_mul_of_nonneg_left ((twinInner_has h _ _).sum_le_tsum Z
      (fun _ _ => twinInner_nn _ _ _ _)) hr)

def commonBase (j : Fin 6) (s d c : ℝ) :=
  mD j*(s+c) + (mD j+Finite.lowZero j 0+9/100+closedPrice j)*d

def commonPart (p : unitInterval) (j : Fin 6) (q : Node) (a : Point) (s d c : ℝ) :=
  restricted p q.block q.origin a * commonBase j s d c + reduced p 2 (a-q.origin)*mD j*d

theorem Response.common (hh : Response p A H s d c) (h : Zone p j) {q : Node} {r : Point}
    (ho : q.old = {r}) (a : Point) :
    ∑ u ∈ A, useLine p A H q u (commonLine p q a u) ≤ commonPart p j q a s d c := by
  have hr := res_nn p q.block q.origin a
  have hb (u : Point) : useLine p A H q u (commonLine p q a u) ≤
      commonWeight p q a u * c + (commonWeight p q a u * s + commonMarks p q a u * d) :=
    hh.line h ho u (prices.common h.half q a u)
      (hh.cut (mul_nonneg hr measureReal_nonneg) (common_cap p q a u u) (common_bill h q a u))
  apply (sum_le_sum (s:=A) fun u _ => hb u).trans
  have hm : ∑ u ∈ A, X p root (u-a) ≤ mD j := full_mass h _ _
  have ht := mul_le_mul_of_nonneg_left hm hr
  have hw := mul_le_mul_of_nonneg_left (twinExtra_sum h A a) hr
  have hu := mul_le_mul_of_nonneg_left hm (reduced_nn p 2 (a-q.origin))
  have hv := mul_le_mul_of_nonneg_left (innerSum_total h a A) hr
  simp only [commonMarks,commonWeight,sum_add_distrib,← sum_mul,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_right ht hh.cp)
    (add_le_add (mul_le_mul_of_nonneg_right ht hh.sp)
      (mul_le_mul_of_nonneg_right (add_le_add (add_le_add (add_le_add ht hw) hu) hv) hh.dp))).trans_eq
    (by unfold commonPart commonBase; ring)

end C710.NoBLE.Directed.Spatial.Cut.Strip
