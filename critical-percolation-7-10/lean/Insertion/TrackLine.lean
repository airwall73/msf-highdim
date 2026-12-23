module

public import Insertion.TrackLimit

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Bound the whole common contribution by the mass transition and a local weighted sum. -/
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

open Filter Topology
variable {A S : Finset Point} {n : ℕ} {s d c : ℝ}
variable {H : Feed}

def lineToll (p : unitInterval) (A : Finset Point) (H : Feed) (g : Point)
    (q : Node) (r u : Point) (e : MarkPrice) (Z : Finset Point) :=
  e.plain * oldToll p A H g u r +
    ∑ z ∈ Z, pointPrice e q.origin z * toll p A H g q.block u z

theorem line_below (hn : 0 ≤ H) (h : Zone p j)
    {q : Node} {r : Point} (ho : q.old = {r}) (u : Point) {e : MarkPrice}
    {F : Witness.Family} (he : prices p F e) :
    Below (useLine p A H q u e) (fun _ Z => e.plain * previous p A H u r +
      ∑ z ∈ Z, pointPrice e q.origin z * visit p A H q.block u z) := by
  intro ε hε
  apply Eventually.of_forall
  intro _
  have ht : ∃ Z : Finset Point, useLine p A H q u e ≤ e.plain * previous p A H u r +
      (∑ z ∈ Z, pointPrice e q.origin z * visit p A H q.block u z) + ε := by
    by_contra! hh
    have hs := raw_line (A:=A) hn h ho u he
      (C:=useLine p A H q u e - e.plain * previous p A H u r - ε)
      (fun Z => by linarith only [hh Z])
    linarith only [hs,hε]
  obtain ⟨Y,hY⟩ := ht
  filter_upwards [eventually_ge_atTop Y] with Z hZ
  exact hY.trans (add_le_add (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hZ
    (fun _ _ _ => mul_nonneg ((hit_nn _ _).trans (he.point _ _)) (visit_nn hn _ _ _ _ _)))) le_rfl)

theorem Travel.line (ht : Travel p A S n s d c) (h : Zone p j) (g : Point)
    {q : Node} {r : Point} (ho : q.old = {r}) (u : Point) {e : MarkPrice}
    {F : Witness.Family} (he : prices p F e) {C : ℝ} (hc : ∀ Z : Finset Point,
      ∑ z ∈ Z, pointPrice e q.origin z * perVisit s d u z ≤ C) :
    Below (useLine p A (moved p A S n g) q u e) (fun _ Z =>
      e.plain*c + C + lineToll p A (massAtEnd p A S n) g q r u e Z) := by
  apply (line_below (moved_nn h A S n g) h ho u he).trans
  intro K Z
  have hv := mul_le_mul_of_nonneg_left (ht.old_fee h g u r) ((hit_nn _ _).trans he.1)
  have hu := sum_le_sum (s:=Z) fun z _ => mul_le_mul_of_nonneg_left
    (ht.new_fee h g q.block u z) ((hit_nn _ _).trans (he.point q.origin z))
  simp only [mul_add,sum_add_distrib] at hu hv
  unfold lineToll
  linarith only [hu,hv,hc Z]

def jointToll (p : unitInterval) (A : Finset Point) (H : Feed) (g : Point)
    (q : Node) (r a : Point) (Z : Finset Point) :=
  ∑ u ∈ A, lineToll p A H g q r u (commonLine p q a u) Z

theorem Travel.common (ht : Travel p A S n s d c) (h : Zone p j) (g : Point)
    {q : Node} {r : Point} (ho : q.old = {r}) (a : Point) :
    Below (∑ u ∈ A, useLine p A (moved p A S n g) q u (commonLine p q a u))
      (fun _ Z => commonPart p j q a s d c + jointToll p A (massAtEnd p A S n) g q r a Z) := by
  have hr := res_nn p q.block q.origin a
  have hb (u : Point) : Below (useLine p A (moved p A S n g) q u (commonLine p q a u))
      (fun _ Z => commonWeight p q a u * c + (commonWeight p q a u * s + commonMarks p q a u * d)
        + lineToll p A (massAtEnd p A S n) g q r u (commonLine p q a u) Z) :=
    ht.line h g ho u (prices.common h.half q a u)
      (ht.zero.cut (mul_nonneg hr measureReal_nonneg) (common_cap p q a u u) (common_bill h q a u))
  apply (Below.sum (t:=A) fun u _ => hb u).trans
  intro K Z
  rw [sum_add_distrib]
  refine add_le_add ?_ le_rfl
  have hm : ∑ u ∈ A, X p root (u-a) ≤ mD j := full_mass h _ _
  have hx := mul_le_mul_of_nonneg_left hm hr
  have hw := mul_le_mul_of_nonneg_left (twinExtra_sum h A a) hr
  have hu := mul_le_mul_of_nonneg_left hm (reduced_nn p 2 (a-q.origin))
  have hv := mul_le_mul_of_nonneg_left (innerSum_total h a A) hr
  simp only [commonMarks,commonWeight,sum_add_distrib,← sum_mul,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_right hx ht.zero.cp)
    (add_le_add (mul_le_mul_of_nonneg_right hx ht.zero.sp)
      (mul_le_mul_of_nonneg_right (add_le_add (add_le_add (add_le_add hx hw) hu) hv) ht.zero.dp))).trans_eq
    (by unfold commonPart commonBase; ring)

end C710.NoBLE.Directed.Spatial.Cut.Strip
