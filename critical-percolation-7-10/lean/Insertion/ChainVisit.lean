module

public import Insertion.ChainReturn

@[expose] public section


/-! M17–M19, 1175–1205 and 1571–1575. Sum a charged line
over all directions and marks before moving to the next insertion. -/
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

theorem Response.via (hh : Response p A H s d c) (h : Zone p j)
    (q : Node) (u : Point) {e : MarkPrice} {F : Witness.Family} (he : prices p F e)
    {C : ℝ} (hc : ∀ Z : Finset Point,
      ∑ z ∈ Z, pointPrice e q.origin z * perVisit s d u z ≤ C) :
    ∑ i, ∑ b ∈ A, (p:ℝ) * (∑' z, viaPoint p q u e i b z) * H i u b ≤ C := by
  have ht (i : Dir) (b : Point) : Tendsto (fun Z : Finset Point =>
      (p:ℝ)*(∑ z ∈ Z, viaPoint p q u e i b z)*H i u b) atTop
      (𝓝 ((p:ℝ)*(∑' z, viaPoint p q u e i b z)*H i u b)) :=
    ((via_sum h q u he i b).hasSum.const_mul _).mul_const _
  apply le_of_tendsto' (tendsto_finsetSum univ fun i _ => tendsto_finsetSum A fun b _ => ht i b)
  intro Z
  simp only [mul_sum,sum_mul]
  rw [show (∑ i, ∑ b ∈ A, ∑ z ∈ Z, (p:ℝ) * viaPoint p q u e i b z * H i u b) =
      ∑ z ∈ Z, ∑ i, ∑ b ∈ A, (p:ℝ) * viaPoint p q u e i b z * H i u b by
    rw [sum_comm (s:=Z)]
    exact sum_congr rfl fun i _ => sum_comm]
  apply le_trans _ (hc Z)
  refine sum_le_sum fun z _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (hh.visit q.block u z)
    ((hit_nn _ _).trans (he.point _ _)))
  simp only [arrive,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun b _ => ?_
  unfold viaPoint
  split <;> exact le_of_eq (by ring)

theorem Response.line (hh : Response p A H s d c) (h : Zone p j)
    {q : Node} {r : Point} (ho : q.old = {r}) (u : Point) {e : MarkPrice}
    {F : Witness.Family} (he : prices p F e) {C : ℝ} (hc : ∀ Z : Finset Point,
      ∑ z ∈ Z, pointPrice e q.origin z * perVisit s d u z ≤ C) :
    useLine p A H q u e ≤ e.plain*c + C := by
  have hp : 0 ≤ e.plain := (hit_nn _ _).trans he.1
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (hh.old u r) hp) (hh.via h q u he hc))
  simp only [useLine,previous,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun b _ => ?_
  have hv : 0 ≤ (p:ℝ) * (∑' z, viaPoint p q u e i b z) * H i u b := by
    refine mul_nonneg (mul_nonneg p.property.1 (tsum_nonneg fun z => ?_)) (hh.nn _ _ _)
    refine mul_nonneg ((hit_nn _ _).trans (he.point _ _)) ?_
    split
    · exact le_rfl
    exact res_nn _ _ _ _
  by_cases hb : b = next i u
  · rw [ite_eq_left hb,ite_eq_right (show ¬(b = r ∧ b ≠ next i u) from fun ht => ht.2 hb),
      mul_zero,mul_zero,zero_add]
    exact hv
  rw [ite_eq_right hb] 
  by_cases hr : b = r
  · rw [ite_eq_left (And.intro hr hb),charged,ite_eq_left (show b ∈ q.old by simpa [ho] using hr)]
    exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right hv)
  rw [ite_eq_right (show ¬(b = r ∧ b ≠ next i u) from fun he => hr he.1),mul_zero,mul_zero,zero_add]
  apply mul_le_mul_of_nonneg_right _ (hh.nn _ _ _)
  apply mul_le_mul_of_nonneg_left _ p.property.1
  rw [charged,ite_eq_right (show b ∉ q.old by simpa [ho] using hr)]
  simp only [viaPoint,ite_eq_right hb]
  exact min_le_right _ _

theorem Response.cut (hh : Response p A H s d c) {f : Point → ℝ} {u : Point}
    {a b : ℝ} (ha : 0 ≤ a) (hu : f u ≤ a)
    (hb : ∀ Z : Finset Point, u ∉ Z → ∑ z ∈ Z, f z ≤ b) (Z : Finset Point) :
    ∑ z ∈ Z, f z * perVisit s d u z ≤ a*s + b*d := by
  have ht (t : Finset Point) (h : u ∉ t) : ∑ z ∈ t, f z * perVisit s d u z ≤ b*d := by
    have he (z) (hz : z ∈ t) : perVisit s d u z = d :=
      ite_eq_right (show z ≠ u from fun hh => h (hh ▸ hz))
    rw [sum_congr rfl (g:=fun z => f z * d) (fun z hz => by rw [he z hz]),← sum_mul]
    exact mul_le_mul_of_nonneg_right (hb t h) hh.dp
  by_cases hz : u ∈ Z
  · rw [← sum_erase_add _ _ hz,add_comm,perVisit,ite_eq_left rfl]
    exact add_le_add (mul_le_mul_of_nonneg_right hu hh.sp) (ht _ (notMem_erase _ _))
  exact (ht _ hz).trans (le_add_of_nonneg_left (mul_nonneg ha hh.sp))

end C710.NoBLE.Directed.Spatial.Cut.Strip
