module

public import Insertion.BoundBudget

@[expose] public section


/-! M14–M19, 1558–1575. First transition with no previous source.
Use a finite set of visit sites and pass to the limit after the
uniform estimate. The remaining weight may depend on the new node. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open Filter Topology Witness
open scoped Classical

def visitLine (p : unitInterval) (q : Node) (a u : Point) : MarkPrice :=
  if a = q.origin then twinLine p a u else commonLine p q a u

theorem visit_price (h : Zone p j) (q : Node) (a u : Point) :
    ∃ F, prices p F (visitLine p q a u) := by
  rw [visitLine]
  split
  · exact ⟨_,prices.double h.half _ _⟩
  exact ⟨_,prices.common h.half _ _ _⟩

theorem price_nn (h : Zone p j) (q : Node) (a u z : Point) :
    0 ≤ pointPrice (visitLine p q a u) q.origin z := by
  obtain ⟨F,hF⟩ := visit_price h q a u
  exact (hit_nn _ _).trans (hF.point _ _)

theorem visit_sum (h : Zone p j) (q : Node) (a u : Point) (B : Config) (b : Point) :
    Summable fun z => pointPrice (visitLine p q a u) q.origin z * restricted p B z b := by
  apply (tau_shift h.sub b).1.of_nonneg_of_le (fun z =>
    mul_nonneg (price_nn h q a u z) (res_nn _ _ _ _))
  intro z
  refine (mul_le_of_le_one_left (res_nn _ _ _ _) (min_le_left _ _)).trans ?_
  exact (res_tau p B z b).trans (measureReal_mono fun _ hh => Reachable.symm hh)

def visitTerm (p : unitInterval) (q : Node) (a u : Point) (i : Dir) (b z : Point) :=
  pointPrice (visitLine p q a u) q.origin z *
    (if b = next i u then 0 else restricted p (q.block ∪ touch {next i u}) z b)

theorem visit_limit (h : Zone p j) {q : Node} (ho : q.old = ∅)
    (a u : Point) (i : Dir) (b : Point) :
    Summable (visitTerm p q a u i b) ∧
    upperLink p q a i u b ≤ (p:ℝ) * ∑' z, visitTerm p q a u i b z := by
  by_cases hb : b = next i u
  · have hn : ¬allowed q a u (next i u) b := fun he => he.2.1 hb
    rw [upperLink,ite_eq_right hn]
    unfold visitTerm
    simp [hb]
  have hs := visit_sum h q a u (q.block ∪ touch {next i u}) b
  unfold visitTerm
  simp only [ite_eq_right hb]
  refine ⟨hs,?_⟩
  rw [upperLink]
  split
  · apply mul_le_mul_of_nonneg_left _ p.property.1
    have he : markedCost p q a u (next i u) b =
        charged p (visitLine p q a u) q (next i u) b := by
      by_cases ha : a = q.origin <;> simp [markedCost,visitLine,ho,ha]
    rw [he,charged,ite_eq_right (show b ∉ q.old by simp [ho])]
    exact min_le_right _ _
  exact mul_nonneg p.property.1 (tsum_nonneg fun z =>
    mul_nonneg (price_nn h _ _ _ _) (res_nn _ _ _ _))

theorem first_transition (h : Zone p j) {q : Node} (ho : q.old = ∅) (a u : Point)
    (A : Finset Point) (H : Dir → Point → Point → ℝ) (hn : ∀ i b, 0 ≤ H i u b)
    (G : Point → ℝ) (hg : ∀ z, (p:ℝ)*∑ i, arrive p A H q.block u z i ≤ G z)
    {C : ℝ} (hc : ∀ Z : Finset Point,
      ∑ z ∈ Z, pointPrice (visitLine p q a u) q.origin z * G z ≤ C) :
    ∑ i, ∑ b ∈ A, upperLink p q a i u b * H i u b ≤ C := by
  apply (sum_le_sum fun i _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
    (visit_limit h ho a u i b).2 (hn i b)).trans
  have ht (i : Dir) (b : Point) : Tendsto (fun Z : Finset Point =>
      (p:ℝ) * (∑ z ∈ Z, visitTerm p q a u i b z) * H i u b) atTop
      (𝓝 ((p:ℝ) * (∑' z, visitTerm p q a u i b z) * H i u b)) :=
    (((visit_limit h ho a u i b).1.hasSum.const_mul (p:ℝ))).mul_const _
  apply le_of_tendsto' (tendsto_finsetSum univ fun i _ => tendsto_finsetSum A fun b _ => ht i b)
  intro Z
  simp only [mul_sum,sum_mul]
  rw [show (∑ i, ∑ b ∈ A, ∑ z ∈ Z, (p:ℝ) * visitTerm p q a u i b z * H i u b) =
      ∑ z ∈ Z, ∑ i, ∑ b ∈ A, (p:ℝ) * visitTerm p q a u i b z * H i u b by
    rw [sum_comm (s:=Z)]
    exact sum_congr rfl fun i _ => sum_comm]
  apply le_trans _ (hc Z)
  refine sum_le_sum fun z _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (hg z) (price_nn h _ _ _ _))
  simp only [arrive,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun b _ => ?_
  unfold visitTerm
  split <;> exact le_of_eq (by ring)

end C710.NoBLE.Directed.Spatial.Cut.Strip
