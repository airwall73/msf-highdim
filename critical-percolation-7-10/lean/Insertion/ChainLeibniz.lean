module

public import Insertion.ChainVisit

@[expose] public section


/-! M17–M19, 1159–1205. On a set of sites disjoint from the
endpoints, one extra mark splits exactly one of the four legs.
A common upper bound for the marked sum works on every finite subset. -/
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

structure LineLimit (e : MarkPrice) (Z : Finset Point) (m w : ℝ) : Prop where
  nonneg : 0 ≤ e.plain
  m_le : e.plain ≤ m
  mark_nn : ∀ z, 0 ≤ e.marked z
  w_le : ∑ z ∈ Z, e.marked z ≤ w

theorem LineLimit.multiply {e f : MarkPrice} {Z : Finset Point} {m n w v : ℝ}
    (he : LineLimit e Z m w) (hf : LineLimit f Z n v) :
    LineLimit (combine e f) Z (m*n) (w*n + m*v) := by
  have hm := he.nonneg.trans he.m_le
  exact ⟨mul_nonneg he.nonneg hf.nonneg,mul_le_mul he.m_le hf.m_le hf.nonneg hm,
    fun z => le_min (mul_nonneg he.nonneg hf.nonneg) (add_nonneg
      (mul_nonneg (he.mark_nn z) hf.nonneg) (mul_nonneg he.nonneg (hf.mark_nn z))),by
      apply (sum_le_sum (s:=Z) fun z _ => (show (combine e f).marked z ≤
        e.marked z*f.plain + e.plain*f.marked z from min_le_right _ _)).trans
      rw [sum_add_distrib,← sum_mul,← mul_sum]
      exact add_le_add (mul_le_mul he.w_le hf.m_le hf.nonneg
        ((sum_nonneg fun z _ => he.mark_nn z).trans he.w_le))
        (mul_le_mul he.m_le hf.w_le (sum_nonneg fun z _ => hf.mark_nn z) hm)⟩

theorem split_limit (h : Zone p j) (B : Config) {x y : Point} {Z : Finset Point}
    (hx : x ∉ Z) (hy : y ∉ Z) {m : ℝ} (hm : restricted p B x y ≤ m) :
    LineLimit (singleLine p B x y) Z m (reduced p 2 (y-x)) := by
  refine ⟨res_nn _ _ _ _,hm,fun z => mul_nonneg (res_nn _ _ _ _) (res_nn _ _ _ _),?_⟩
  apply le_trans _ (open_two h.sub Z x y)
  exact sum_le_sum fun z hz => mul_le_mul
    (restrict_open p B (show x ≠ z from fun he => hx (he.symm ▸ hz)))
    (restrict_open p B (show z ≠ y from fun he => hy (he ▸ hz)))
    (res_nn _ _ _ _) (puncture_nn _ _)

def openLine (p : unitInterval) (x y : Point) := puncture p (y-x)
def twiceLine (p : unitInterval) (x y : Point) := reduced p 2 (y-x)

def forkMass (p : unitInterval) (x a t u : Point) :=
  T p (t-x) * (openLine p t a * openLine p a u * openLine p t u)

def forkMarks (p : unitInterval) (x a t u : Point) :=
  twiceLine p x t * (openLine p t a * openLine p a u * openLine p t u) +
    T p (t-x) * ((twiceLine p t a * openLine p a u +
      openLine p t a * twiceLine p a u) * openLine p t u +
        openLine p t a * openLine p a u * twiceLine p t u)

theorem fork_limit (h : Zone p j) (q : Node) {u a t : Point}
    (ht : u ≠ a ∧ t ≠ a ∧ t ≠ u) {Z : Finset Point} (hx : q.origin ∉ Z)
    (ha : a ∉ Z) (hv : t ∉ Z) (hu : u ∉ Z) :
    LineLimit (splitLine p q u a t) Z (forkMass p q.origin a t u)
      (forkMarks p q.origin a t u) :=
  (split_limit h q.block hx hv ((res_tau _ _ _ _).trans_eq (Lace.translate nn p _ _))).multiply
    (((split_limit h q.block hv ha (restrict_open _ _ ht.2.1)).multiply
      (split_limit h q.block ha hu (restrict_open _ _ ht.1.symm))).multiply
      (split_limit h q.block hv hu (restrict_open _ _ ht.2.2)))

theorem mark_erase {Z : Finset Point} {f : Point → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ x, f x ≤ m) (x : Point) :
    ∑ z ∈ Z, f z ≤ m + ∑ z ∈ Z.erase x, f z := by
  by_cases he : x ∈ Z
  · rw [← sum_erase_add _ _ he,add_comm]
    exact add_le_add (hf _) le_rfl
  rw [erase_eq_of_notMem he]
  exact le_add_of_nonneg_left hm

theorem fork_off (h : Zone p j) (q : Node) {u a t : Point}
    (ht : u ≠ a ∧ t ≠ a ∧ t ≠ u) (Z : Finset Point) (hu : u ∉ Z) :
    ∑ z ∈ Z, pointPrice (splitLine p q u a t) q.origin z ≤
      3*forkMass p q.origin a t u + forkMarks p q.origin a t u := by
  let D := ((Z.erase q.origin).erase t).erase a
  have hx : q.origin ∉ D := by simp [D]
  have hl := fork_limit h q ht hx (notMem_erase _ _) (by simp [D]) (by simp [D,hu])
  have he (z) : pointPrice (splitLine p q u a t) q.origin z ≤ forkMass p q.origin a t u := by
    apply le_trans _ hl.m_le
    apply (min_le_right _ _).trans
    split
    · exact le_rfl
    exact min_le_left _ _
  have hm := hl.nonneg.trans hl.m_le
  apply (mark_erase hm he q.origin).trans
  apply (add_le_add le_rfl (mark_erase hm he t)).trans
  apply (add_le_add le_rfl (add_le_add le_rfl (mark_erase hm he a))).trans
  have hb : ∑ z ∈ D, pointPrice (splitLine p q u a t) q.origin z ≤ forkMarks p q.origin a t u := by
    apply le_trans _ hl.w_le
    refine sum_le_sum fun z hz => ?_
    rw [pointPrice,ite_eq_right (show z ≠ q.origin from fun h' => hx (h' ▸ hz))]
    exact min_le_right _ _
  change _ + (_ + (_ + ∑ z ∈ D, _)) ≤ _
  linarith only [hb]

end C710.NoBLE.Directed.Spatial.Cut.Strip
