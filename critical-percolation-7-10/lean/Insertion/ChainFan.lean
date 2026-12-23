module

public import Insertion.ChainLeibniz
public import Insertion.SecondShell

@[expose] public section


/-! M17–M19 (1159–1205 and 1571–1575). Price the four ways
to split a leg by first summing the two arms at fixed gap. -/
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

theorem openLine_nn (p : unitInterval) (x y : Point) : 0 ≤ openLine p x y := puncture_nn _ _
theorem twiceLine_nn (p : unitInterval) (x y : Point) : 0 ≤ twiceLine p x y := reduced_nn _ _ _
theorem forkMass_nn (p : unitInterval) (x a t u : Point) : 0 ≤ forkMass p x a t u :=
  mul_nonneg (T_nn _ _) (mul_nonneg (mul_nonneg (openLine_nn _ _ _) (openLine_nn _ _ _))
    (openLine_nn _ _ _))

theorem forkMarks_nn (p : unitInterval) (x a t u : Point) : 0 ≤ forkMarks p x a t u := by
  unfold forkMarks
  have hx := twiceLine_nn p x t
  have ha := twiceLine_nn p t a
  have hu := twiceLine_nn p a u
  have ht := twiceLine_nn p t u
  have h₁ := openLine_nn p t a
  have h₂ := openLine_nn p a u
  have h₃ := openLine_nn p t u
  have h₄ : 0 ≤ T p (t-x) := T_nn _ _
  positivity

theorem fork_pair (h : Zone p j) {t a : Point} (ha : t ≠ a) (A : Finset Point) :
    ∑ u ∈ A, openLine p a u * openLine p t u ≤ 3/100 := by
  have ht := bubble h.sub h.lo h.hi h.ir h.half (sub_ne_zero.mpr ha.symm)
    (A.map (Equiv.subRight a).toEmbedding)
  simpa only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply,openLine,
    show ∀ u : Point, u-a+(a-t) = u-t from fun _ => by abel] using ht

theorem fork_cube (h : Zone p j) {t a : Point} (ha : t ≠ a) (A : Finset Point) :
    ∑ u ∈ A, openLine p a u * twiceLine p t u ≤ tripleOff j := by
  apply le_trans _ ((fold_open h.sub 2 A a t).trans (cube_tight h (sub_ne_zero.mpr ha)))
  refine sum_le_sum fun u _ => ?_
  rw [twiceLine,← neg_sub t u,two_flip]
  exact le_rfl

def fixedMass (p : unitInterval) (x a t : Point) := T p (t-x)*openLine p t a*(3/100)
def fixedMarks (p : unitInterval) (j : Fin 6) (x a t : Point) :=
  twiceLine p x t * openLine p t a * (3/100) +
    T p (t-x) * (twiceLine p t a * (3/100) + 2 * openLine p t a * tripleOff j)

theorem fork_total (h : Zone p j) {t a : Point} (ha : t ≠ a) (x : Point) (A : Finset Point) :
    (∑ u ∈ A, forkMass p x a t u) ≤ fixedMass p x a t ∧
    (∑ u ∈ A, forkMarks p x a t u) ≤ fixedMarks p j x a t := by
  have hx := fork_pair h ha A
  have ht : 0 ≤ T p (t-x) := T_nn _ _
  have hu := openLine_nn p t a
  constructor
  · simp only [forkMass, mul_assoc,← mul_sum,fixedMass]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hu) ht
  have he (u) : forkMarks p x a t u =
      twiceLine p x t * openLine p t a * (openLine p a u * openLine p t u) +
      T p (t-x) * (twiceLine p t a * (openLine p a u * openLine p t u) +
        openLine p t a * (openLine p t u * twiceLine p a u) +
        openLine p t a * (openLine p a u * twiceLine p t u)) := by
    unfold forkMarks
    ring
  simp only [he,sum_add_distrib,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (mul_nonneg (twiceLine_nn _ _ _) hu))
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hx (twiceLine_nn _ _ _))
      (mul_le_mul_of_nonneg_left (fork_cube h ha.symm A) hu))
      (mul_le_mul_of_nonneg_left (fork_cube h ha A) hu)) ht)).trans_eq (by unfold fixedMarks; ring)

def legCost (s d c m w : ℝ) := m*c + (m*s + (3*m+w)*d)

theorem legCost_nn (hh : Response p A H s d c) {m w : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ w) :
    0 ≤ legCost s d c m w :=
  add_nonneg (mul_nonneg hm hh.cp) (add_nonneg (mul_nonneg hm hh.sp)
    (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hm) hw) hh.dp))

theorem legCost_sum (hh : Response p A H s d c) {f g : Point → ℝ} {m w : ℝ} {S : Finset Point}
    (hm : ∑ z ∈ S, f z ≤ m) (hw : ∑ z ∈ S, g z ≤ w) :
    ∑ z ∈ S, legCost s d c (f z) (g z) ≤ legCost s d c m w := by
  simp only [legCost,sum_add_distrib,← sum_mul,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right hm hh.cp) (add_le_add
    (mul_le_mul_of_nonneg_right hm hh.sp) (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num)) hw) hh.dp))

end C710.NoBLE.Directed.Spatial.Cut.Strip
