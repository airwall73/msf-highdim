module

public import Insertion.GapLayers

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Keep the two open terminal arms in the terms that would create a fifth convolution. -/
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

def gapMarks (p : unitInterval) (j : Fin 6) (x a t : Point) :=
  twiceLine p x t * openLine p t a * twiceLine p t a +
    T p (t-x) * (twiceLine p t a * twiceLine p t a + 2 * openLine p t a * tripleOff j)

theorem fork_tight (h : Zone p j) {t a : Point} (ha : t ≠ a) (x : Point) (A : Finset Point) :
    (∑ u ∈ A, forkMass p x a t u) ≤ fixedMass p x a t ∧
    (∑ u ∈ A, forkMarks p x a t u) ≤ gapMarks p j x a t := by
  have hx : ∑ u ∈ A, openLine p a u * openLine p t u ≤ twiceLine p t a := by
    rw [twiceLine,limb_flip]
    apply le_trans _ (open_two h.sub A a t)
    exact sum_le_sum fun u _ => by rw [openLine,openLine,← neg_sub t u,puncture_neg]
  have h₀ := fork_pair h ha A
  have ht : 0 ≤ T p (t-x) := T_nn _ _
  have hu := openLine_nn p t a
  constructor
  · simp only [forkMass, mul_assoc,← mul_sum,fixedMass]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ hu) ht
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
      (mul_le_mul_of_nonneg_left (fork_cube h ha A) hu)) ht)).trans_eq (by unfold gapMarks; ring)

def pairTail (p : unitInterval) (x : Point) (D : Finset Point) :=
  (∑ y ∈ D, puncture p y * reduced p 2 y * reduced p 2 (x-y)) +
    ∑ y ∈ D, reduced p 2 y ^ 2 * T p (x-y)

theorem gap_marks_sum (h : Zone p j) (K A : Finset Point) {a : Point} (ha : a ∈ A)
    (x : Point) : ∑ t ∈ K.erase a, gapMarks p j x a t ≤
      pairTail p (x-a) (differences K A) +
      2*(puncture p (x-a)+reduced p 2 (x-a))*tripleOff j := by
  have hu (t) : gapMarks p j x a t =
      puncture p (t-a)*reduced p 2 (t-a)*reduced p 2 (x-a-(t-a)) +
      reduced p 2 (t-a)^2*T p (x-a-(t-a)) +
      2*(T p (t-x)*puncture p (a-t))*tripleOff j := by
    rw [gapMarks,openLine,twiceLine,twiceLine,show x-a-(t-a)=x-t by abel,limb_flip p 2 t x,
      limb_flip p 2 a t,show T p (x-t) = T p (t-x) by rw [← neg_sub t x,even_T],
      show puncture p (a-t) = puncture p (t-a) by rw [← neg_sub t a,puncture_neg]]
    ring
  have hf := fold_full h.sub 1 (K.erase a) x a
  rw [limb_flip p 1 a x,limb_flip p (1+1) a x,reduce_one] at hf
  have hn := (reduced_nn _ _ _).trans (cube_tight h (Plaquette.ne_zero firstDir))
  simp only [hu,sum_add_distrib]
  unfold pairTail
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine le_trans ?_ (sum_difference K ha
      (G:=fun y => puncture p y*reduced p 2 y*reduced p 2 (x-a-y))
      (F:=fun t => puncture p (t-a)*reduced p 2 (t-a)*reduced p 2 (x-a-(t-a)))
      (fun y => mul_nonneg (mul_nonneg (puncture_nn _ _) (reduced_nn _ _ _)) (reduced_nn _ _ _))
      (fun _ => le_rfl))
    exact sum_le_sum_of_subset_of_nonneg (erase_subset a K) (fun _ _ _ =>
      mul_nonneg (mul_nonneg (puncture_nn _ _) (reduced_nn _ _ _)) (reduced_nn _ _ _))
  · refine le_trans ?_ (sum_difference K ha (G:=fun y => reduced p 2 y^2*T p (x-a-y))
      (F:=fun t => reduced p 2 (t-a)^2*T p (x-a-(t-a)))
      (fun y => mul_nonneg (sq_nonneg _) (T_nn _ _)) (fun _ => le_rfl))
    exact sum_le_sum_of_subset_of_nonneg (erase_subset a K) (fun _ _ _ =>
      mul_nonneg (sq_nonneg _) (T_nn _ _))
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) hn

theorem Response.split_gap (hh : Response p A H s d c) (h : Zone p j) {q : Node} {r : Point}
    (ho : q.old = {r}) {a : Point} (ha : a ∈ A) (K : Finset Point) :
    ∑ t ∈ K, ∑ u ∈ A, splitSource p A H q a u t ≤
      legCost s d c (totalMass p (q.origin-a)) (pairTail p (q.origin-a) (differences K A) +
      2*(puncture p (q.origin-a)+reduced p 2 (q.origin-a))*tripleOff j) := by
  have hv : ∑ u ∈ A, splitSource p A H q a u a = 0 := by simp [splitSource,viaSplit]
  rw [← sum_erase K (a:=a) (f:=fun t => ∑ u ∈ A, splitSource p A H q a u t) hv]
  have hm := (fixed_total h q.origin a (K.erase a)).1
  rw [totalMass,limb_flip p 2 a q.origin,← neg_sub q.origin a,puncture_neg] at hm
  apply le_trans _ (legCost_sum hh hm (gap_marks_sum h K A ha q.origin))
  refine sum_le_sum fun t ht => ?_
  obtain ⟨hu,he⟩ := fork_tight h (mem_erase.mp ht).1 q.origin A
  exact (sum_le_sum fun u _ => hh.source h ho a u t).trans (legCost_sum hh hu he)

end C710.NoBLE.Directed.Spatial.Cut.Strip
