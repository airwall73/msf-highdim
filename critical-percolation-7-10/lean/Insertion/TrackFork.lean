module

public import Insertion.TrackLine

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Branch inequalities with a common finite truncation of all attachment sums. -/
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

def forkToll (p : unitInterval) (A : Finset Point) (H : Feed) (g : Point)
    (q : Node) (r a u t : Point) (Z : Finset Point) :=
  if u ≠ a ∧ t ≠ a ∧ t ≠ u then lineToll p A H g q r u (splitLine p q u a t) Z else 0

def branchToll (p : unitInterval) (A : Finset Point) (H : Feed) (g : Point)
    (q : Node) (r a : Point) (K Z : Finset Point) :=
  ∑ t ∈ K.erase a, ∑ u ∈ A, forkToll p A H g q r a u t Z

theorem Travel.source (hh : Travel p A S n s d c) (h : Zone p j) (g : Point)
    {q : Node} {r : Point} (ho : q.old = {r}) (a u t : Point) :
    Below (splitSource p A (moved p A S n g) q a u t) (fun _ Z =>
      legCost s d c (forkMass p q.origin a t u) (forkMarks p q.origin a t u) +
        forkToll p A (massAtEnd p A S n) g q r a u t Z) := by
  by_cases ht : u ≠ a ∧ t ≠ a ∧ t ≠ u
  · have hl := fork_limit h q ht (Z:=∅) (notMem_empty _) (notMem_empty _)
      (notMem_empty _) (notMem_empty _)
    have he (z) : pointPrice (splitLine p q u a t) q.origin z ≤ forkMass p q.origin a t u := by
      apply le_trans _ hl.m_le
      apply (min_le_right _ _).trans
      split
      · exact le_rfl
      exact min_le_left _ _
    have hs := hh.line h g ho u (prices.split h.half q u a t)
      (hh.zero.cut (forkMass_nn _ _ _ _ _) (he u) (fork_off h q ht))
    simp only [splitSource,viaSplit,ite_eq_left ht,forkToll]
    exact hs.trans fun _ _ => add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hl.m_le hh.cp) le_rfl) le_rfl
  apply Below.of_le
  intro K Z
  simp only [splitSource,viaSplit,ite_eq_right ht,mul_zero,zero_mul,ite_self,sum_const_zero,
    forkToll,add_zero]
  exact legCost_nn hh.zero (forkMass_nn _ _ _ _ _) (forkMarks_nn _ _ _ _ _)

theorem Travel.split (hh : Travel p A S n s d c) (h : Zone p j) (g : Point)
    {q : Node} {r : Point} (ho : q.old = {r}) (a : Point) :
    Below (splitTotal p A (moved p A S n g) q a) (fun K Z =>
      legCost s d c (totalMass p (a-q.origin)) (totalMarks p j (a-q.origin)) +
        branchToll p A (massAtEnd p A S n) g q r a K Z) := by
  apply Below.outer (split_converges h q a A (moved p A S n g))
  intro K
  have hv : ∑ u ∈ A, splitSource p A (moved p A S n g) q a u a = 0 := by
    simp [splitSource,viaSplit]
  rw [← sum_erase K (a:=a) (f:=fun t => ∑ u ∈ A, splitSource p A (moved p A S n g) q a u t) hv]
  obtain ⟨hm,hw⟩ := fixed_total h q.origin a (K.erase a)
  apply (Below.sum (t:=K.erase a) fun t _ => Below.sum (t:=A) fun u _ =>
    hh.source h g ho a u t).trans
  intro L Z
  simp only [sum_add_distrib]
  refine add_le_add ?_ le_rfl
  apply le_trans _ (legCost_sum hh.zero hm hw)
  refine sum_le_sum fun t ht => ?_
  obtain ⟨hu,he⟩ := fork_total h (mem_erase.mp ht).1 q.origin A
  exact legCost_sum hh.zero hu he

end C710.NoBLE.Directed.Spatial.Cut.Strip
