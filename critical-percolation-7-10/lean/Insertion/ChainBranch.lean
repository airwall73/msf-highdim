module

public import Insertion.ChainFan

@[expose] public section


/-! M17–M19 (1159–1205 and 1571–1575). Integrate the last
split vertex. The two terms with a mark in a long leg require
a third open convolution. -/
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

def totalMass (p : unitInterval) (v : Point) :=
  (puncture p v + reduced p 2 v) * (3/100)
def totalMarks (p : unitInterval) (j : Fin 6) (v : Point) :=
  reduced p 3 v * (3/100) + (reduced p 2 v + reduced p 3 v) * (3/100) +
    2 * (puncture p v + reduced p 2 v) * tripleOff j

theorem fixed_total (h : Zone p j) (x a : Point) (S : Finset Point) :
    (∑ t ∈ S, fixedMass p x a t) ≤ totalMass p (a-x) ∧
    (∑ t ∈ S, fixedMarks p j x a t) ≤ totalMarks p j (a-x) := by
  have hf := fold_full h.sub 1 S x a
  rw [reduce_one] at hf
  have hg := fold_full h.sub 2 S x a
  have ht := fold_open h.sub 2 S a x
  have he : ∑ t ∈ S, twiceLine p x t * openLine p t a ≤ reduced p 3 (a-x) := by
    have hh := Prefixes.invariant_power (AddEquiv.neg Point) (F:=U p)
      (fun y => by simp [U,puncture_neg]) 3 (x-a)
    have hv : reduced p 3 (-(x-a)) = reduced p 3 (x-a) := congrArg ENNReal.toReal hh
    rw [neg_sub] at hv
    rw [hv]
    apply le_trans _ ht
    refine sum_le_sum fun t _ => ?_
    rw [twiceLine,openLine,← neg_sub x t,two_flip,← neg_sub t a,puncture_neg,mul_comm]
  constructor
  · unfold fixedMass totalMass
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hf (by norm_num)
  have hu (t : Point) : fixedMarks p j x a t =
      twiceLine p x t * openLine p t a * (3/100) + (T p (t-x)*reduced p 2 (a-t)) * (3/100) +
      2*(T p (t-x)*puncture p (a-t))*tripleOff j := by
    unfold fixedMarks twiceLine openLine
    ring
  have hn := (reduced_nn _ _ _).trans (cube_tight h (Plaquette.ne_zero firstDir))
  simp only [hu,sum_add_distrib,← sum_mul,← mul_sum]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right he (by norm_num))
    (mul_le_mul_of_nonneg_right hg (by norm_num)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) hn)

def splitSource (p : unitInterval) (A : Finset Point) (H : Feed) (q : Node) (a u t : Point) :=
  ∑ i, ∑ b ∈ A, if b = next i u then 0 else (p:ℝ)*viaSplit p q a u (next i u) b t * H i u b

theorem Response.source (hh : Response p A H s d c) (h : Zone p j) {q : Node} {r : Point}
    (ho : q.old = {r}) (a u t : Point) :
    splitSource p A H q a u t ≤
      legCost s d c (forkMass p q.origin a t u) (forkMarks p q.origin a t u) := by
  by_cases ht : u ≠ a ∧ t ≠ a ∧ t ≠ u
  · have hl := fork_limit h q ht (Z:=∅) (notMem_empty _) (notMem_empty _)
      (notMem_empty _) (notMem_empty _)
    have he (z) : pointPrice (splitLine p q u a t) q.origin z ≤ forkMass p q.origin a t u := by
      apply le_trans _ hl.m_le
      apply (min_le_right _ _).trans
      split
      · exact le_rfl
      exact min_le_left _ _
    have hs := hh.line h ho u (prices.split h.half q u a t)
      (hh.cut (forkMass_nn _ _ _ _ _) (he u) (fork_off h q ht))
    simp only [splitSource,viaSplit,ite_eq_left ht]
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_right hl.m_le hh.cp) le_rfl)
  simp only [splitSource,viaSplit,ite_eq_right ht,mul_zero,zero_mul,ite_self,sum_const_zero]
  exact legCost_nn hh (forkMass_nn _ _ _ _ _) (forkMarks_nn _ _ _ _ _)

theorem Response.split_finite (hh : Response p A H s d c) (h : Zone p j) {q : Node} {r : Point}
    (ho : q.old = {r}) (a : Point) (S : Finset Point) :
    ∑ t ∈ S, ∑ u ∈ A, splitSource p A H q a u t ≤
      legCost s d c (totalMass p (a-q.origin)) (totalMarks p j (a-q.origin)) := by
  have hv : ∑ u ∈ A, splitSource p A H q a u a = 0 := by simp [splitSource,viaSplit]
  rw [← sum_erase S (a:=a) (f:=fun t => ∑ u ∈ A, splitSource p A H q a u t) hv]
  obtain ⟨hm,hw⟩ := fixed_total h q.origin a (S.erase a)
  apply le_trans _ (legCost_sum hh hm hw)
  refine sum_le_sum fun t ht => ?_
  obtain ⟨hu,he⟩ := fork_total h (mem_erase.mp ht).1 q.origin A
  exact (sum_le_sum fun u _ => hh.source h ho a u t).trans (legCost_sum hh hu he)

end C710.NoBLE.Directed.Spatial.Cut.Strip
