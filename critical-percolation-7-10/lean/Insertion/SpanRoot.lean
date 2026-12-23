module

public import Insertion.SpanSource

@[expose] public section


/-! M15–M16 (1569). The physical root product weighted by the
origin second moment, including every nonzero first source. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def quoteAt (p : unitInterval) (j : Fin 6) (a u z : Point) := service p j (z-a) (u-z)
theorem quote_nn (h : Zone p j) (a u z : Point) : 0 ≤ quoteAt p j a u z := service_nn h _ _

theorem root_service (h : Zone p j) (hw : avgBound p j) (A Z : Finset Point) :
    ∑ u ∈ A.erase 0, ∑ z ∈ Z, pointPrice (visitLine p root 0 u) root.origin z *
      quoteAt p j 0 u z ≤ freeRoot j := by
  let S := A.erase 0
  have ht (u : Point) (hu : u ∈ S) : ∑ z ∈ Z, pointPrice (visitLine p root 0 u) root.origin z *
      quoteAt p j 0 u z ≤ X p root (u-0) * service p j (u-0) 0 +
        X p root (u-0) * service p j 0 (u-0) +
        ∑ z ∈ Z, loopPrice p 0 u z * service p j (z-0) (u-z) := by
    apply (sum_le_sum (s:=Z) fun z _ => root_point h (mem_erase.mp hu).1 z).trans
    rw [sum_add_distrib,sum_add_distrib]
    have hn : 0 ≤ X p root (u-0) := measureReal_nonneg
    exact add_le_add (add_le_add (atom_total _ _ (mul_nonneg hn (service_nn h _ _)))
      (atom_total _ _ (mul_nonneg hn (service_nn h _ _)))) le_rfl
  apply (sum_le_sum ht).trans
  rw [sum_add_distrib,sum_add_distrib]
  have hs : 0 ∉ S := notMem_erase 0 A
  exact (add_le_add (add_le_add (return_sum h S 0 (mass_at h hs)) (initial_sum h hw hs))
    (loop_service h hw _ _ _)).trans (root_trace_arithmetic j)

theorem root_product_trace (h : Zone p j) (hw : avgBound p j) (A s : Finset Point) :
    ∑ y ∈ s, awayProducts p A y * R y ≤ freeRoot j := by
  apply le_trans _ (batch_transition h (q:=root) rfl 0 A (A.erase 0) (weightedEnds p s 0)
    (weighted_nn p s 0) (quoteAt p j 0) (quote_nn h 0)
    (service_price h A s root.block 0) (root_service h hw A))
  simp only [awayProducts,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  have ht (f : Point → ℝ) (hf : f 0 = 0) : ∑ u ∈ A, f u = ∑ u ∈ A.erase 0, f u := by
    by_cases h₀ : 0 ∈ A
    · rw [← sum_erase_add _ _ h₀,hf,add_zero]
    rw [erase_eq_of_notMem h₀]
  rw [ht _ (by simp)]
  refine sum_le_sum fun u hu => ?_
  simp only [ite_eq_right (mem_erase.mp hu).1]
  rw [sum_comm]
  exact sum_le_sum fun b _ => by simp only [weightedEnds,sub_zero,mul_assoc,← mul_sum]; exact le_rfl

end C710.NoBLE.Directed.Spatial.Cut.Strip
