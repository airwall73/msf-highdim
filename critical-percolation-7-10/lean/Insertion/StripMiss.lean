module

public import Insertion.StripTriangle

@[expose] public section


/-! M14 (1558–1569). Bound the total mass of the two distinct
visits after a zero cut. No independent-cluster assumption is used. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Filter Topology

theorem fork_bill (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hb : (p:ℝ) ≤ 1/2) (i : Dir) (A s : Finset Point) :
    (∑ y ∈ s, ∑ a ∈ A, left p i a * forkSum p (exitNode i a) y a) ≤ 351/10^5 := by
  have ht (y a : Point) : Tendsto (fun B : Finset Point =>
      left p i a * ∑ v ∈ B, forkTerm p (exitNode i a) y a v) atTop
      (𝓝 (left p i a * forkSum p (exitNode i a) y a)) :=
    (fork_sum hp (exitNode i a) y a).hasSum.const_mul _
  apply le_of_tendsto' (tendsto_finsetSum s fun y _ => tendsto_finsetSum A fun a _ => ht y a)
  intro B
  simp only [mul_sum]
  rw [sum_comm]
  apply le_trans _ ((mul_le_mul_of_nonneg_right (channels hp h hu hf hb i A B)
    (by norm_num : (0:ℝ) ≤ 3/100)).trans (by norm_num : (117:ℝ)/1000 * (3/100) ≤ 351/10^5))
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm,sum_mul]
  exact sum_le_sum fun v _ => endpoint_sum hp h hu hf hb i a v s

theorem missing_finite (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (i : Dir) (y : Point) (I : Finset Cluster) :
    (∑ C ∈ I, zeroCut p (rev i) C * (law p).real (remainder (cut i C) y)) ≤
      (p:ℝ)/2 * ∑ a ∈ I.biUnion id, left p i a * forkSum p (exitNode i a) y a := by
  let H := fun a => forkSum p (exitNode i a) y a / 2
  let V := I.biUnion id
  have hu (C : Cluster) : (law p).real (remainder (cut i C) y) ≤ ∑ a ∈ C, H a := by
    have he : (cut i C).via = (C:Vert) := Set.union_empty _
    simp only [H,← sum_div]
    have ht := (marked_twice hp _ y he).trans
      (sum_le_sum (g:=fun a => forkSum p (exitNode i a) y a) fun a ha =>
        (measureReal_mono (arm_mono (q:=cut i C) (show a ∈ (cut i C).via by
          rw [he]; exact ha))).trans (mark_le hp hb _ _ _))
    linarith only [ht]
  calc
    _ ≤ ∑ C ∈ I, ∑ a ∈ V, (if a ∈ C then zeroCut p (rev i) C else 0)*H a := by
      refine sum_le_sum fun C hC => ?_
      apply (mul_le_mul_of_nonneg_left (hu C)
        (show 0 ≤ zeroCut p (rev i) C from weight_nonneg _ _ _ _ _)).trans_eq
      rw [mul_sum]
      refine (sum_congr rfl (s₁:=C) (g:=fun a => (if a ∈ C then zeroCut p (rev i) C else 0)*H a)
        (fun a ha => by rw [ite_eq_left ha])).trans ?_
      exact sum_subset (show C ⊆ V from subset_biUnion_of_mem id hC)
        (fun a _ ha => by simp [ha])
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (marked_visit p i I a)
        (show 0 ≤ H a from div_nonneg (tsum_nonneg (fork_nn _ _ _ _)) (by norm_num))).trans_eq
          (by unfold H; ring)

theorem missing_mass (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hb : (p:ℝ) ≤ 1/2) (i : Dir) (s : Finset Point) :
    (∑ y ∈ s, missing p i y) ≤ 94/10^6 := by
  have hh (y : Point) := (any_sum hp (fun C => remainder (cut i C) y) i).hasSum
  apply le_of_tendsto' (tendsto_finsetSum s fun y _ => hh y)
  intro I
  apply (sum_le_sum fun y _ => missing_finite hp hb i y I).trans
  rw [← mul_sum]
  have hu' : (p:ℝ) ≤ 532/10000 := by
    apply hu.trans
    fin_cases j <;> norm_num [Numeric.endpoint,pTwo,width]
  have ht := mul_le_mul_of_nonneg_left (fork_bill hp h hu hf hb i (I.biUnion id) s)
    (div_nonneg p.property.1 (by norm_num : (0:ℝ) ≤ 2))
  exact ht.trans (by linarith only [hu'])

end C710.NoBLE.Directed.Spatial.Cut.Strip
