module

public import Insertion.StripCenter

@[expose] public section


/-! M15–M16, 1569. Pair the reflected summands, then fix the gap
between the two marks. Only one open and one closed triangle remain. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open scoped ENNReal

theorem end_pair (hp : p < pc nnSteps) (hu : (p:ℝ) ≤ Numeric.endpoint j)
    (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4) (hw : weights p 2 ≤ ENNReal.ofReal (openCap j))
    (i : Dir) (a v : Point) (s : Finset Point) :
    endWeight p i s a v + endWeight p i s (edge i-v) (edge i-a) ≤
      spending p j i a v + spending p j i (edge i-v) (edge i-a) := by
  let D := s.image (· - a) ∪ s.image (· - (edge i-v))
  have h₁ := end_bound hp hu hf hw i a v s D fun y hy => mem_union_left _ (mem_image_of_mem _ hy)
  have h₂ := end_bound hp hu hf hw i (edge i-v) (edge i-a) s D fun y hy =>
    mem_union_right _ (mem_image_of_mem _ hy)
  have ht : edge i-a-(edge i-v) = v-a := by abel
  have he : crossWeight p i D (edge i-v) (edge i-a) = crossWeight p i D a v := by
    simp only [crossWeight,ht,sub_sub_cancel,mul_comm (T p (edge i-v)) (T p a)]
  rw [he,ht] at h₂
  have hn : 0 ≤ crossWeight p i D a v := div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (T_nn _ _) (T_nn _ _)) (puncture_nn _ _))
      (sum_nonneg (fun _ _ => legs_nn _ _ _))) (by norm_num)
  have h₃ := mul_nonpos_of_nonneg_of_nonpos hn (mixed_sign i a v)
  linarith only [h₁,h₂,h₃]

theorem paired_sum (hp : p < pc nnSteps) (hu : (p:ℝ) ≤ Numeric.endpoint j)
    (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4) (hw : weights p 2 ≤ ENNReal.ofReal (openCap j))
    (i : Dir) (s A : Finset Point) :
    (∑ a ∈ mirror A (edge i), ∑ v ∈ mirror A (edge i), endWeight p i s a v) ≤
      ∑ a ∈ mirror A (edge i), ∑ v ∈ mirror A (edge i), spending p j i a v := by
  let B := mirror A (edge i)
  have he (F : Point → Point → ℝ) :
      ∑ a ∈ B, ∑ v ∈ B, F (edge i-v) (edge i-a) = ∑ a ∈ B, ∑ v ∈ B, F a v := by
    rw [sum_comm]
    apply Eq.trans _ (reflect_sum A (edge i) (fun a => ∑ v ∈ B, F a v))
    exact sum_congr rfl fun v _ => reflect_sum A (edge i) (F (edge i-v))
  have ht := sum_le_sum (s:=B) fun a _ => sum_le_sum (s:=B) fun v _ => end_pair hp hu hf hw i a v s
  simp only [sum_add_distrib,he] at ht
  change (∑ a ∈ B, ∑ v ∈ B, endWeight p i s a v) ≤ ∑ a ∈ B, ∑ v ∈ B, spending p j i a v
  linarith only [ht]

theorem spending_limit (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hw : weights p 2 ≤ ENNReal.ofReal (openCap j)) (hb : (p:ℝ) ≤ 1/2)
    (i : Dir) (A : Finset Point) :
    (∑ a ∈ A, ∑ v ∈ A, spending p j i a v) ≤ 282/1000 * fullCap j := by
  let D := A.biUnion fun a => A.map (Equiv.subRight a).toEmbedding
  let f := fun a d => R a * T p a * T p (edge i-d-a) * gapCost p d
  have ht (a) (ha : a ∈ A) :
      ∑ v ∈ A, R a * T p a * T p (edge i-v) * gapCost p (v-a) ≤ ∑ d ∈ D, f a d := by
    have hh : A.map (Equiv.subRight a).toEmbedding ⊆ D :=
      subset_biUnion_of_mem (fun a => A.map (Equiv.subRight a).toEmbedding) ha
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hh (fun d _ _ => show 0 ≤ f a d from
      mul_nonneg (mul_nonneg (mul_nonneg (R_nn _) (T_nn _ _)) (T_nn _ _)) (gap_nn _ _)))
    rw [sum_map]
    exact le_of_eq (sum_congr rfl fun v _ => by
      simp only [f,Equiv.coe_toEmbedding,Equiv.subRight_apply,show edge i-(v-a)-a = edge i-v by abel])
  simp only [spending,sum_add_distrib,← sum_mul]
  have hn := full_nn j
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (channels hp h hu hf hb i A A) hn)
    (sum_le_sum ht)) ?_
  rw [sum_comm (f:=f)]
  have hg : (∑ d ∈ D, ∑ a ∈ A, f a d) ≤ (165/1000) * fullCap j := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (gaps hp hu hf D) hn)
    rw [sum_mul]
    refine sum_le_sum fun d _ => ?_
    unfold f
    rw [← sum_mul,mul_comm (gapCost p d)]
    exact mul_le_mul_of_nonneg_right (weighted_pair hp hu hw A (edge i-d)) (gap_nn _ _)
  linarith only [hg]

end C710.NoBLE.Directed.Spatial.Cut.Strip
