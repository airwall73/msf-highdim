module

public import Insertion.StripClosed
public import Insertion.StripFold
public import Insertion.StripMirror

@[expose] public section


/-! M15–M16, 1569. Centre the terminal displacement around the
mark and keep the signed cross term until the two marks are reflected. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open scoped ENNReal

def endWeight (p : unitInterval) (i : Dir) (s : Finset Point) (a v : Point) :=
  ∑ y ∈ s, left p i a * forkTerm p (exitNode i a) y a v * R y

theorem end_nn (p : unitInterval) (i : Dir) (s : Finset Point) (a v : Point) :
    0 ≤ endWeight p i s a v :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg measureReal_nonneg (fork_nn _ _ _ _ _)) (R_nn _)

theorem move_end (p : unitInterval) (i : Dir) (a v : Point) (s D : Finset Point)
    (hd : ∀ y ∈ s, y-a ∈ D) :
    endWeight p i s a v ≤ channel p i a v *
      ∑ t ∈ mirror D (v-a), legs p (v-a) t * R (a+t) := by
  have hh : s.map (Equiv.subRight a).toEmbedding ⊆ mirror D (v-a) := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_map.mp ht
    exact mem_union_left _ (hd y hy)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hh (fun t _ _ => mul_nonneg (legs_nn p (v-a) t)
      (R_nn (a+t)))) (channel_nn _ _ _ _))
  rw [sum_map,mul_sum]
  unfold endWeight
  refine sum_le_sum fun y _ => ?_
  simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,legs,
    show a+(y-a) = y by abel,show v-a-(y-a) = -(y-v) by abel,puncture_neg]
  rw [← mul_assoc (channel _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (piece_le _ _ _ _ _) (R_nn _)

def spending (p : unitInterval) (j : Fin 6) (i : Dir) (a v : Point) :=
  channel p i a v * fullCap j + R a * T p a * T p (edge i-v) * gapCost p (v-a)

def crossWeight (p : unitInterval) (i : Dir) (D : Finset Point) (a v : Point) :=
  T p a * T p (edge i-v) * puncture p (v-a) *
    (∑ t ∈ mirror D (v-a), legs p (v-a) t) / 2

theorem end_bound (hp : p < pc nnSteps) (hu : (p:ℝ) ≤ Numeric.endpoint j)
    (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4) (hw : weights p 2 ≤ ENNReal.ofReal (openCap j))
    (i : Dir) (a v : Point) (s D : Finset Point) (hd : ∀ y ∈ s, y-a ∈ D) :
    endWeight p i s a v ≤ spending p j i a v + crossWeight p i D a v * mixed a (v-a) := by
  let d := v-a
  let B := mirror D d
  have ht : (∑ t ∈ B, legs p d t * R t) ≤ fullCap j := by
    apply le_trans _ (weighted_pair hp hu hw B d)
    refine sum_le_sum fun t _ => ?_
    rw [legs,mul_comm _ (R t),← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (puncture_le _ _) (R_nn _))
      (puncture_le _ _) (puncture_nn _ _) (mul_nonneg (R_nn _) (T_nn _ _))
  have ha := mul_le_mul_of_nonneg_left ht (channel_nn p i a v)
  have hv := mul_le_mul_of_nonneg_left (gap_sum hp hu hf d B)
    (mul_nonneg (mul_nonneg (R_nn a) (T_nn p a)) (T_nn p (edge i-v)))
  have he : (∑ t ∈ B, legs p d t * R (a+t)) =
      (∑ t ∈ B, legs p d t * R t) + (∑ t ∈ B, legs p d t) * R a +
        (∑ t ∈ B, legs p d t) * mixed a d / 2 := by
    have ht' := average_mixed p a d D
    change 2 * (∑ t ∈ B, legs p d t * mixed a t) = _ at ht'
    rw [← show 2 * (∑ t ∈ B, legs p d t * mixed a t) = (∑ t ∈ B, legs p d t) * mixed a d
      from ht',mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),sum_mul,← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold mixed; ring
  apply (move_end p i a v s D hd).trans
  rw [he]
  unfold spending
  apply le_trans _ (add_le_add (add_le_add ha hv) (le_refl (crossWeight p i D a v * mixed a (v-a))))
  simp only [← show ∀ t, legs p d t = puncture p t * puncture p (d-t) from fun _ => rfl]
  unfold crossWeight channel
  change _ ≤ _ + T p a * T p (edge i-v) * puncture p d * (∑ t ∈ B, legs p d t) / 2 * mixed a d
  by_cases hz : a = 0
  · simp [hz,puncture,R_zero,mixed_zero]
  rw [show puncture p a = T p a by simp [puncture,hz]]
  dsimp only [legs,d,B]
  exact le_of_eq (by ring)

end C710.NoBLE.Directed.Spatial.Cut.Strip
