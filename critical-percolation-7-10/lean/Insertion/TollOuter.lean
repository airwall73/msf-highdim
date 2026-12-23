module

public import Insertion.TollCell

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Mark the line entering the triangle and keep its open part in the translated gap estimate. -/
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

namespace Toll
variable {A : Finset Point} {H : Feed} {k l : ℝ}

theorem across (q : SpreadCost p A H k l) (V : Finset Point) (b c : Point) :
    ∑ v ∈ V, puncture p (v-b) * q.slope (c-v) ≤ l := by
  simpa only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply,sub_sub_sub_cancel_right]
    using q.along (V.map (Equiv.subRight b).toEmbedding) (c-b)

def axis (p : unitInterval) (w g s b c v : Point) :=
  puncture p b * (puncture p c*puncture p (c-b)) * puncture p (v-b)*sideCap p w g s v c v

theorem axis_outer (h : Zone p j) (B V : Finset Point) (s : Point) :
    ∑ b ∈ B, ∑ v ∈ V, puncture p b*puncture p (v-b)*fullBubble p (v-s) ≤ 672/1000 := by
  rw [sum_comm]
  apply le_trans _ (exit_two h V s)
  refine sum_le_sum fun v _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_legs h.sub B v) (fb_nn _ _)

theorem inner (h : Zone p j) (B C : Finset Point) :
    ∑ b ∈ B, ∑ c ∈ C, puncture p b*(puncture p c*puncture p (c-b)) ≤ 81/1000 := by
  apply le_trans _ ((paired_legs h B).trans (closed_max _))
  simp only [← mul_sum]
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (puncture_nn p b)
  simpa only [sub_zero] using open_join h C 0 b

theorem axis_sum (q : SpreadCost p A H k l) (h : Zone p j) (B C V : Finset Point) (d e s : Point) :
    ∑ b ∈ B, ∑ c ∈ C, ∑ v ∈ V, axis p d e s b c v * q.slope (c-v) ≤
      28/100*l*(81/1000)+2*k*(672/1000)*(14/100) := by
  let f := fun b c => puncture p b * (puncture p c*puncture p (c-b))
  let g := fun b v => puncture p b * puncture p (v-b)*fullBubble p (v-s)
  let w := fun b c => puncture p c * puncture p (c-b)*R c
  have hg (b v) : 0 ≤ g b v := mul_nonneg (mul_nonneg (puncture_nn _ _) (puncture_nn _ _)) (fb_nn _ _)
  have hw (b c) : 0 ≤ w b c := mul_nonneg (mul_nonneg (puncture_nn _ _) (puncture_nn _ _)) (R_nn _)
  have ht (b c) : ∑ v ∈ V, axis p d e s b c v * q.slope (c-v) ≤
      28/100*l*f b c + (2*k*∑ v ∈ V, g b v)*w b c := by
    have hn : 0 ≤ f b c := mul_nonneg (puncture_nn _ _) (mul_nonneg (puncture_nn _ _) (puncture_nn _ _))
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (across q V b c) (by norm_num : (0:ℝ) ≤ 28/100)) hn) le_rfl)
    simp only [mul_sum,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q.ceiling (c-v))
        (by norm_num : (0:ℝ) ≤ 2)) (hg b v)) (hw b c)))
    have ht : chargeSide e d v c v ≤ R c := by
      by_cases hd : e = d
      · simp [chargeSide,hd]
      simpa only [chargeSide,ite_eq_right hd,sub_self,R_zero] using (show 0 ≤ R c from R_nn c)
    have he := mul_le_mul_of_nonneg_left ht
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (q.pos (c-v))) (hg b v))
        (mul_nonneg (puncture_nn p c) (puncture_nn p (c-b))))
    unfold axis sideCap f w
    unfold g at *
    linarith only [he]
  apply (sum_le_sum fun b _ => sum_le_sum fun c _ => ht b c).trans
  simp only [sum_add_distrib,← mul_sum]
  refine add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_left (inner h B C) (mul_nonneg (by norm_num) q.l0)
  have ha (b) : ∑ c ∈ C, w b c ≤ 14/100 := by
    simpa only [sub_zero,w] using weighed h C 0 b
  have hb : ∑ b ∈ B, ∑ v ∈ V, g b v ≤ 672/1000 := axis_outer h B V s
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) q.k0))
    (by norm_num : (0:ℝ) ≤ 14/100))
  rw [mul_sum,sum_mul]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ha b)
    (mul_nonneg (mul_nonneg (by norm_num) q.k0) (sum_nonneg fun _ _ => hg _ _))

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
