module

public import Insertion.ArcWeight

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). At the first mark of the triangle, a zero displacement already vanishes. -/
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

namespace Arc
open Local
open Toll (across inner)
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}
theorem column (q : SpreadCost p A H k l) (h : Zone p j) (hr : Strong p j) (hwg : avgBound p j) (B C V : Finset Point) (d e s : Point) :
    ∑ b ∈ B, ∑ c ∈ C, ∑ v ∈ V, axis p j s d e b c v * q.slope (c-v) ≤
      (2*front j s d)*l*(81/1000)+2*k*(secondSum j s d)*(slim j) := by
  let f := fun b c => puncture p b * (puncture p c*puncture p (c-b))
  let g := fun b v => puncture p b * puncture p (v-b)*shell p s d v
  let w := fun b c => puncture p c * puncture p (c-b)*R c
  have hg (b v) : 0 ≤ g b v := mul_nonneg (mul_nonneg (puncture_nn _ _) (puncture_nn _ _)) (shell_nn _ _ _ _)
  have hw (b c) : 0 ≤ w b c := mul_nonneg (mul_nonneg (puncture_nn _ _) (puncture_nn _ _)) (R_nn _)
  have ht (b c) : ∑ v ∈ V, axis p j s d e b c v * q.slope (c-v) ≤
      (2*front j s d)*l*f b c + (2*k*∑ v ∈ V, g b v)*w b c := by
    have hn : 0 ≤ f b c := mul_nonneg (puncture_nn _ _) (mul_nonneg (puncture_nn _ _) (puncture_nn _ _))
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (across q V b c) (mul_nonneg (by norm_num) (front_pos j s d) : (0:ℝ) ≤ 2*front j s d)) hn) le_rfl)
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
    unfold axis cap f w
    unfold g at *
    linarith only [he]
  apply (sum_le_sum fun b _ => sum_le_sum fun c _ => ht b c).trans
  simp only [sum_add_distrib,← mul_sum]
  refine add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_left (inner h B C) (mul_nonneg (mul_nonneg (by norm_num) (front_pos _ _ _)) q.l0)
  have ha (b) (hb : b ≠ 0) : ∑ c ∈ C, w b c ≤ slim j := by
    simpa only [sub_zero,w] using shifted h hwg C 0 b hb
  have hb : ∑ b ∈ B, ∑ v ∈ V, g b v ≤ secondSum j s d := axis_outer h hr B V s d
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) q.k0))
    (slim_nn j))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun b _ => ?_
  by_cases he : b = 0
  · simp [g,he,puncture]
  exact mul_le_mul_of_nonneg_left (ha b he)
    (mul_nonneg (mul_nonneg (by norm_num) q.k0) (sum_nonneg fun _ _ => hg _ _))

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
