module

public import Insertion.LocalCell

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Use the fourth convolution mean when the inserted mark lies on the incoming arm. -/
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

namespace Local
open Toll
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

def axis (p : unitInterval) (j : Fin 6) (s w g b c v : Point) :=
  puncture p b * (puncture p c*puncture p (c-b)) * puncture p (v-b)*cap p j s w g v c v

theorem axis_outer (h : Zone p j) (hr : Strong p j) (B V : Finset Point) (s d : Point) :
    ∑ b ∈ B, ∑ v ∈ V, puncture p b*puncture p (v-b)*shell p s d v ≤ secondSum j s d := by
  rw [sum_comm]
  apply le_trans _ (shell_two h hr V s d)
  refine sum_le_sum fun v _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_legs h.sub B v) (shell_nn _ _ _ _)

theorem axis_sum (q : SpreadCost p A H k l) (h : Zone p j) (hr : Strong p j) (B C V : Finset Point) (d e s : Point) :
    ∑ b ∈ B, ∑ c ∈ C, ∑ v ∈ V, axis p j s d e b c v * q.slope (c-v) ≤
      (2*front j s d)*l*(81/1000)+2*k*(secondSum j s d)*(fullCap j) := by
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
  have ha (b) : ∑ c ∈ C, w b c ≤ fullCap j := by
    simpa only [sub_zero,w] using weighed h C 0 b
  have hb : ∑ b ∈ B, ∑ v ∈ V, g b v ≤ secondSum j s d := axis_outer h hr B V s d
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) q.k0))
    (full_nn j))
  rw [mul_sum,sum_mul]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ha b)
    (mul_nonneg (mul_nonneg (by norm_num) q.k0) (sum_nonneg fun _ _ => hg _ _))

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
