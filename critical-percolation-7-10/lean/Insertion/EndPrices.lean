module

public import Insertion.CoreBounds

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–501. Summed costs for the residual terms at one endpoint. -/
noncomputable section
namespace C710.HKS.Ends
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G : ℝ≥0∞}

def H := 2*b + t
def L (G : ℝ≥0∞) := r*v G + (r*v G + t*V G)
def P (G : ℝ≥0∞) := l*v G + 2*((r*v G+t*V G) + (b*v G+t*V G))

namespace Input
variable (h : Input T X k G)
include h

theorem squares : (∑' a, X a ^ 2) ≤ b := by
  simpa only [U,zero_add,sq] using h.bubble

theorem square_cost : (∑' a, X a ^ 2 * w k a) ≤ v G := by
  simpa only [M,zero_add,sq] using h.originLoss

theorem mass (c : ℝ≥0∞) : extra T X (fun _ _ => c) ≤ H*c := by
  have he : extra T X (fun _ _ => c) =
      (∑' a, X a ^ 2) * (c+c) + (∑' a, T a * U X a) * c := by
    simp only [extra,U,ENNReal.tsum_add,ENNReal.tsum_mul_right,← mul_assoc]
  rw [he]
  apply (add_le_add (mul_le_mul_left h.squares _) (mul_le_mul_left h.tri _)).trans_eq
  unfold H
  rw [add_mul,two_mul,add_mul,mul_add]

theorem marked (s : Site d) :
    (∑' a, T a * (M X k a * conv T X (s+a))) ≤ r*v G + t*V G := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_left (h.swapped s) (V G)))
  rw [← ENNReal.tsum_mul_right]
  conv => rhs; lhs; rw [← tsum_ite_eq (0:Site d) (fun _ => r * v G)]
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a = 0
  · subst a; simp only [h.origin,one_mul,ite_true,add_zero]
    rw [mul_comm (M _ _ _)]
    exact (mul_le_mul' (h.pair s) h.originLoss).trans (le_add_of_nonneg_right bot_le)
  rw [ite_eq_right ha,zero_add,mul_assoc,mul_comm (M _ _ _)]
  exact mul_le_mul' (h.first _ ha) (mul_le_mul_right (h.loss _) _)

theorem wave (s : Site d) :
    extra T X (fun a u => w k u * conv T X (s+a)) ≤ L G := by
  unfold extra L
  rw [ENNReal.tsum_add]
  apply add_le_add
  · rw [mul_comm r]
    apply le_trans _ (mul_le_mul_left h.square_cost r)
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun a => ?_
    dsimp only
    rw [w_zero,zero_mul,zero_add,w_neg,← mul_assoc]
    exact mul_le_mul_right (h.pair _) _
  · simpa only [M,← mul_assoc,ENNReal.tsum_mul_right] using h.marked s

theorem compensate :
    (∑' a, X a^2) * V G + (∑' a, T a * U X a * core T X k a 0) ≤
      b*v G + t*V G := by
  have he : ∑' a, X a^2 = U X 0 := by simp only [U,sq,zero_add]
  rw [he]
  apply le_trans _ (add_le_add (mul_le_mul_left h.bubble (v G)) (mul_le_mul_left h.tri (V G)))
  rw [← ENNReal.tsum_mul_right]
  conv => lhs; lhs; rw [← tsum_ite_eq (0:Site d) (fun _ => U X 0 * V G)]
  conv => rhs; lhs; rw [← tsum_ite_eq (0:Site d) (fun _ => U X 0 * v G)]
  rw [← ENNReal.tsum_add,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a = 0
  · subst a; simp only [h.origin,one_mul,ite_true]
    rw [add_comm]
    exact add_le_add (mul_le_mul_right h.center _) le_rfl
  simp only [ha,ite_false,zero_add]
  exact mul_le_mul_right ((h.straight a).trans (h.loss _)) _

end Input

end C710.HKS.Ends
