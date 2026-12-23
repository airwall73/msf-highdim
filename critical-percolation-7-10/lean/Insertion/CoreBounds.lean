module

public import Insertion.FirstInputs

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–501. Pointwise cosine costs for the middle two lines. -/
noncomputable section
namespace C710.HKS.Ends
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G : ℝ≥0∞}

theorem w_zero (k : Frequency d) : w k 0 = 0 := by simp [w,weight,Symbol.phase]
theorem w_neg (k : Frequency d) (a : Site d) : w k (-a) = w k a := by
  simp [w,weight,Symbol.phase]

namespace Input
variable (h : Input T X k G)
include h

theorem straight (a : Site d) : core T X k a 0 ≤ M X k (-a) := by
  unfold core M
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [zero_add,show -a+u = -(a-u) by abel,h.even]
  by_cases hu : u = 0
  · simp [hu,w_zero]
  exact mul_le_mul_left (mul_le_mul_left (h.first u hu) _) _

theorem center : core T X k 0 0 ≤ v G := by
  simpa using (h.straight 0).trans (by simpa using h.originLoss : M X k (-0) ≤ v G)

theorem diagonal (a : Site d) : core T X k a (-a) ≤ V G + l*w k a := by
  unfold core
  rw [← (Equiv.subLeft a).tsum_eq]
  refine (le_trans ?_ (add_le_add (h.loss (-a)) (le_refl (l * w k a))))
  unfold M
  conv => rhs; rhs; rw [← tsum_ite_eq a (fun _ => l*w k a)]
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro u
  simp only [Equiv.subLeft_apply,sub_sub_cancel,show -a+(a-u) = -u by abel,w_neg,
    show -a+u = -(a-u) by abel,h.even]
  by_cases hu : u = a
  · subst u; simp only [sub_self,h.origin,one_mul,ite_true]
    exact (mul_le_mul_left (h.line _) _).trans (le_add_of_nonneg_left bot_le)
  rw [ite_eq_right hu,add_zero,mul_comm (X u)]
  exact mul_le_mul_left (mul_le_mul_left (h.first _ (sub_ne_zero.mpr (Ne.symm hu))) _) _

end Input

theorem turn (T X : PositiveKernel d) (k : Frequency d) (a u : Site d) :
    core T X k a u ≤ 2 * (conv T X a * w k u + core T X k a 0) := by
  simp only [core,conv,← ENNReal.tsum_mul_right,← ENNReal.tsum_add,← ENNReal.tsum_mul_left,zero_add]
  refine ENNReal.tsum_le_tsum fun m => ?_
  refine (mul_le_mul_right (split_loss k u m).2 (T m * X (a-m))).trans_eq ?_
  rw [mul_left_comm, mul_add (T m * X (a-m))]

end C710.HKS.Ends
