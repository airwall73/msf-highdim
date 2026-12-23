module

public import Insertion.FirstCost

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–501. Exchange the ends for the second displacement. -/
noncomputable section
namespace C710.HKS.Ends
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G : ℝ≥0∞}

def price (G : ℝ≥0∞) :=
  v G + P G + (P G + ((H*L G + H*L G)*4 + H*(H*(V G*2))))

namespace Input
variable (h : Input T X k G)
include h

theorem interaction :
    extra T X (fun a u => extra T X (fun q y => core T X k (a+q) (u+y))) ≤
      (H*L G + H*L G)*4 + H*(H*(V G*2)) := by
  have hl (a u q y : Site d) : core T X k (a+q) (u+y) ≤
      (w k u * conv T X (a+q) + w k y * conv T X (a+q)) * 4 + V G * 2 := by
    apply (turn T X k _ _).trans
    apply (mul_le_mul_right (add_le_add
      (mul_le_mul_right (split_loss k u y).2 (conv T X (a+q)))
      ((h.straight _).trans (h.loss _))) 2).trans_eq
    ring
  refine (extra_mono (fun a u => extra_mono (hl a u))).trans ?_
  simp only [extra_add,extra_scale]
  rw [← mul_assoc H (V G),← mul_assoc H (H*V G)]
  apply add_le_add _ (mul_le_mul_left ((extra_mono (fun _ _ => h.mass (V G))).trans (h.mass _)) 2)
  apply mul_le_mul_left
  apply add_le_add
  · rw [exchange]
    refine (extra_mono fun a _ => ?_).trans (h.mass (L G))
    simpa only [add_comm a] using h.wave a
  exact (extra_mono fun a _ => h.wave a).trans (h.mass _)

theorem both : act T (act T (core T X k)) 0 0 ≤ price G := by
  have hp := peel h.origin h.even h.first
  apply (hp _ 0 0).trans
  simp only [zero_add]
  apply add_le_add
  · have hz := hp (core T X k) 0 0
    simp only [zero_add] at hz
    exact hz.trans (add_le_add h.center h.end_cost)
  refine (extra_mono fun a u => hp (core T X k) a u).trans ?_
  rw [extra_add]
  exact add_le_add h.end_cost h.interaction

end Input

end C710.HKS.Ends
