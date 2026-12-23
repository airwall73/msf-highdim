module

public import Insertion.EndPrices

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–501. Price the two ends and their interaction. -/
noncomputable section
namespace C710.HKS.Ends
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G : ℝ≥0∞}

namespace Input
variable (h : Input T X k G)
include h

theorem end_cost : extra T X (core T X k) ≤ P G := by
  let Y := core T X k
  let R := conv T X
  have first (a : Site d) :
      X a^2 * (Y a 0 + Y a (-a)) ≤ l*(X a^2*w k a) + 2*(X a^2*V G) := by
    apply (mul_le_mul_right (add_le_add ((h.straight a).trans (h.loss _))
      (h.diagonal a)) (X a^2)).trans_eq
    ring
  have next (a : Site d) : T a * (∑' u, X u * X (a+u) * Y a u) ≤
      2 * (T a * (M X k a * R a)) + 2 * (T a * U X a * Y a 0) := by
    unfold M U
    simp only [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right,← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun u => ?_
    apply (mul_le_mul_right (mul_le_mul_right (turn T X k a u) (X u*X (a+u))) (T a)).trans_eq
    unfold Y R
    ring
  have hl := ENNReal.tsum_le_tsum fun a => add_le_add (first a) (next a)
  apply hl.trans
  simp only [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  apply le_trans _ (add_le_add (mul_le_mul_right h.square_cost l)
    (mul_le_mul_right (add_le_add (h.marked 0) h.compensate) 2))
  simp only [zero_add,Y,R]
  exact le_of_eq (by ring)

end Input

def density (T X : PositiveKernel d) (a u : Site d) :=
  ((if u = 0 then X a ^ 2 else 0) + (if u = -a then X a ^ 2 else 0)) +
    T a * (X u * X (a+u))

theorem density_eq (f : Test d) : extra T X f =
    ∑' z : Pair d, density T X z.1 z.2 * f z.1 z.2 := by
  rw [ENNReal.tsum_prod']
  simp only [density,extra,add_mul,ite_mul,zero_mul,ENNReal.tsum_add,tsum_ite_eq,
    mul_add,mul_assoc (T _),ENNReal.tsum_mul_left]

theorem exchange (f : Site d → Site d → Test d) :
    extra T X (fun a u => extra T X (f a u)) =
      extra T X (fun a u => extra T X (fun q y => f q y a u)) := by
  simp only [density_eq,← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_congr fun u => mul_left_comm _ _ _

end C710.HKS.Ends
