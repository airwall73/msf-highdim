module

public import Insertion.GapColumn

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. The terminal cosine estimate before the last intact pair. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends

def loss (T X : PositiveKernel d) (k : Frequency d) (n : ℕ) (a : Pair d) :=
  ∑' x, chain T X n a x * w k (x-a.1)

theorem end_eq (ht : ∀ i, T (-i) = T i) (X : PositiveKernel d) (k : Frequency d) (a : Pair d) :
    loss T X k 0 a = act T (core T X k) (sep a) 0 := by
  have he (x : Site d) : chain T X 0 a x =
      ∑' b, ∑' r, tri T b r * (T (x-(a.1+r)) * X (sep a+b-(x-(a.1+r)))) := by
    rw [chain,← (leave x).tsum_eq,ENNReal.tsum_prod']
    refine tsum_congr fun b => tsum_congr fun r => ?_
    simp only [first,triangle,leave,Equiv.coe_fn_mk,tri,sep,
      show a.1-(x-r) = -(x-(a.1+r)) by abel,
      show a.2-(x-r-b) = a.2-a.1+b-(x-(a.1+r)) by abel,
      show x-(x-r-b) = b+r by abel,sub_sub_cancel,ht]
    ac_rfl
  simp only [loss,he,act,zero_add,← ENNReal.tsum_mul_right,mul_assoc]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [← (Equiv.addLeft (a.1+r)).tsum_eq]
  simp only [Equiv.coe_addLeft,add_sub_cancel_left,core,mul_assoc,
    show ∀ m : Site d, a.1+r+m-a.1 = r+m from fun m => by abel]

theorem base (ht : ∀ i, T (-i) = T i) (h : Input T X k G) (a : Pair d) :
    loss T X k 0 a ≤ ENNReal.ofReal (101/1000)*G := by
  rw [end_eq ht]
  apply (peel h.origin h.even h.first _ _ _).trans
  simp only [zero_add]
  have hs (q y : Site d) : core T X k (sep a+q) y ≤
      (w k y * conv T X (sep a+q) + V G) * 2 := by
    apply (turn _ _ _ _ _).trans
    rw [mul_comm 2,mul_comm (w k y)]
    exact mul_le_mul_left (add_le_add le_rfl ((h.straight _).trans (h.loss _))) _
  apply (add_le_add ((h.straight _).trans (h.loss _)) (extra_mono hs)).trans
  rw [extra_scale,extra_add]
  apply (add_le_add le_rfl (mul_le_mul_left (add_le_add (h.wave _) (h.mass _)) _)).trans
  have hh : V G + (L G + H * V G)*2 = (V 1 + (L 1 + H * V 1)*2)*G := by
    unfold L v V; ring
  rw [hh]
  apply mul_le_mul_left
  unfold L H v V r t b
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul]
  norm_num

end C710.HKS.Gap
