module

public import Insertion.GapLines

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. The last triangle viewed from the second vertex. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends
variable {D : PositiveKernel d}

theorem back_eq (ht : ∀ i, T (-i) = T i) (hx : ∀ i, X (-i) = X i) (k : Frequency d) (a : Pair d) :
    (∑' x, chain T X 0 a x * w k (x-a.2)) = act T (core X T k) (sep a.swap) 0 := by
  have he (x : Site d) : chain T X 0 a x =
      ∑' b, ∑' r, tri T b r * (X (x-(a.2+r)) * T (sep a.swap+b-(x-(a.2+r)))) := by
    rw [chain,← ((leave x).trans (Equiv.prodComm _ _)).tsum_eq,ENNReal.tsum_prod']
    refine tsum_congr fun b => tsum_congr fun r => ?_
    simp only [first,triangle,Equiv.trans_apply,Equiv.prodComm_apply,leave,Equiv.coe_fn_mk,tri,sep,
      Prod.snd_swap,Prod.fst_swap,show a.2-(x-r) = -(x-(a.2+r)) by abel,
      show a.1-(x-r-b) = a.1-a.2+b-(x-(a.2+r)) by abel,
      show x-(x-r-b) = b+r by abel,show x-r-b-(x-r) = -b by abel,sub_sub_cancel,ht,hx]
    ac_rfl
  simp only [he,act,zero_add,← ENNReal.tsum_mul_right,mul_assoc]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [← (Equiv.addLeft (a.2+r)).tsum_eq]
  simp only [Equiv.coe_addLeft,add_sub_cancel_left,core,mul_assoc,
    show ∀ m : Site d, a.2+r+m-a.2 = r+m from fun m => by abel]

theorem back_end (ht : ∀ i, T (-i) = T i) (h : Input T X k G) (hm : ∀ z, conv (lost k X) T z ≤ mixedCap * G) (a : Pair d) :
    (∑' x, chain T X 0 a x * w k (x-a.2)) ≤ cost (127/100)*G := by
  have hi (z) : core X T k z 0 ≤ mixedCap * G := by
    apply le_trans _ (hm z)
    simp only [core,zero_add,w,conv,lost]
    exact ENNReal.tsum_le_tsum fun u => (mul_right_comm _ _ _).le
  rw [back_eq ht h.even]
  apply (peel h.origin h.even h.first _ _ _).trans
  simp only [zero_add]
  have hs (q y : Site d) : core X T k (sep a.swap+q) y ≤
      (w k y * conv T X (sep a.swap+q) + (mixedCap*G)) * 2 := by
    apply (turn _ _ _ _ _).trans
    rw [conv_comm X,mul_comm 2,mul_comm (w k y)]
    exact mul_le_mul_left (add_le_add le_rfl (hi _)) _
  apply (add_le_add (hi _) (extra_mono hs)).trans
  rw [extra_scale,extra_add]
  apply (add_le_add le_rfl (mul_le_mul_left (add_le_add (h.wave _) (h.mass _)) _)).trans
  have hh : (mixedCap*G) + (L G + H * (mixedCap*G))*2 = ((mixedCap*1) + (L 1 + H * (mixedCap*1))*2)*G := by
    unfold L v V; ring
  rw [hh]
  apply mul_le_mul_left
  unfold L H v V mixedCap cost r t b
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul]
  norm_num

end C710.HKS.Gap
