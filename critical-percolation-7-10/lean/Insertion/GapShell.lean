module

public import Insertion.TwoLinks

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Put the starting triangle back without charging its unit term twice. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends

theorem wave_profile (h : Input T X k G) (F : PositiveKernel d) :
    extra T X (fun a u => w k u * conv F (conv T X) a) ≤ (∑' q, F q) * L G := by
  have he (z) : conv F (conv T X) z = ∑' q, F q * conv T X (z-q) := rfl
  simp only [density_eq,he,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun q => ?_
  apply le_trans _ (mul_le_mul_right (h.wave (-q)) (F q))
  rw [density_eq,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => le_of_eq ?_
  rw [show a.1-q = -q+a.1 by abel]
  ac_rfl

def whole (T X : PositiveKernel d) (k : Frequency d) (n : ℕ) :=
  ∑' x, (∑' a, triangle T 0 a * chain T X n a x) * w k x

theorem lift_cost (ht : ∀ i, T (-i) = T i) (h : Input T X k G)
    (hr : ∀ a, ∑' c, pair T T X a c ≤ ρ)
    (hU : convPow T 3 0 ≤ Ordinary.U) {n : ℕ} {B : ℝ≥0∞}
    (ih : ∀ a, loss T X k n a ≤ B) :
    whole T X k n ≤ B + (H * B + Ordinary.U * ρ^n * L G)*2 := by
  obtain ⟨F,hF,hf⟩ := profile ht hr hU n
  let Y := fun a u => ∑' x, chain T X n (u,a+u) x * w k x
  have he : whole T X k n = act T Y 0 0 := by
    simp only [whole,← ENNReal.tsum_mul_right,mul_assoc]
    rw [ENNReal.tsum_comm,← enter.tsum_eq,ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left,enter,Equiv.coe_fn_mk,act,Y,zero_add]
    refine tsum_congr fun a => tsum_congr fun u => ?_
    simp only [triangle,tri,zero_sub,ht,show u-(a+u) = -a by abel]
    ac_rfl
  have hw (a u) : Y a u ≤ (B + w k u * conv F (conv T X) a)*2 := by
    have hh := hf (u,a+u)
    simp only [sep,add_sub_cancel_right] at hh
    rw [← hh]
    apply le_trans _ (mul_le_mul_left (add_le_add (ih (u,a+u)) le_rfl) 2)
    simp only [Y,loss,← ENNReal.tsum_mul_left,← ENNReal.tsum_add,← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun x => ?_
    have hl := (split_loss k (x-u) u).2
    rw [sub_add_cancel] at hl
    refine (mul_le_mul_right hl (chain T X n (u,a+u) x)).trans_eq ?_
    ring
  rw [he]
  apply (peel h.origin h.even h.first _ _ _).trans
  simp only [zero_add]
  have hz : Y 0 0 ≤ B := by simpa only [Y,add_zero,loss,sub_zero] using ih (0,0)
  apply add_le_add hz
  apply (extra_mono hw).trans
  rw [extra_scale,extra_add]
  exact mul_le_mul_left (add_le_add (h.mass _) ((wave_profile h F).trans (mul_le_mul_left hF _))) _

end C710.HKS.Gap
