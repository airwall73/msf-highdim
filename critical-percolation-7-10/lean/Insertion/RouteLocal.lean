module

public import Insertion.GapRoutes
public import Insertion.BackEnd

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. From the two orientations to the local cosine bounds. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends
variable {D : PositiveKernel d}

theorem Routes.short (f : Routes T X k G) (h : Lines T X D k G) (a : Pair d) :
    loss T X k 1 a ≤ ENNReal.ofReal (73/1000)*G := by
  have main (b : Pair d) (x : Site d) :
      Blocks.pair T T X a b * chain T X 0 b x * w k (x-a.1) ≤
        2 * (Blocks.pair T T X a b * w k (b.2-a.1) * chain T X 0 b x +
          Blocks.pair T T X a b * (chain T X 0 b x * w k (x-b.2))) := by
    have hl := (split_loss k (x-b.2) (b.2-a.1)).2
    rw [sub_add_sub_cancel] at hl
    refine (mul_le_mul_right hl (Blocks.pair T T X a b * chain T X 0 b x)).trans_eq ?_
    simp only [mul_add]
    ac_rfl
  obtain ⟨F,hF,hf⟩ := profile h.flipT h.total (h.triangle 0) 0
  rw [pow_zero,mul_one] at hF
  have he : chain T X 1 = fun a x => ∑' b, Blocks.pair T T X a b * chain T X 0 b x := rfl
  simp only [loss,he,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply (ENNReal.tsum_le_tsum fun b => ENNReal.tsum_le_tsum (main b)).trans
  simp only [ENNReal.tsum_mul_left,ENNReal.tsum_add,hf]
  have hr := ENNReal.tsum_le_tsum fun b =>
    mul_le_mul_right (back_end h.flipT h.toInput h.mixed b) (Blocks.pair T T X a b)
  rw [ENNReal.tsum_mul_right] at hr
  apply (mul_le_mul_right (add_le_add ((f.pay a F).trans (mul_le_mul_left hF _))
    (hr.trans (mul_le_mul_left (h.total a) _))) _).trans
  rw [← mul_assoc,← mul_assoc rate,← add_mul,← mul_assoc]
  apply mul_le_mul_left
  unfold forwardCap cost rate Ordinary.rate Ordinary.U
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul]
  norm_num

theorem Routes.jump (f : Routes T X k G) (h : Lines T X D k G) (a : Pair d) (q : Site d) :
    (∑' c, two T X a c * w k (c.1-a.1) * conv T X (sep c-q)) ≤
      ENNReal.ofReal (85/10^5)*G := by
  have main (b c : Pair d) :
      Blocks.pair T T X a b * Blocks.pair T T X b c * w k (c.1-a.1) * conv T X (sep c-q) ≤
        cost 3 * (Blocks.pair T T X a b * w k (b.2-a.1) *
          (Blocks.pair T T X b c * conv T X (sep c-q))) +
        cost (3/2) * (Blocks.pair T T X a b *
          (Blocks.pair T T X b c * w k (c.1-b.2) * conv T X (sep c-q))) := by
    have hl := split_three k (b.2-a.1) (c.1-b.2)
    rw [add_comm,sub_add_sub_cancel] at hl
    refine (mul_le_mul_left (mul_le_mul_right hl
      (Blocks.pair T T X a b * Blocks.pair T T X b c)) _).trans_eq ?_
    rw [mul_add,add_mul]
    congr 1 <;> ac_rfl
  simp only [two,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply (ENNReal.tsum_le_tsum fun b => ENNReal.tsum_le_tsum (main b)).trans
  simp only [ENNReal.tsum_add,ENNReal.tsum_mul_left,unroll h.flipT]
  have hr := ENNReal.tsum_le_tsum fun b =>
    mul_le_mul_right (f.back b q) (Blocks.pair T T X a b)
  rw [ENNReal.tsum_mul_right] at hr
  apply (add_le_add (mul_le_mul_right ((f.pay a _).trans (mul_le_mul_left (h.follow_mass q) _)) _)
    (mul_le_mul_right (hr.trans (mul_le_mul_left (h.total a) _)) _)).trans
  simp only [← mul_assoc,← add_mul]
  apply mul_le_mul_left
  unfold forwardCap reverseCap rate Ordinary.rate cost
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul]
  norm_num

theorem Routes.local_tests (f : Routes T X k G) (h : Lines T X D k G) :
    Local T X k G := ⟨f.short h, f.jump h⟩

end C710.HKS.Gap
