module

public import Insertion.GapBase

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Peel two consecutive links in a cosine-weighted chain. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

def two (T X : PositiveKernel d) (a c : Pair d) :=
  ∑' b, pair T T X a b * pair T T X b c

theorem row (hr : ∀ a, ∑' c, pair T T X a c ≤ ρ) (a) : ∑' c, two T X a c ≤ ρ^2 := by
  unfold two
  rw [ENNReal.tsum_comm,sq]
  simp only [ENNReal.tsum_mul_left]
  apply (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (hr b) _).trans
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (hr a) _

theorem advance_two (T X : PositiveKernel d) (n : ℕ) (a : Pair d) (x : Site d) :
    chain T X (n+2) a x = ∑' c, two T X a c * chain T X n c x := by
  simp only [chain,two,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right,mul_assoc]
  exact ENNReal.tsum_comm

/-- Fixed positive diagram tests at lines 450–456, 491–506.
The first diagram ends after a single link. The second has two
links and a final pair of lines pinned at displacement q. -/
structure Local (T X : PositiveKernel d) (k : Frequency d) (G : ℝ≥0∞) : Prop where
  short : ∀ a, loss T X k 1 a ≤ ENNReal.ofReal (73/1000)*G
  jump : ∀ a q, (∑' c, two T X a c * w k (c.1-a.1) * conv T X (sep c-q)) ≤
    ENNReal.ofReal (85/10^5)*G

theorem Local.pay (h : Local T X k G) (a : Pair d) (F : PositiveKernel d) :
    (∑' c, two T X a c * w k (c.1-a.1) * conv F (conv T X) (sep c)) ≤
      (∑' q, F q) * (ENNReal.ofReal (85/10^5)*G) := by
  have he (z) : conv F (conv T X) z = ∑' q, F q * conv T X (z-q) := rfl
  simp only [he,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun q => ?_
  apply le_trans _ (mul_le_mul_right (h.jump a q) (F q))
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun c => (mul_left_comm _ _ _).le

theorem Local.iterate (h : Local T X k G)
    (ht : ∀ i, T (-i) = T i) (hr : ∀ a, ∑' c, pair T T X a c ≤ ρ)
    (hU : convPow T 3 0 ≤ Ordinary.U) {n : ℕ} {B : ℝ≥0∞}
    (ih : ∀ a, loss T X k n a ≤ B) (a) :
    loss T X k (n+2) a ≤
      ENNReal.ofReal (9/2) * (ρ^2*B) +
        ENNReal.ofReal (9/7) * (Ordinary.U * ρ^n * (ENNReal.ofReal (85/10^5)*G)) := by
  obtain ⟨F,hF,hf⟩ := profile ht hr hU n
  have main (c : Pair d) (x : Site d) :
      two T X a c * chain T X n c x * w k (x-a.1) ≤
      ENNReal.ofReal (9/2) * (two T X a c * (chain T X n c x * w k (x-c.1))) +
      ENNReal.ofReal (9/7) * (two T X a c * w k (c.1-a.1) * chain T X n c x) := by
    have hl := (split_loss k (x-c.1) (c.1-a.1)).1
    rw [sub_add_sub_cancel] at hl
    refine (mul_le_mul_right hl (two T X a c * chain T X n c x)).trans_eq ?_
    rw [mul_add]
    congr 1 <;> ac_rfl
  simp only [loss,advance_two T X n,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply (ENNReal.tsum_le_tsum fun c => ENNReal.tsum_le_tsum (main c)).trans
  have hq (c : Pair d) : ∑' x, chain T X n c x * w k (x-c.1) ≤ B := ih c
  simp only [ENNReal.tsum_add,ENNReal.tsum_mul_left,hf]
  apply add_le_add <;> apply mul_le_mul_right
  · apply (ENNReal.tsum_le_tsum fun c => mul_le_mul_right (hq c) _).trans
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left (row hr a) _
  exact (h.pay a F).trans (mul_le_mul_left hF _)

end C710.HKS.Gap
