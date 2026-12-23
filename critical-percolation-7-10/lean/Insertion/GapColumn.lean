module

public import Insertion.GapTransfer

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. A column bound for any number of intact pairs. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

def transfer (T X F : PositiveKernel d) (a : Site d) :=
  ∑' y, link T a y * conv F (conv T X) y

theorem enter_gap (ht : ∀ x, T (-x) = T x) (X F : PositiveKernel d) (a : Pair d) :
    (∑' b, first T X a b * F (sep b)) = conv F (conv T X) (sep a) := by
  unfold sep
  rw [entering ht,conv_comm X,conv_assoc,conv_comm X]

theorem advance (ht : ∀ x, T (-x) = T x) (X F : PositiveKernel d) (a : Pair d) :
    (∑' c, pair T T X a c * conv F (conv T X) (sep c)) =
      conv (transfer T X F) (conv T X) (sep a) := by
  rw [← enter_gap ht]
  simp only [pair,← ENNReal.tsum_mul_right,mul_assoc]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro b
  rw [ENNReal.tsum_mul_left,step_eq]
  rfl

theorem column (ht : ∀ x, T (-x) = T x) (X : PositiveKernel d) (q : Site d) :
    (∑' a, ∑' y, link T a y * conv T X (y-q)) =
      ∑' c, pair T T X (atGap (-q)) c := by
  let F := fun z => ∑' y, link T z y
  have hc (b : Pair d) : (∑' c, Blocks.second T b c) = F (sep b) := by
    simpa only [mul_one,F] using step_eq (T := T) b (fun _ => 1)
  have he : (∑' c, pair T T X (atGap (-q)) c) =
      conv F (conv T X) (-q) := by
    unfold pair
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left,hc]
    rw [enter_gap ht]
    simp [sep,atGap]
  rw [he,ENNReal.tsum_comm,conv]
  rw [← (Equiv.neg (Site d)).tsum_eq (fun y => F y * conv T X (-q-y))]
  apply tsum_congr
  intro y
  simp only [Equiv.neg_apply,show -q- -y = y-q by abel]
  rw [ENNReal.tsum_mul_right]
  congr 1
  unfold F
  rw [← (Equiv.neg (Site d)).tsum_eq (fun a => link T (-y) a)]
  exact tsum_congr fun a => symmetric ht a y

theorem transfer_mass (ht : ∀ x, T (-x) = T x) (hr : ∀ a, ∑' c, pair T T X a c ≤ ρ)
    (F : PositiveKernel d) : (∑' a, transfer T X F a) ≤ (∑' i, F i) * ρ := by
  have hf (y) : conv F (conv T X) y = ∑' q, F q * conv T X (y-q) := rfl
  simp only [transfer,hf,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
  have he (a : Site d) :
      (∑' y, ∑' q, link T a y * (F q * conv T X (y-q))) =
      ∑' q, F q * ∑' y, link T a y * conv T X (y-q) := by
    rw [ENNReal.tsum_comm]
    simp only [← ENNReal.tsum_mul_left]
    exact tsum_congr fun q => tsum_congr fun y => mul_left_comm _ _ _
  simp_rw [he]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun q => ?_
  rw [ENNReal.tsum_mul_left,column ht]
  exact mul_le_mul_right (hr _) _

theorem profile (ht : ∀ x, T (-x) = T x) (hr : ∀ a, ∑' c, pair T T X a c ≤ ρ)
    (hU : convPow T 3 0 ≤ Ordinary.U) (n : ℕ) :
    ∃ F : PositiveKernel d, (∑' a, F a) ≤ Ordinary.U * ρ^n ∧
      ∀ a, (∑' x, chain T X n a x) = conv F (conv T X) (sep a) := by
  induction n with
  | zero =>
    refine ⟨bubble T,by simpa [bubble_sum ht] using hU,fun a => ?_⟩
    rw [Ordinary.terminal ht,conv_comm,conv_comm X]; rfl
  | succ n ih =>
    obtain ⟨F,hF,h⟩ := ih
    refine ⟨transfer T X F,(transfer_mass ht hr F).trans ?_,fun a => ?_⟩
    · rw [pow_succ,← mul_assoc]; exact mul_le_mul_left hF _
    simp only [chain]
    rw [ENNReal.tsum_comm,← advance ht]
    simp only [ENNReal.tsum_mul_left,h]

end C710.HKS.Gap
