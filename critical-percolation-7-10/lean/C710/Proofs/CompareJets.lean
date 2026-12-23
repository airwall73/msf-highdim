module

public import C710.Proofs.NormalizedJets

@[expose] public section


/-! Cancellation of the common singular part at every derivative order. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
variable {a b : ℝ} {L : ℕ → ℝ} {W : Frequency d → ℝ} {P V : Values}

theorem distance {A B y z : ℝ} {u v t : ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h : ‖u - t‖ ≤ A*y) (h' : ‖v - t‖ ≤ B*z) :
    ‖u - v‖ ≤ (A+B)*(y+z) := by
  have he := norm_sub_le (u-t) (v-t)
  rw [sub_sub_sub_cancel_right] at he
  nlinarith [mul_nonneg hA hz,mul_nonneg hB hy]

/-- D11–D12, lines 395–401. If the common gain is small, subtract
the quotient recurrences. Otherwise the individual bounds suffice. -/
theorem compare {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : 0 < b) (c : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ} (i : Fin d) (k : Frequency d) (y z e a : ℝ)
      (q v q' v' : Values), j ≤ d-2 → 0 < frequencyNorm k →
      Bounds i k a c A b y q v → Bounds i k a c B e z q' v' →
      ‖q j - q' j‖ ≤ C * (y+z) := by
  let M := 2*(A+B)+2*|c|
  have hM : 0 ≤ M := by unfold M; positivity
  have hAB : A+B ≤ M := by unfold M; linarith [abs_nonneg c]
  obtain ⟨D,hD,hs⟩ := stability hb hM j
  refine ⟨D+M,by positivity,?_⟩
  intro d i k y z e a q v q' v' hj hr h h'
  have hy := h.nonnegative
  have hz := h'.nonnegative
  rcases le_total (y+z) 1 with hl|hl
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM)
      (add_nonneg hy hz) : D*(y+z) ≤ _)
    refine hs v q v' q' (y+z) (by positivity) h.gap ?_ ?_ ?_ ?_
    · intro l hlj
      have hld := hlj.trans hj
      exact (distance hA hB hy hz (h.num l hld) (h'.num l hld)).trans
        (mul_le_mul_of_nonneg_right hAB (by positivity))
    · intro l hlj
      have hld := hlj.trans hj
      exact (distance hA hB hy hz (h.diff l hld) (h'.diff l hld)).trans
        (mul_le_mul_of_nonneg_right hAB (by positivity))
    · intro l hlj
      refine (norm_le_norm_sub_add (v l) (symbol c i k l)).trans ?_
      apply (add_le_add (h.diff l (hlj.trans hj)) (symbol_bound hr c i l)).trans
      unfold M
      nlinarith
    · intro l hlj
      apply (h'.bound l (hlj.trans hj)).trans
      unfold M
      nlinarith [abs_nonneg c]
  · apply (norm_sub_le ..).trans
    refine (add_le_add (h.bound j hj) (h'.bound j hj)).trans ?_
    have h₁ : A*(1+y) ≤ (2*A)*(y+z) := by nlinarith
    have h₂ : B*(1+z) ≤ (2*B)*(y+z) := by nlinarith
    refine (add_le_add h₁ h₂).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold M; linarith [abs_nonneg c]) (by positivity)

end C710.Deconvolution.Endpt
