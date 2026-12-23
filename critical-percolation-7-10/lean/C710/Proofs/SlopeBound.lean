module

public import C710.Proofs.SmoothShell

@[expose] public section


/-! Cutoff derivative supported on the shrinking shell in §2.4. -/

noncomputable section
namespace C710.Deconvolution

open MeasureTheory Real Set Filter
open scoped Topology

variable {d : ℕ} {L : ℝ} {k : Frequency d}

/-- WEAK, lines 401–405. Outside the transition region the derivative
of the smooth transition is zero by local constancy. -/
theorem off_transition {t : ℝ} (h : t ∉ Icc (0:ℝ) 1) :
    deriv smoothTransition t = 0 := by
  rcases not_and_or.mp h with h|h
  · have he : smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (not_le.mp h)] with u hu
      exact smoothTransition.zero_of_nonpos hu.le
    rw [he.deriv_eq,deriv_const]
  have he : smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [lt_mem_nhds (not_le.mp h)] with u hu
    exact smoothTransition.one_of_one_le hu.le
  rw [he.deriv_eq,deriv_const]

theorem off_shell (i : Fin d) (hk : k ∉ shell L) : slope i L k = 0 := by
  rw [slope,off_transition hk,zero_mul]

/-- WEAK, lines 401–405. The derivative costs one power of the
inverse radius, with a constant independent of the coordinate. -/
theorem slope_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L ≥ 1, ∀ i : Fin d, ∀ k, |slope i L k| ≤ C*L := by
  have hc := (@smoothTransition.contDiff 1).continuous_deriv le_rfl
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨2*|A|,by positivity,?_⟩
  intro L hL i k
  have h₀ : 0 < L := by linarith
  by_cases hk : k ∈ shell L
  · have hh : |deriv smoothTransition (param L k)| ≤ |A| :=
      (hA (param L k) hk).trans (le_abs_self _)
    have hi : |k i| ≤ 2/L := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm k i).trans
        ((Marked.norm_le k).trans ((mem_shell h₀).mp hk).2)
    rw [slope,abs_mul,abs_div,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg L),
      abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by norm_num : (0:ℝ) < 3)]
    calc
      _ ≤ |A| * (L^2 * (2*(2/L)) / 3) := by gcongr
      _ = |A| * (4*L/3) := by field_simp; ring
      _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg A) h₀.le]
  rw [off_shell i hk,abs_zero]
  positivity

end C710.Deconvolution
