module

public import C710.Proofs.Truncation

@[expose] public section


/-! Integration by parts in one coordinate of the normalized torus. -/

noncomputable section
namespace C710.Deconvolution

open MeasureTheory Set Real
open scoped ENNReal

variable {d : ℕ} {i : Fin d} {F G : Frequency d → ℂ}

/-- D10, lines 379–381. A continuous derivative along i, with matching
face values of the primitive. Other partial derivatives are irrelevant. -/
structure PeriodicStep (i : Fin d) (F G : Frequency d → ℂ) : Prop where
  continuous : Continuous F
  next : Continuous G
  faces : ∀ k : Frequency d, F (k + Pi.single i π) = F (k + Pi.single i (-π))
  deriv : ∀ (k : Frequency d) (t : ℝ), HasDerivAt (fun r : ℝ => F (k + Pi.single i r)) (G (k + Pi.single i t)) t

/-- D10, lines 379–381. The coordinate integral is the difference
of two equal boundary values. -/
theorem PeriodicStep.line (h : PeriodicStep i F G) (k : Frequency d) :
    (∫ t in Icc (-π) π, G (k + Pi.single i t)) = 0 := by
  have hc : Continuous (fun t : ℝ => G (k + Pi.single i t)) := by
    apply h.next.comp
    apply continuous_pi
    intro j
    by_cases hj : j = i <;> simp [hj] <;> fun_prop
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h.deriv k t)
      (hc.intervalIntegrable _ _),h.faces k,sub_self]

/-- D10, lines 379–381. Fubini singles out an arbitrary coordinate
on the box, with normalized Lebesgue measure restored at the end. -/
theorem PeriodicStep.mean (h : PeriodicStep i F G) :
    (∫ k, G k ∂torusMeasure d) = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    let μ : Fin (d+1) → Measure ℝ := fun _ => volume.restrict (Icc (-π) π)
    have hμ : volume.restrict (torusBox (d+1)) = Measure.pi μ := by
      rw [torusBox,← pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
    have hg : Integrable G (Measure.pi μ) := by
      rw [← hμ]
      exact h.next.continuousOn.integrableOn_compact isCompact_Icc
    have hp := (measurePreserving_piFinSuccAbove μ i).symm
    have hf := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hg
    simp only [Function.comp_def] at hf
    rw [torusMeasure,integral_smul_measure,hμ,← hp.integral_comp', integral_prod_symm _ hf]
    have hh (y : Fin d → ℝ) (t : ℝ) :
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t,y) =
          (i.insertNth 0 y : Frequency (d+1)) + Pi.single i t := by
      change (i.insertNth t y : Frequency (d+1)) = _
      apply funext
      rw [i.forall_iff_succAbove]
      constructor
      · simp
      intro l
      simp [Fin.succAbove_ne]
    simp only [hh]
    have he (y : Fin d → ℝ) : (∫ t, G (i.insertNth 0 y + Pi.single i t) ∂μ i) = 0 :=
      h.line _
    simp [he]

end C710.Deconvolution
