module

public import C710.Proofs.EndpointStep
public import C710.Proofs.Directional

@[expose] public section


/-! Integration by parts for arbitrary admissible punctured tests.
Only the boundary values in one fixed fundamental box are needed. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Real Set

variable {d : ℕ} {i : Fin d} {F G : Frequency d → ℂ}

theorem box_mean (hg' : Continuous G)
    (hf : ∀ k : Frequency d, k i = 0 → F (k + Pi.single i π) = F (k + Pi.single i (-π)))
    (hd : ∀ k t, HasDerivAt (Jet.line i k F) (G (k + Pi.single i t)) t) :
    (∫ k, G k ∂torusMeasure d) = 0 := by
  have hline (k : Frequency d) (hk : k i = 0) :
      (∫ t in Icc (-π) π, G (k + Pi.single i t)) = 0 := by
    have hc := hg'.comp (Jet.path_smooth i k).continuous
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd k t)
        (hc.intervalIntegrable _ _)]
    exact sub_eq_zero.mpr (hf k hk)
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    let μ : Fin (d+1) → Measure ℝ := fun _ => volume.restrict (Icc (-π) π)
    have hμ : volume.restrict (torusBox (d+1)) = Measure.pi μ := by
      rw [torusBox,← pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
    have hg : Integrable G (Measure.pi μ) := by
      rw [← hμ]
      exact hg'.continuousOn.integrableOn_compact isCompact_Icc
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
      hline _ (by simp)
    simp [he]

theorem shift_deriv {φ ψ : Frequency d → ℝ}
    (h : ∀ k, HasDerivAt (fun t : ℝ => φ (k + Pi.single i t)) (ψ k) 0)
    (k : Frequency d) (t : ℝ) :
    HasDerivAt (fun u : ℝ => φ (k + Pi.single i u)) (ψ (k + Pi.single i t)) t := by
  have hh := h (k + Pi.single i t)
  have he : HasDerivAt (fun u : ℝ => φ (k + Pi.single i t + Pi.single i u))
      (ψ (k + Pi.single i t)) (t-t) := by simpa using hh
  have hf := he.comp (h := fun u => u - t) t ((hasDerivAt_id' t).sub_const t)
  have hx (u : ℝ) : k + Pi.single i t + Pi.single i (u - t) = k + Pi.single i u := by
    ext l
    by_cases hl : l = i <;> simp [hl]
  simpa only [Function.comp_def,hx,mul_one] using hf

/-- D12, lines 399–401. Every classical periodic step satisfies the
punctured test, including the boundary contribution of the test derivative. -/
theorem test (h : PeriodicStep i F G) : Punctured i F G := by
  intro φ ψ hφ hψ hface hd _ x
  let z := Complex.I * (x i : ℂ)
  let A := fun k => weight φ G k * mode x k
  let B := fun k => weight φ F k * mode x k
  let C := fun k => weight ψ F k * mode x k
  have ca : Continuous A := ((Complex.continuous_ofReal.comp hφ).mul h.next).mul (mode_continuous x)
  have cb : Continuous B := ((Complex.continuous_ofReal.comp hφ).mul h.continuous).mul (mode_continuous x)
  have cc : Continuous C := ((Complex.continuous_ofReal.comp hψ).mul h.continuous).mul (mode_continuous x)
  have he : (∫ k, A k - B k * z + C k ∂torusMeasure d) = 0 := by
    refine box_mean (F := B) (i := i) ((ca.sub (cb.mul continuous_const)).add cc) ?_ ?_
    · intro k hk
      simp only [B,weight,hface k hk,h.faces k,mode_faces]
    intro k t
    have he := (shift_deriv hd k t).ofReal_comp.mul ((h.test x).deriv k t)
    unfold Jet.line B A C weight z
    convert he using 1
    · funext u
      simp [mul_assoc]
    · ring
  have hi := Torus.integrable_continuous ca
  have hj := (Torus.integrable_continuous cb).mul_const z
  rw [integral_add (f := fun k => A k - B k * z) (hi.sub hj) (Torus.integrable_continuous cc),
    integral_sub hi hj,integral_mul_const,mul_comm _ z] at he
  change (∫ k, A k ∂torusMeasure d) = z * (∫ k, B k ∂torusMeasure d) - ∫ k, C k ∂torusMeasure d
  linear_combination he

end C710.Deconvolution.Endpt
