module

public import C710.Proofs.SlopeBound

@[expose] public section


/-! The two limit operations in the weak derivative argument of §2.4. -/

noncomputable section
namespace C710.Deconvolution

open MeasureTheory Filter Set
open scoped Topology

variable {d : ℕ} {F : Frequency d → ℂ} {m : ℕ}

/-- D13, lines 401–404. Annular L¹ little-o at inverse radius L.
For order j the remaining number of derivatives is m=d−2−j. -/
def Annular (F : Frequency d → ℂ) (m : ℕ) : Prop :=
  Tendsto (fun L : ℝ => L^m * ∫ k in shell L, ‖F k‖ ∂torusMeasure d) atTop (𝓝 0)

def weight (φ : Frequency d → ℝ) (F : Frequency d → ℂ) (k : Frequency d) :=
  (φ k : ℂ) * F k

/-- WEAK, lines 401–405. A bounded cutoff tends to one almost everywhere.
Use L¹ domination on the normalized torus for each inverse mode. -/
theorem remove_cutoff (hd : 7 ≤ d) (b : Cutoff d) (h : Integrable F (torusMeasure d))
    (x : Site d) :
    Tendsto (fun L => inverseCoeff (weight (b.χ L) F) x) atTop (𝓝 (inverseCoeff F x)) := by
  unfold inverseCoeff
  apply tendsto_integral_filter_of_dominated_convergence (fun k => ‖F k‖)
  · exact Eventually.of_forall fun L =>
      (((Complex.continuous_ofReal.comp (b.cont L)).aestronglyMeasurable.mul h.aestronglyMeasurable).mul
        (mode_continuous x).aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
    change ‖(b.χ L k : ℂ) * F k * mode x k‖ ≤ _
    rw [norm_mul,mode_norm,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (b.bound L hL k hk.1)
  · exact h.norm
  filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
  have ht := Lace.frequency_pos hk.2
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2 / frequencyNorm k),eventually_ge_atTop (1:ℝ)]
    with L hL hL'
  have he := b.outer L hL' k hk.1 ((div_le_iff₀ (by linarith : 0 < L)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ ht).mp hL))
  simp only [weight,he,Complex.ofReal_one,one_mul]

/-- WEAK, lines 401–405. The derivative of the cutoff costs at most
C L on the shell and vanishes elsewhere. -/
theorem shell_error (h : Integrable F (torusMeasure d)) (i : Fin d) (x : Site d)
    {C L : ℝ} (hC : ∀ k, |slope i L k| ≤ C*L) :
    ‖inverseCoeff (weight (slope i L) F) x‖ ≤
      C * (L * ∫ k in shell L, ‖F k‖ ∂torusMeasure d) := by
  apply (mode_bound _ _).trans
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := shell L)
      (f := fun k => ‖weight (slope i L) F k‖) (fun k hk => by simp [weight,off_shell i hk]),
    ← mul_assoc,← integral_const_mul]
  have hi := h.bdd_mul (c := C*L) (Complex.continuous_ofReal.comp
      (slope_continuous i L)).aestronglyMeasurable
    (Eventually.of_forall fun k => by simpa using hC k)
  apply integral_mono hi.norm.integrableOn ((h.norm.const_mul _).integrableOn)
  intro k
  change ‖(slope i L k : ℂ) * F k‖ ≤ C*L*‖F k‖
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)

/-- WEAK, lines 401–405. Each error tends to zero, even when only
one derivative remains. -/
theorem error_limit (h : Integrable F (torusMeasure d)) (hm : 1 ≤ m)
    (ha : Annular F m) (i : Fin d) (x : Site d) :
    Tendsto (fun L => inverseCoeff (weight (slope i L) F) x) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := slope_bound d
  unfold Annular at ha
  have ht := ha.const_mul C
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  refine (shell_error h i x (hb L hL i)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => norm_nonneg _)
  simpa only [pow_one] using pow_le_pow_right₀ hL hm

end C710.Deconvolution
