module

public import C710.Proofs.EndpointStep
public import C710.Proofs.Wrap

@[expose] public section


/-! Turning the weighted L¹ bound into the annular little-o. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}

variable {U : Frequency d → ℂ} {Z : Frequency d → ℝ}

/-- D12, lines 395–401. Integrability up to order d−2 follows from
the weighted majorant since the box is bounded. -/
theorem unweight (hd : 7 ≤ d) (hu : AEStronglyMeasurable U (torusMeasure d))
    (hz : Integrable Z (torusMeasure d))
    (h : ∀ᵐ k ∂torusMeasure d, ‖U k‖ ≤ frequencyNorm k^m * Z k) :
    Integrable U (torusMeasure d) := by
  apply (hz.norm.const_mul ((d * Real.pi)^m)).mono' hu
  filter_upwards [h,Torus.almost_everywhere_box d (by omega)] with k hk hk'
  have hr := (frequency_le (by omega) k).trans
    (mul_le_mul_of_nonneg_left (radius hk'.1) (Nat.cast_nonneg _))
  exact hk.trans ((mul_le_mul_of_nonneg_left (le_abs_self (Z k))
    (pow_nonneg (show 0 ≤ frequencyNorm k from Real.sqrt_nonneg _) _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr _) (abs_nonneg _)))

/-- D13, lines 401–404. For the shrinking shell 1/L ≤ r ≤ 2/L the
normalized integrand vanishes eventually and is dominated by 2^m |Z|. -/
theorem annular (hd : 7 ≤ d) (hu : AEStronglyMeasurable U (torusMeasure d))
    (hz : Integrable Z (torusMeasure d))
    (h : ∀ᵐ k ∂torusMeasure d, ‖U k‖ ≤ frequencyNorm k^m * Z k) :
    Annular U m := by
  let D (L : ℝ) := fun k => L^m * (shell L).indicator (fun k => ‖U k‖) k
  have he : Tendsto (fun L => ∫ k, D L k ∂torusMeasure d) atTop
      (𝓝 (∫ _k, (0:ℝ) ∂torusMeasure d)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun k => 2^m * ‖Z k‖)
    · exact .of_forall fun L => (hu.norm.indicator (shell_measurable _ _)).const_mul _
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
      filter_upwards [h] with k hk
      unfold D
      by_cases hs : k ∈ shell L
      · rw [Set.indicator_of_mem hs,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        have hr : 0 ≤ frequencyNorm k := Real.sqrt_nonneg _
        have hr' := (le_div_iff₀ hL).mp ((mem_shell hL).mp hs).2
        apply (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ L^m)).trans
        rw [← mul_assoc,← mul_pow,mul_comm L]
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr' _) (abs_nonneg _))
      · rw [Set.indicator_of_notMem hs,mul_zero,norm_zero]
        positivity
    · exact hz.norm.const_mul _
    filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
    apply tendsto_const_nhds.congr'
    have hr := (norm_pos_iff.mpr hk.2).trans_le (Marked.norm_le k)
    filter_upwards [eventually_gt_atTop (2/frequencyNorm k),
      eventually_gt_atTop (0:ℝ)] with L hl hL
    have hn : k ∉ shell L := by
      intro h'
      have hh := (le_div_iff₀ hL).mp ((mem_shell hL).mp h').2
      linarith [(div_lt_iff₀ hr).mp hl]
    simp [D,hn]
  simpa only [Annular,D,integral_const_mul,integral_indicator (shell_measurable _ _),integral_zero]
    using he

end C710.Deconvolution.Endpt
