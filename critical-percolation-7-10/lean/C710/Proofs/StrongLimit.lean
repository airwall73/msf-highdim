module

public import C710.Proofs.SequenceInterpolation
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section


/-! Strong convergence of the high derivative polynomials. -/
noncomputable section
namespace C710.Deconvolution.HY

open MeasureTheory Finset Filter Topology Complex.HadamardThreeLines
open scoped ComplexConjugate

variable {d : ℕ} {p q : ℝ} {z : ℂ} {g : Frequency d → ℂ}
open scoped ENNReal
variable {a : Site d → ℂ}

theorem series_mem (t : Finset (Site d)) (a : Site d → ℂ) (q : ℝ) :
    MemLp (series t a) (ENNReal.ofReal q) (torusMeasure d) := by
  apply MemLp.of_bound (series_cont t a).aestronglyMeasurable (∑ x ∈ t, ‖a x‖)
  refine ae_of_all _ fun k => (norm_sum_le _ _).trans (sum_le_sum ?_)
  exact fun x _ => by rw [norm_mul,unit_mode,mul_one]

theorem real_norm (hq : 0 < q) (hg : MemLp g (ENNReal.ofReal q) (torusMeasure d)) :
    (eLpNorm g (ENNReal.ofReal q) (torusMeasure d)).toReal = mass q g ^ q⁻¹ := by
  rw [hg.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal (by
      exact Real.rpow_nonneg (integral_nonneg fun k => by positivity) _)]
  rfl

/-- D04, lines 348–355. The directed net over all finite supports
converges strongly. This also fixes the meaning of the untruncated series. -/
theorem strong_limit (hp : 0 < p) (hq : 2 < q) (hc : p*(1-q⁻¹) = 1)
    (ha : Summable fun x => ‖a x‖ ^ p) :
    ∃ g : Frequency d → ℂ, MemLp g (ENNReal.ofReal q) (torusMeasure d) ∧
      Tendsto (fun t => eLpNorm (series t a - g) (ENNReal.ofReal q) (torusMeasure d))
        atTop (𝓝 0) ∧ mass q g ^ q⁻¹ ≤ (∑' x, ‖a x‖ ^ p) ^ (1-q⁻¹) := by
  have hq' : 0 < q := by linarith
  have h1 : 0 < 1-q⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let P := fun t => (series_mem t a q).toLp (series t a)
  let W := fun x => ‖a x‖ ^ p
  have hall (t) := finite t a hp hq (mul_inv_cancel₀ hq'.ne') hc
  have hC : CauchySeq P := by
    apply cauchySeq_of_le_tendsto_0'
      (fun t => ((∑' x, W x) - ∑ x ∈ t, W x) ^ (1-q⁻¹))
    · intro t u htu
      have he : series u a - series t a = series (u \ t) a := by
        funext k
        exact (sum_sdiff_eq_sub htu).symm
      unfold P
      rw [dist_comm,dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp,
        real_norm hq' ((series_mem u a q).sub (series_mem t a q)),he]
      apply (hall _).trans
      apply Real.rpow_le_rpow (by positivity) _ h1.le
      rw [sum_sdiff_eq_sub htu]
      exact sub_le_sub (ha.sum_le_tsum u (fun _ _ => by positivity)) le_rfl
    · have h : Tendsto (fun t : Finset (Site d) => (∑' x, W x) - ∑ x ∈ t, W x)
          atTop (𝓝 0) := by simpa [W] using (tendsto_const_nhds (x := ∑' x, W x)).sub ha.hasSum
      simpa [Real.zero_rpow h1.ne'] using h.rpow_const (p := 1-q⁻¹) (Or.inr h1.le)
  obtain ⟨G,hG⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨G,(Lp.memLp G),?_,?_⟩
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun t => series t a)
      (fun t => series_mem t a q) G (Lp.memLp G)).mp
    simpa using hG
  · rw [← real_norm hq' (Lp.memLp G),← Lp.norm_def]
    refine le_of_tendsto hG.norm (.of_forall fun t => ?_)
    unfold P
    rw [Lp.norm_toLp, real_norm hq' (series_mem t a q)]
    exact (hall t).trans (Real.rpow_le_rpow (by positivity)
      (ha.sum_le_tsum t (fun _ _ => by positivity)) h1.le)

end C710.Deconvolution.HY
