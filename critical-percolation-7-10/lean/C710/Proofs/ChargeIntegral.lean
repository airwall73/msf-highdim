module

public import C710.Proofs.HighEnvelope
public import C710.Proofs.TruncatedGap

@[expose] public section


/-! A radial majorant with finite integral on the normalized box. -/
noncomputable section
namespace C710.Deconvolution.Jet

open MeasureTheory Set Filter Lace

variable {d j : ℕ} {s L : ℝ} {f : Site d → ℝ}

def base (k : Frequency d) := 1 + frequencyNorm k ^ (-((d:ℝ)-1/8))

/-- D08 and D12, lines 381–387 and 397–399. The radial part of the
charge is integrable independently of the truncation scale. -/
theorem base_integrable (hd : 7 ≤ d) : Integrable (base (d := d)) (torusMeasure d) := by
  let a := (d:ℝ)-1/8
  have hd' : (7:ℝ) ≤ d := by exact_mod_cast hd
  have hi : IntegrableOn (fun k : Frequency d => ‖k‖ ^ (-a))
      (Metric.ball 0 (Real.pi+1)) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := a)
      (by simp [Frequency]; omega) ?_ ?_ ?_
    · rw [show Module.finrank ℝ (Frequency d) = d by simp [Frequency]]
      unfold a
      linarith
    · exact Eventually.of_forall fun k => by rw [one_mul,Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  have hbox : torusBox d ⊆ Metric.ball 0 (Real.pi+1) := by
    intro k hk
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr
      fun i => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hk.1 i,hk.2 i⟩) (by linarith)
  have hh : Integrable (fun k : Frequency d => ‖k‖ ^ (-a)) (torusMeasure d) :=
    (hi.mono_set hbox).smul_measure
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  unfold base
  refine (integrable_const 1).add (g := fun k : Frequency d => frequencyNorm k ^ (-((d:ℝ)-1/8))) ?_
  apply hh.mono' (Measurable.aestronglyMeasurable (by unfold frequencyNorm; fun_prop))
  filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
  have hr := (norm_pos_iff.mpr hk.2).trans_le (Marked.norm_le k)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hk.2) (Marked.norm_le k) (by linarith)

end C710.Deconvolution.Jet
