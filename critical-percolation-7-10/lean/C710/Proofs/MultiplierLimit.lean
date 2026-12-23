module

public import C710.Proofs.StrongLimit

@[expose] public section

/-! D04 for all spatial truncations and their common limit. -/

noncomputable section
namespace C710.Deconvolution

open MeasureTheory Filter Topology Lace

variable {d j : ℕ} {s : ℝ} {f : Site d → ℝ}

theorem box_limit (d : ℕ) : Tendsto (box d) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  apply (eventually_all_finset t).mpr
  intro x _
  filter_upwards [eventually_ge_atTop ‖x‖] with L hL
  simpa [box,Metric.mem_closedBall] using hL

/-- D04, lines 348–355. Uniform L^q bound and strong convergence for
the jth directional derivative of the truncated Fourier series. -/
theorem multiplier_limit (hj : 3 ≤ j) (hs : (j:ℝ) ≤ s) (hm : Moment f (9/4) 1)
    (hw : weightedLp f s) (i : Fin d) :
    let q := exponent s j
    let a := multiplier i j f
    let B := (∑' x, ‖a x‖ ^ inputPower s j) ^ (1-q⁻¹)
    (∀ L : ℝ, HY.mass q (series (box d L) a) ^ q⁻¹ ≤ B) ∧
    ∃ g : Frequency d → ℂ, MemLp g (ENNReal.ofReal q) (torusMeasure d) ∧
      Tendsto (fun L => eLpNorm (series (box d L) a - g) (ENNReal.ofReal q) (torusMeasure d))
        atTop (𝓝 0) ∧ HY.mass q g ^ q⁻¹ ≤ B := by
  obtain ⟨_,_,hq,hp,_,hc⟩ := cost_bounds hj hs
  have he : inputPower s j * (1-(exponent s j)⁻¹) = 1 := by simpa [exponent] using hc
  have ha := multiplier_summable hj hs hm hw i
  obtain ⟨g,hg,ht,hb⟩ := HY.strong_limit hp hq he ha
  refine ⟨fun L => ?_,g,hg,ht.comp (box_limit d),hb⟩
  exact (HY.finite _ _ hp hq (mul_inv_cancel₀ (by linarith)) he).trans
    (Real.rpow_le_rpow (by positivity) (ha.sum_le_tsum _ fun x _ => by positivity)
      (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (by linarith)).le))

end C710.Deconvolution
