module

public import C710.Proofs.MultiplierLimit
public import C710.Proofs.PartsMode

@[expose] public section


/-! Identification of the strong limit at every Fourier mode. -/
noncomputable section
namespace C710.Deconvolution

open MeasureTheory Filter Topology Finset Lace

variable {d j : ℕ} {s : ℝ} {f : Site d → ℝ}

/-- D04, lines 348–355. The finite Fourier polynomial recovers
exactly the prescribed coefficient at every included site. -/
theorem finite_mode {t : Finset (Site d)} (a : Site d → ℂ) {x : Site d} (hx : x ∈ t) :
    inverseCoeff (series t a) x = a x := by
  have he (k : Frequency d) : series t a k * character (-k) x =
      ∑ y ∈ t, a y * character k (y-x) := by
    rw [series,sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_assoc,character,character,character,← Complex.exp_add]
    simp only [Pi.neg_apply,Pi.sub_apply,Int.cast_sub,neg_mul,mul_sub,sum_neg_distrib,
      sum_sub_distrib,Complex.ofReal_neg,Complex.ofReal_sub]
    congr 2
    ring
  simp_rw [inverseCoeff,he]
  rw [integral_finsetSum _ (fun y _ => Torus.integrable_continuous
    (by unfold character; fun_prop)),sum_eq_single_of_mem x hx]
  · simp [character,integral_const,probReal_univ]
  intro y _ hy
  rw [integral_const_mul,Torus.integral_character (sub_ne_zero.mpr hy),mul_zero]

/-- D04, lines 348–355. The untruncated L^q limit has the Fourier
coefficients of the jth weak derivative along coordinate i. -/
theorem multiplier_modes (hj : 3 ≤ j) (hs : (j:ℝ) ≤ s) (hm : Moment f (9/4) 1)
    (hw : weightedLp f s) (i : Fin d) :
    let q := exponent s j
    let a := multiplier i j f
    ∃ g : Frequency d → ℂ, MemLp g (ENNReal.ofReal q) (torusMeasure d) ∧
      Tendsto (fun L => eLpNorm (series (box d L) a - g) (ENNReal.ofReal q) (torusMeasure d))
        atTop (𝓝 0) ∧ HY.mass q g ^ q⁻¹ ≤ (∑' x, ‖a x‖ ^ inputPower s j) ^ (1-q⁻¹) ∧
      ∀ x, inverseCoeff g x = a x := by
  obtain ⟨g,hg,ht,hb⟩ := (multiplier_limit hj hs hm hw i).2
  refine ⟨g,hg,ht,hb,?_⟩
  intro x
  let a := multiplier i j f
  let U := fun L => series (box d L) a
  have hq : 1 ≤ ENNReal.ofReal (exponent s j) :=
    ENNReal.one_le_ofReal.mpr (by linarith [(cost_bounds hj hs).2.2.1])
  have hl : Tendsto (fun L => inverseCoeff (U L) x) atTop (𝓝 (inverseCoeff g x)) := by
    apply tendsto_integral_of_L1' (fun k => g k * mode x k)
      (F := fun L k => U L k * mode x k)
      (Eventually.of_forall fun L => Torus.integrable_continuous
        ((HY.series_cont (box d L) a).mul (mode_continuous x)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun L => ?_)
    refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le hq)
    apply eLpNorm_mono
    · exact ((HY.series_cont (box d L) a).mul (mode_continuous x)).aestronglyMeasurable.sub
        (hg.aestronglyMeasurable.mul (mode_continuous x).aestronglyMeasurable)
    intro k
    simp only [Pi.sub_apply,← sub_mul,norm_mul,mode_norm,mul_one,U,a]
    exact le_rfl
  apply tendsto_nhds_unique hl
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ‖x‖] with L hL
  exact (finite_mode a (show x ∈ box d L by simpa [box,Metric.mem_closedBall] using hL)).symm

end C710.Deconvolution
