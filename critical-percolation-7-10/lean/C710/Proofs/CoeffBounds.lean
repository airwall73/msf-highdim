module

public import C710.Proofs.PartsMode
public import C710.Proofs.MaxScale

@[expose] public section


/-! Estimates on modes with the exact power of the cutoff scale. -/

noncomputable section
namespace C710.Deconvolution

open MeasureTheory Filter Criterion
open scoped Topology

variable {d : ℕ} {i : Fin d} {F G : Frequency d → ℂ} {s A L : ℝ}

/-- D03 and D10, lines 342–346 and 379–381. The inverse character
has norm one. -/
theorem mode_integrable (h : Integrable F (torusMeasure d)) (x : Site d) :
    Integrable (fun k => F k * mode x k) (torusMeasure d) := by
  apply h.norm.mono' (h.aestronglyMeasurable.mul (mode_continuous x).aestronglyMeasurable)
  exact Eventually.of_forall fun k => by simp [mode_norm]

theorem mode_bound (F : Frequency d → ℂ) (x : Site d) :
    ‖inverseCoeff F x‖ ≤ ∫ k, ‖F k‖ ∂torusMeasure d := by
  simpa only [norm_mul,mode_norm,mul_one] using!
    norm_integral_le_integral_norm (μ := torusMeasure d) (fun k => F k * mode x k)

/-- D03, lines 342–346. Transfer the multiplier approximation error
to every inverse coefficient with no extra factor. -/
theorem mode_sub (hf : Integrable F (torusMeasure d)) (hg : Integrable G (torusMeasure d))
    (x : Site d) : inverseCoeff (fun k => F k - G k) x =
      inverseCoeff F x - inverseCoeff G x := by
  simp only [inverseCoeff,sub_mul]
  exact integral_sub (mode_integrable hf x) (mode_integrable hg x)

/-- D10, lines 379–381. Use the maximal coordinate and cancel m
derivatives before comparing the cutoff to the true quotient. -/
theorem cutoff_coeff {m : ℕ} (U : ℕ → Frequency d → ℂ)
    (hU : ∀ j < m, PeriodicStep i (U j) (U (j+1))) (x : Site d)
    (hi : |(x i : ℝ)| = L) (hL : 0 < L)
    (h : (∫ k, ‖U m k‖ ∂torusMeasure d) ≤ A * L ^ ((m:ℝ)-s)) :
    ‖inverseCoeff (U 0) x‖ ≤ A * L ^ (-s) := by
  apply cancel_scale (m := m) hL
  have hh := (mode_bound (U m) x).trans h
  rw [iterate_parts U hU] at hh
  simpa only [norm_mul,norm_pow,Complex.norm_I,one_mul,← Complex.ofReal_intCast,
    Complex.norm_real,Real.norm_eq_abs,hi] using hh

end C710.Deconvolution
