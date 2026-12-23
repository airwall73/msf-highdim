module

public import C710.Proofs.NearestFourier
public import C710.Proofs.Prefixes

@[expose] public section


/-! Section 4.5. The two fourth-order Fourier comparisons. -/
noncomputable section
namespace C710.Triangle

open Filter Topology Finset MeasureTheory Orbit Symbol Numeric StartingPoint Diagrams
open scoped ENNReal

variable {n m : ℕ} {p q : unitInterval} {x y : Point}

abbrev J := positiveStep nnSteps
abbrev A := 5/4*alpha
abbrev cube (p : unitInterval) := convPow (positiveTau nnSteps p) 3

theorem origin (n : ℕ) : coeff n 0 0 = ∫ k, density n k ∂torusMeasure 10 := by
  simp [coeff,phase]

theorem integrable (hn : 2*n < 10) : Integrable (density n) (torusMeasure 10) :=
  Torus.green_integrable nn.finite unit_mem hn

/-- NB2, lines 827–830. Retaining the two step factors gives the
subtraction I₄(0) − 2 I₃(0) + I₂(0) exactly. -/
theorem two_identity : walkIntegral nnSteps 4 = coeff 4 0 0 - 2 * coeff 3 0 0 + coeff 2 0 0 := by
  rw [origin,origin,origin,← integral_const_mul,
    ← integral_sub (integrable (by decide)) ((integrable (by decide)).const_mul _),
    ← integral_add ((integrable (by decide)).sub' ((integrable (by decide)).const_mul _))
      (integrable (by decide))]
  apply integral_congr_ae
  filter_upwards [Torus.almost_everywhere_box 10 (by decide)] with k hk
  have hh := (gap_pos nn.finite unit_mem hk.1 hk.2).ne'
  unfold density
  field_simp
  ring

theorem walk_nonneg : 0 ≤ walkIntegral nnSteps 4 :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (by positivity)

theorem fourth (hp : p < pc nnSteps) :
    Inversion.Represents (convPow (positiveTau nnSteps p) 4)
      (fun k => fourier (tau nnSteps p) k ^ 4) := by
  suffices h : ∀ n : ℕ, Inversion.Represents (convPow (positiveTau nnSteps p) n)
      (fun k => fourier (tau nnSteps p) k ^ n) from h 4
  intro n
  induction n with
  | zero => simp only [pow_zero]; exact Inversion.constant_represents
  | succ n ih =>
    simp only [convPow,pow_succ']
    rw [conv_comm]
    exact ih.convolve (Bootstrap.nn_sum hp) fun _ => measureReal_nonneg

/-- NB2, lines 827–830. One step costs at most one in Fourier space. -/
theorem one_step (hp : p < pc nnSteps) (h : Inversion.FourierCeiling nnSteps p A) (x : Point) :
    conv J (convPow (positiveTau nnSteps p) 4) x ≤ ENNReal.ofReal (A^4 * coeff 4 0 0) := by
  have hd : Summable (stepKernel nnSteps) := by
    apply summable_of_ne_finset_zero (s := nn.finite.toFinset)
    intro y hy
    exact Set.indicator_of_notMem (fun h' => hy (nn.finite.mem_toFinset.mpr h')) _
  have hn (y) : 0 ≤ stepKernel nnSteps y := by
    by_cases hy : y ∈ nnSteps <;> simp [stepKernel,hy]
  unfold J positiveStep
  rw [((fourth hp).convolve hd hn).coeff,origin]
  apply ENNReal.ofReal_le_ofReal
  apply (Complex.re_le_norm _).trans
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrable (n := 4) (by decide)).const_mul _)
  filter_upwards [Torus.almost_everywhere_box 10 (by decide)] with k hk
  obtain ⟨hpos,hle⟩ := h k hk.1 hk.2
  have ht : ‖fourier (tau nnSteps p) k‖ = (fourier (tau nnSteps p) k).re :=
    (congrArg norm (Inversion.real_tau nn p k)).symm.trans
      ((Complex.norm_real _).trans (abs_of_nonneg hpos))
  rw [norm_mul,Deconvolution.HY.unit_mode,mul_one,norm_mul,norm_pow,ht,← Walk.real_step nn,
    Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (by positivity)
    (step_abs_le nn.finite ⟨_,unit_mem 0⟩ k)).trans
  simpa only [mul_pow,density] using pow_le_pow_left₀ hpos hle 4

/-- NB2, lines 827–830. The retained two-step integral also enters DELT. -/
theorem two_step (hp : p < pc nnSteps) (h : Inversion.FourierCeiling nnSteps p A) (x : Point) :
    conv J (conv J (convPow (positiveTau nnSteps p) 4)) x ≤
      ENNReal.ofReal (A^4 * walkIntegral nnSteps 4) := by
  rw [← conv_assoc]
  exact Inversion.two_step_bound (by decide) nn unit_mem (Bootstrap.nn_sum hp) h x

end C710.Triangle
