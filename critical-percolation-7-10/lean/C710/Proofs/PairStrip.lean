module

public import C710.Proofs.FourierEdges

@[expose] public section


/-! The scalar three-lines argument, §2.4. -/
noncomputable section
namespace C710.Deconvolution.HY

open MeasureTheory Finset Filter Topology Complex.HadamardThreeLines
open scoped ComplexConjugate

variable {d : ℕ} {p q : ℝ} {z : ℂ} {g : Frequency d → ℂ}
variable (t : Finset (Site d)) (a : Site d → ℂ)

/-- D04, lines 348–353. A finite sum of holomorphic coefficient tests. -/
theorem pair_diff (hg : Continuous g) (hq : 2 < q) (p : ℝ) :
    DiffContOnCl ℂ (pair t a p q g) (verticalStrip 0 1) := by
  have hd (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
      DifferentiableAt ℂ (pair t a p q g) z := by
    let H := fun w => ∑ x ∈ t, tilt p (a x) w *
      ∫ k, character k x * tilt q (g k) w ∂torusMeasure d
    have hh : DifferentiableAt ℂ H z :=
      DifferentiableAt.fun_sum fun x _ => ((tilt_deriv p (a x) z).differentiableAt.mul
        (tilt_integral_diff hg hq x hz))
    refine hh.congr_of_eventuallyEq ?_
    have hz' : z.re < 2 := lt_of_le_of_lt hz.2 (by norm_num)
    filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hz')] with w hw
    have hq' : 0 < q * (1-w.re/2) := mul_pos (by linarith) (by linarith)
    have hi (x : Site d) : Integrable
        (fun k => character k x * tilt q (g k) w) (torusMeasure d) := by
      refine (tilt_int hg hq').norm.mono'
        (((show Continuous (fun k => character k x) by unfold character; fun_prop).measurable.mul
          (tilt_meas hg q w)).aestronglyMeasurable) ?_
      exact ae_of_all _ fun k => by simp [unit_mode]
    simp only [pair,H,series,sum_mul,mul_assoc]
    rw [integral_finsetSum t (fun x _ => (hi x).const_mul (tilt p (a x) w))]
    simp_rw [integral_const_mul]
  have hs : verticalStrip 0 1 ⊆ verticalClosedStrip 0 1 :=
    fun _ h => ⟨h.1.le,h.2.le⟩
  exact ⟨fun z hz => (hd z (hs hz)).differentiableWithinAt, fun z hz =>
    (hd z (closure_minimal hs (isClosed_Icc.preimage Complex.continuous_re) hz)).continuousAt.continuousWithinAt⟩

theorem strip_power (x : ℝ) (hx : 0 ≤ x) {r : ℝ} (hr : 0 < r)
    (hz : z ∈ verticalClosedStrip 0 1) :
    x ^ (r * (1-z.re/2)) ≤ 1 + x ^ r := by
  have hl : 0 < r * (1-z.re/2) := mul_pos hr (by linarith [hz.2])
  rcases le_total x 1 with h|h
  · exact (Real.rpow_le_one hx h hl.le).trans (le_add_of_nonneg_right (by positivity))
  exact (Real.rpow_le_rpow_of_exponent_le h (by nlinarith [hz.1] :
    r * (1-z.re/2) ≤ r)).trans (le_add_of_nonneg_left zero_le_one)

/-- D04, lines 348–355. Three lines between the triangle and Parseval bounds. -/
theorem three_lines (hg : Continuous g) (hp : 0 < p) (hq : 2 < q)
    (hz : z ∈ verticalClosedStrip 0 1) :
    ‖pair t a p q g z‖ ≤ ((∑ x ∈ t, ‖a x‖ ^ p) * mass q g) ^ (1-z.re/2) := by
  let M := (∑ x ∈ t, ‖a x‖ ^ p) * mass q g
  have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun k => by positivity)
  have hq' : 0 < q := by linarith
  have he : 1-z.re/2 = (1-z.re)+(1/2)*z.re := by ring
  rw [he,Real.rpow_add' hM (by linarith [hz.2]),Real.rpow_mul hM]
  apply norm_le_interp_of_mem_verticalClosedStrip₀₁' _ hz (pair_diff t a hg hq p)
  · refine ⟨(∑ x ∈ t, (1 + ‖a x‖ ^ p)) *
      ∫ k, (1 + ‖g k‖ ^ q) ∂torusMeasure d, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    have hl : 0 < 1-w.re/2 := by linarith [hw.2]
    refine (pair_le t a hg (mul_pos hp hl) (mul_pos hq' hl)).trans
      (mul_le_mul (sum_le_sum fun x _ => strip_power _ (norm_nonneg _) hp hw)
        ?_ (integral_nonneg fun k => by positivity) (by positivity))
    exact integral_mono (mass_int hg (mul_pos hq' hl).le)
      ((integrable_const _).add (mass_int hg hq'.le)) (fun k =>
        strip_power _ (norm_nonneg _) hq' hw)
  · intro w hw
    have hw' : w.re = 0 := hw
    simpa [hw'] using pair_le t a hg (z := w) (p := p) (q := q)
      (by simp [hw',hp]) (by simp [hw',hq'])
  · exact fun w hw => right_edge t a hg hp hq' hw

end C710.Deconvolution.HY
