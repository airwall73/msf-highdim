module

public import C710.Proofs.Modes

@[expose] public section


/-! Extension in the number of explicit nearest-neighbour steps, Appendix E.1. -/

noncomputable section
namespace C710.Orbit

open MeasureTheory Symbol

/-- Q08, lines 1634–1636. All shifts by powers of j preserve integrability
for the Green powers n = 0,…,4 used by the checker. -/
theorem coeff_integrable {n : ℕ} (hn : 2*n < 10) (t : ℕ) (x : Point) :
    Integrable (fun k => density n k * stepSymbol nnSteps k ^ t *
      Real.cos (phase k x)) (torusMeasure 10) := by
  simp only [mul_assoc]
  have hc := Torus.step_continuous nn.finite
  apply density_mul hn
  unfold phase
  fun_prop

/-- Q08, lines 1634–1636. Multiplication by j = 1 − (1−j) advances the
step index and lowers the Green index by one in the subtracted term. -/
theorem recursion {n : ℕ} (hn : n+1 ≤ 4) (t : ℕ) (x : Point) :
    coeff (n+1) (t+1) x = coeff (n+1) t x - coeff n t x := by
  unfold coeff
  rw [← integral_sub (coeff_integrable (n := n+1) (by omega) _ _)
    (coeff_integrable (n := n) (by omega) _ _)]
  apply integral_congr_ae
  filter_upwards [Torus.almost_everywhere_box 10 (by decide)] with k hk
  have hp := (gap_pos nn.finite unit_mem hk.1 hk.2).ne'
  simp only [density, pow_succ]
  field_simp
  ring

/-- Q08, lines 1635–1636. With n = 0, the cosine integral is the real part
of the inverse transform of j^t in the walk representation. -/
theorem coeff_zero (t : ℕ) (x : Point) :
    coeff 0 t x = (inverseCoeff (fun k => (stepSymbol nnSteps k : ℂ)^t) x).re := by
  let F := fun k => (stepSymbol nnSteps k : ℂ)^t * character (-k) x
  have hi : Integrable F (torusMeasure 10) := by
    have hc := Torus.step_continuous nn.finite
    apply Torus.integrable_continuous
    unfold F character
    fun_prop
  have he := integral_re hi
  change (∫ k, (F k).re ∂torusMeasure 10) = _ at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with k
  unfold F
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  simp [character, density, phase, Complex.exp_re, neg_mul, Finset.sum_neg_distrib]

/-- Q08, lines 1635–1636. The starting row is exact integer path counting
divided by 20^t at every site, with no numerical table input. -/
theorem coeff_count (t : ℕ) (x : Point) :
    coeff 0 t x = (Returns.count 10 t x : ℝ) / 20^t := by
  have hp := Walk.power_representation nn t
  have hh := hp.coeff x
  rw [nnSteps, Returns.kernel_count] at hh
  rw [coeff_zero]
  have he := congrArg ENNReal.toReal hh
  have hn := hp.nonneg x
  unfold nnSteps at hn
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hn] at he
  norm_num at he
  exact he.symm

end C710.Orbit
