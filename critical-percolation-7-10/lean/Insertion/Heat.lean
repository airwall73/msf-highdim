module

public import Insertion.OuterGap
public import C710.Proofs.Walk
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section


/-! A02, lines 859–876. Gamma representation with the normalized torus
measure. The coefficient is the probability of a Poisson number of
steps with two additional ordinary steps. -/
noncomputable section
namespace C710.BallCount

open MeasureTheory Filter Numeric Geometry Symbol Torus
open scoped ENNReal

variable {d n : ℕ} {S : Set (Site d)}

def timeWeight (n : ℕ) (t : ℝ) := t^n / (n.factorial : ℝ)

def heated (t j : ℝ) := j^2 * Real.exp (-((1-j)*t))

def heat (S : Set (Site d)) (t : ℝ) :=
  ∫ k, heated t (stepSymbol S k) ∂torusMeasure d

theorem exp_series (t : ℝ) : HasSum (timeWeight · t) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [NormedSpace.expSeries_apply_eq_div,timeWeight] using
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) t)

theorem gamma (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ t : ℝ in Set.Ioi 0, t^n * Real.exp (-(r*t)) =
      (r⁻¹)^(n+1) * (n.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0:ℝ) < n+1 by positivity) hr
  rw [Real.Gamma_nat_eq_factorial,one_div,Real.rpow_add (by positivity),Real.rpow_natCast,
    Real.rpow_one,← pow_succ] at h
  simpa only [add_sub_cancel_right,Real.rpow_natCast] using h

theorem time_integrable (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t^n * Real.exp (-(r*t))) (Set.Ioi 0) := by
  by_contra h
  have hh := gamma n hr
  rw [integral_undef h] at hh
  exact (by positivity : 0 < (r⁻¹)^(n+1) * (n.factorial : ℝ)).ne hh

theorem gamma_mode (n : ℕ) {j : ℝ} (hj : 0 < 1-j) :
    ENNReal.ofReal (j^2 * (1-j)⁻¹^(n+1)) =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (timeWeight n t * heated t j) := by
  have he : (fun t => timeWeight n t * heated t j) =
      fun t => (j^2 / (n.factorial:ℝ)) * (t^n * Real.exp (-((1-j)*t))) := by
    funext t
    unfold timeWeight heated
    ring
  have hi : IntegrableOn (fun t => timeWeight n t * heated t j) (Set.Ioi 0) := by
    rw [he]
    exact (time_integrable n hj).const_mul _
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] (fun t => timeWeight n t * heated t j) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    change 0 ≤ timeWeight n t * heated t j
    unfold timeWeight heated
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, he, integral_const_mul, gamma n hj]
  congr 1
  have hfac : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem integrable_heat (hf : S.Finite) (t : ℝ) :
    Integrable (fun k => heated t (stepSymbol S k)) (torusMeasure d) := by
  have hc := step_continuous hf
  apply integrable_continuous
  unfold heated
  fun_prop

/-- A02, lines 859–876. The time weight for h=n+1 is tⁿ/n!. -/
theorem gamma_representation (hf : S.Finite) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hd : 2*(n+1) < d) :
    ENNReal.ofReal (walkIntegral S (n+1)) =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (timeWeight n t * heat S t) := by
  have hc := step_continuous hf
  have hn : 0 ≤ᵐ[torusMeasure d] (fun k => stepSymbol S k ^ 2 * (1-stepSymbol S k)⁻¹^(n+1)) := by
    filter_upwards [almost_everywhere_box d (by omega)] with k hk
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (inv_pos.mpr (gap_pos hf hu hk.1 hk.2)).le _)
  rw [walkIntegral,ofReal_integral_eq_lintegral_ofReal (walk_integrable hf hu hd) hn]
  let F := fun (k : Frequency d) (t : ℝ) => ENNReal.ofReal (timeWeight n t * heated t (stepSymbol S k))
  have hm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F timeWeight heated
    fun_prop
  calc
    _ = ∫⁻ k, ∫⁻ t in Set.Ioi 0, F k t ∂volume ∂torusMeasure d := by
      apply lintegral_congr_ae
      filter_upwards [almost_everywhere_box d (by omega)] with k hk
      exact gamma_mode n (gap_pos hf hu hk.1 hk.2)
    _ = _ := by
      rw [lintegral_lintegral_swap (f := F) hm.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0 < t at ht
      rw [heat,← integral_const_mul]
      refine (ofReal_integral_eq_lintegral_ofReal ((integrable_heat hf t).const_mul _) ?_).symm
      exact Eventually.of_forall fun k => by
        change 0 ≤ timeWeight n t * heated t (stepSymbol S k)
        unfold timeWeight heated
        positivity

def probability (t : ℝ) (n : ℕ) := Real.exp (-t) * timeWeight n t

theorem poisson (t j : ℝ) :
    HasSum (fun n => probability t n * j^(2+n)) (heated t j) := by
  have h := (exp_series (t*j)).mul_left (j^2 * Real.exp (-t))
  rw [mul_assoc,← Real.exp_add,show -t+t*j = -((1-j)*t) by ring] at h
  refine h.congr_fun fun n => ?_
  rw [probability,timeWeight,timeWeight,pow_add,mul_pow]
  ring

theorem poisson_return (h : Admissible S) (hne : S.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n => probability t n * (∫ k, stepSymbol S k ^ (2+n) ∂torusMeasure d)) (heat S t) := by
  let F := fun (n : ℕ) k => probability t n * stepSymbol S k ^ (2+n)
  have hc := step_continuous h.finite
  have hs : Summable (probability t) := (exp_series t).summable.mul_left (Real.exp (-t))
  have hh : HasSum (fun n => ∫ k, F n k ∂torusMeasure d) (heat S t) := by
    apply hasSum_integral_of_dominated_convergence (fun n _ => probability t n)
      (fun _ => (show Continuous (F _) by unfold F; fun_prop).aestronglyMeasurable) _
      (Eventually.of_forall fun _ => hs) (integrable_const _)
    · exact Eventually.of_forall fun k => poisson t (stepSymbol S k)
    intro n
    refine Eventually.of_forall fun k => ?_
    have hp : 0 ≤ probability t n := by unfold probability timeWeight; positivity
    unfold F
    rw [Real.norm_eq_abs, abs_mul,abs_pow,abs_of_nonneg hp]
    exact mul_le_of_le_one_right hp (pow_le_one₀ (abs_nonneg _) (step_abs_le h.finite hne k))
  simpa only [F, integral_const_mul] using hh

end C710.BallCount
