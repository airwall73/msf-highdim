module

public import Insertion.Heat
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section


/-! A06, lines 863–864 and 877–882. Spatial integration in the two
regions of the torus. -/
noncomputable section
namespace C710.BallCount

open MeasureTheory Finset Symbol Torus Geometry
open scoped ENNReal

variable {d R : ℕ} {S : Set (Site d)} {c t a : ℝ}

/-- The normalized integral of j² is the two-step return probability. -/
theorem second_moment (h : Admissible S) (hne : S.Nonempty) :
    (∫ k, stepSymbol S k ^ 2 ∂torusMeasure d) = (degree S : ℝ)⁻¹ := by
  have hm := card_pos h.finite hne
  have he := (Walk.power_representation h 2).coeff 0
  have hn := (Walk.power_representation h 2).nonneg 0
  have hr : inverseCoeff (fun k => (stepSymbol S k : ℂ)^2) 0 =
      Complex.ofReal (∫ k, stepSymbol S k ^ 2 ∂torusMeasure d) := by
    rw [inverseCoeff,← integral_complex_ofReal]
    simp [character]
  rw [hr,Complex.ofReal_re] at he hn
  suffices h2 : convPow (positiveStep S) 2 0 = ENNReal.ofReal (degree S : ℝ)⁻¹ from
    (ENNReal.ofReal_eq_ofReal_iff hn (by positivity)).mp (he.symm.trans h2)
  rw [Spread.pow_two,conv,tsum_eq_sum (s := h.finite.toFinset)]
  · have hh (x) (hx : x ∈ h.finite.toFinset) :
        positiveStep S x * positiveStep S (0-x) =
        ENNReal.ofReal ((degree S : ℝ)⁻¹ * (degree S : ℝ)⁻¹) := by
      have hs := h.finite.mem_toFinset.mp hx
      simp [positiveStep,stepKernel,hs,h.symmetric x hs,ENNReal.ofReal_mul (inv_pos.mpr hm).le]
    rw [sum_congr rfl hh,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card _ h.finite]
    change ENNReal.ofReal ((degree S : ℝ) * _) = _
    rw [← mul_assoc,mul_inv_cancel₀ hm.ne',one_mul]
  intro x hx
  have ht : x ∉ S := mt h.finite.mem_toFinset.mpr hx
  simp [positiveStep,stepKernel,ht]

def density (d : ℕ) (c : ℝ) := (Real.sqrt (Real.pi/c) / (2*Real.pi))^d

def normal (b : ℝ) (k : Frequency d) := Real.exp (-b * frequencyNorm k ^ 2)

theorem normal_bound (d : ℕ) (hc : 0 < c) (ht : 0 < t) :
    (∫ k, normal (c*t) k ∂torusMeasure d) ≤
      density d c * t^(-(d:ℝ)/2) := by
  have hp := mul_pos hc ht
  let f := fun _ : Fin d => fun x : ℝ => Real.exp (-(c*t)*x^2)
  have he : normal (d := d) (c*t) = fun k => ∏ i, f i (k i) := by
    funext k
    rw [normal,frequencyNorm,Real.sq_sqrt (by positivity),mul_sum]
    exact Real.exp_sum _ _
  have hi : Integrable (normal (d := d) (c*t)) := by
    rw [he,volume_pi]
    exact Integrable.fintype_prod_dep fun _ => integrable_exp_neg_mul_sq hp
  have hub : (∫ k in torusBox d, normal (c*t) k) ≤ (∫ k : Frequency d, normal (c*t) k) :=
    setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  rw [torusMeasure,integral_smul_measure,smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity)]
  refine (mul_le_mul_of_nonneg_left hub (by positivity)).trans_eq ?_
  rw [he,volume_pi,integral_fintype_prod_eq_prod]
  simp only [f,integral_gaussian,prod_const,card_univ,Fintype.card_fin]
  rw [density,div_pow,show Real.pi/(c*t) = Real.pi/c/t by ring,
    Real.sqrt_div (by positivity),div_pow,show -(d:ℝ)/2 = -((1/2:ℝ)*d) by ring,
    Real.rpow_neg ht.le,Real.rpow_mul_natCast ht.le,← Real.sqrt_eq_rpow]
  ring

/-- The coefficient c of the small-frequency quadratic bound. -/
def curvature (d R : ℕ) (a : ℝ) := variance d R 0 * (1-Real.cos a)/a^2

theorem full_heat (hr : 0 < R) (ha : 0 < a) (hu : a < Real.pi)
    (hc : 0 < curvature d R a) (ht : 0 < t) :
    heat (ballSteps (d+1) R) t ≤
      density (d+1) (curvature d R a) * t^(-((d+1:ℕ):ℝ)/2) +
        (degree (ballSteps (d+1) R) : ℝ)⁻¹ * Real.exp (-(gap d R a*t)) := by
  let S := ballSteps (d+1) R
  let c := curvature d R a
  let g := gap d R a
  have h := ball_admissible (d+1) R hr
  have hne : S.Nonempty := ⟨Pi.single 0 1,by
    simpa [S,ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs] using (show 1 ≤ R from hr)⟩
  have hi : Integrable (normal (d := d+1) (c*t)) (torusMeasure (d+1)) := by
    apply integrable_continuous
    unfold normal frequencyNorm
    fun_prop
  have hj : Integrable (fun k => stepSymbol (ballSteps (d+1) R) k ^ 2)
      (torusMeasure (d+1)) := integrable_continuous ((step_continuous h.finite).pow 2)
  refine le_trans ?_ (add_le_add (normal_bound (d+1) hc ht) le_rfl)
  rw [← second_moment h hne, ← integral_mul_const]
  erw [← integral_add hi (hj.mul_const (Real.exp (-(g*t))))]
  apply integral_mono_ae (integrable_heat h.finite t) (hi.add (hj.mul_const _))
  filter_upwards [almost_everywhere_box (d+1) (by omega)] with k hk
  change heated t (stepSymbol S k) ≤ normal (c*t) k + stepSymbol S k ^ 2 * Real.exp (-(g*t))
  unfold heated normal
  by_cases hb : ‖k‖ ≤ a/R
  · have hle : c * frequencyNorm k^2 ≤ 1-stepSymbol S k := inner_gap hr ha hu hb
    have he := step_abs_le h.finite hne k
    have hl : stepSymbol S k ^ 2 ≤ 1 := by
      simpa only [sq_abs] using pow_le_one₀ (n := 2) (abs_nonneg _) he
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply (mul_le_of_le_one_left (Real.exp_pos _).le hl).trans
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hle ht.le])
  · apply le_add_of_nonneg_of_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (outer_gap hr ha hk.1 (lt_of_not_ge hb)) ht.le))

end C710.BallCount
