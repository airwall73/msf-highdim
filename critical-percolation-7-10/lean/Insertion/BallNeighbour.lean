module

public import Insertion.Puncture
public import Insertion.FourStep

@[expose] public section


/-! S06–S08, lines 456–484. The neighbour term in both HKS tests,
including the outside factor of z in the improvement step. -/

noncomputable section
namespace C710.BallCount
open Numeric Lace Geometry Spread Walk
open scoped ENNReal

variable {d R : ℕ} {p : unitInterval}

theorem positive_conv {f g : Site d → ℝ} (hf : Summable f) (hg : Summable g)
    (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x) :
    conv (fun x => ENNReal.ofReal (f x)) (fun x => ENNReal.ofReal (g x)) =
      fun x => ENNReal.ofReal (convolution f g x) := by
  funext x
  rw [conv, convolution, ENNReal.ofReal_tsum_of_nonneg
    (fun y => mul_nonneg (hf' y) (hg' _)) (conv_terms hf hg x)]
  exact tsum_congr fun y => (ENNReal.ofReal_mul (hf' y)).symm

theorem steps (hr : 0 < R) :
    let S := ballSteps (d+1) R
    0 ≤ h₂ d R ∧
      (∀ x ∈ S, convPow (positiveStep S) 2 x ≤ ENNReal.ofReal (h₂ d R)) ∧
      ∀ x, convPow (positiveStep S) 3 x ≤ ENNReal.ofReal (thirdReturn S + h₃ d R) := by
  intro S
  let D := stepKernel S
  have hd : Summable D := step_sum _ _ hr
  have hp (x) : 0 ≤ D x := by
    unfold D stepKernel
    by_cases hx : x ∈ S <;> simp [hx]
  have ht (x) : 0 ≤ two D x := tsum_nonneg fun y => mul_nonneg (hp y) (hp _)
  have h3 (x) : 0 ≤ three D x := tsum_nonneg fun y => mul_nonneg (ht y) (hp _)
  have he : convPow (positiveStep S) 2 = fun x => ENNReal.ofReal (two D x) := by
    rw [Spread.pow_two]
    exact positive_conv hd hd hp hp
  have he' : convPow (positiveStep S) 3 = fun x => ENNReal.ofReal (three D x) := by
    rw [convPow,he]
    exact positive_conv (convolution_sum hd hd) hd ht hp
  have hor := third_origin (ball_admissible (d+1) R hr)
  have hret : three D 0 = thirdReturn S :=
    (ENNReal.ofReal_eq_ofReal_iff (h3 0) hor.2).mp ((congrFun he' 0).symm.trans hor.1)
  refine ⟨(ht _).trans_eq (two_max hr (unit_step (d := d+1) hr 0)).2,
    fun x hx => ?_,fun x => ?_⟩
  · rw [he]
    exact ENNReal.ofReal_le_ofReal (two_max hr hx).1
  · rw [he',← hret]
    exact ENNReal.ofReal_le_ofReal (three_le hr x)

/-- S07. Keeping the fourth-step tail separate allows z and K to
increase before the third-return cancellation. -/
theorem neighbour (hr : 0 < R) (hd : 2 < d+1)
    {K Z : ℝ} (hK : 1 ≤ K) (hZ : 1 ≤ Z)
    (hz : z (ballSteps (d+1) R) p ≤ Z)
    (h4 : ∀ x, conv (convPow (positiveStep (ballSteps (d+1) R)) 4)
      (positiveTau (ballSteps (d+1) R) p) x ≤ ENNReal.ofReal (K*fourCost (ballSteps (d+1) R))) :
    let S := ballSteps (d+1) R
    let η := 1 / (degree S:ℝ)
    CubeStep.neighbourCost S p ≤ ENNReal.ofReal
      (Z*(Z*η + Z^2*h₂ d R + Z^3*h₃ d R + Z^4*K*(walkIntegral S 1-η))) := by
  intro S η
  have h : Admissible S := ball_admissible _ _ hr
  have hu : ∀ i, Pi.single i 1 ∈ S := unit_step (d := d+1) hr
  have hZ' : 0 ≤ Z := zero_le_one.trans hZ
  have hK' : 0 ≤ K := zero_le_one.trans hK
  have hη : 0 ≤ η := by unfold η; positivity
  obtain ⟨h2,h2x,h3x⟩ := steps (d := d) hr
  have h3 : 0 ≤ h₃ d R := by unfold h₃; positivity
  have hret := (third_origin h).2
  have htail := four_nonneg h hu hd
  have hz' := ENNReal.ofReal_le_ofReal hz
  rw [CubeStep.neighbourCost,ENNReal.mul_iSup]
  refine iSup_le fun x => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hx => ?_
  have h₁ := iterate_once h p 1 x
  rw [Spread.pow_one] at h₁
  have h₃' := (iterate_once h p 3 x).trans (add_le_add (h3x x) (mul_le_mul' hz' (h4 x)))
  have h₂' := (iterate_once h p 2 x).trans (add_le_add (h2x x hx) (mul_le_mul' hz' h₃'))
  have ht := h₁.trans (add_le_add (step_le S x) (mul_le_mul' hz' h₂'))
  refine (mul_le_mul' hz' (mul_le_mul' hz' ht)).trans ?_
  rw [← ENNReal.ofReal_mul hZ', ← ENNReal.ofReal_add (add_nonneg hret h3)
      (mul_nonneg hZ' (mul_nonneg hK' htail)),
    ← ENNReal.ofReal_mul hZ', ← ENNReal.ofReal_add h2 (by positivity),
    ← ENNReal.ofReal_mul hZ', ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hZ', ← ENNReal.ofReal_mul hZ']
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hZ'
  rw [four_eq h hu hd]
  have hcost := mul_nonneg (mul_nonneg (pow_nonneg hZ' 3) hret)
    (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hZ hK))
  unfold η
  simp only [one_div]
  linarith only [hcost]

theorem initial_neighbour (hr : 0 < R) (hd : 2 < d+1) (hz : z (ballSteps (d+1) R) p = 1) :
    let S := ballSteps (d+1) R
    CubeStep.neighbourCost S p ≤ ENNReal.ofReal (walkIntegral S 1 + h₂ d R + h₃ d R) := by
  have hh := neighbour hr hd (K := 1) (Z := 1) le_rfl le_rfl hz.le (fun x => by
    rw [one_mul]
    exact four_at_one (ball_admissible _ _ hr) (unit_step (d := d+1) hr) hd hz x)
  apply hh.trans
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem improvement_neighbour (hr : 0 < R) (hd : 2 < d+1)
    (hz : z (ballSteps (d+1) R) p ≤ 101/100)
    (hk : CubeStep.Regular (ballSteps (d+1) R) p (109/100)) :
    let S := ballSteps (d+1) R
    let η := 1 / (degree S:ℝ)
    let z₁ : ℝ := 101/100
    let k₂ : ℝ := 109/100
    let n₁ := (z₁*η + z₁^2*h₂ d R + z₁^3*h₃ d R + z₁^4*k₂*(walkIntegral S 1-η))/(z₁*k₂)
    CubeStep.neighbourCost S p ≤ ENNReal.ofReal (z₁^2*k₂*n₁) := by
  have hh := neighbour hr hd (K := 109/100) (by norm_num) (by norm_num) hz
    (four_bootstrap (ball_admissible _ _ hr) (unit_step (d := d+1) hr) hd hk)
  apply hh.trans
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end C710.BallCount
