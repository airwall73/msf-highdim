module

public import Insertion.PivotalRates
public import Insertion.WalkBridge

@[expose] public section


/-! N24M, lines 727–738. Young's weighted square inequality on
each displacement yields the three-line Minkowski bound after
optimizing the relative weights. All convolutions remain positive. -/
noncomputable section
namespace C710.Continuation

open Orbit Triangle Diagrams Finset
open scoped ENNReal

theorem two_squares (x y : Point) {r : ℝ} (hr : 0 < r) :
    euclidean x ^ 2 ≤ (1+r)*euclidean y ^ 2 + (1+r⁻¹)*euclidean (x-y) ^ 2 := by
  simp only [euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Pi.sub_apply,Int.cast_sub]
  apply le_of_mul_le_mul_left _ hr
  field_simp
  nlinarith [sq_nonneg (r*(y i:ℝ)-((x i:ℝ)-(y i:ℝ)))]

theorem weighted_conv (f g : PositiveKernel 10) {r : ℝ} (hr : 0 < r) :
    radial (conv f g) ≤
    (fun x => ENNReal.ofReal (1+r)*conv (radial f) g x) +
    (fun x => ENNReal.ofReal (1+r⁻¹)*conv f (radial g) x) := by
  intro x
  simp only [Pi.add_apply,radial,conv,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  have ht := ENNReal.ofReal_le_ofReal (two_squares x y hr)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)] at ht
  refine (mul_le_mul_left ht (f y * g (x-y))).trans_eq ?_
  rw [add_mul]
  ac_rfl

theorem radial_J : radial J = J := by
  funext x
  by_cases hx : x ∈ nnSteps
  · rw [nnSteps,← Returns.step_image] at hx
    obtain ⟨⟨i,b⟩,_,rfl⟩ := hx
    cases b <;> simp [radial,euclidean,Returns.step,Pi.single_apply,apply_ite Int.cast]
  simp [radial,J,positiveStep,stepKernel,hx]

theorem double_line (T : PositiveKernel 10) :
    radial (convPow T 2) ≤ fun x => 4*conv (radial T) T x := by
  rw [Spread.pow_two]
  intro x
  refine (weighted_conv T T (by norm_num : (0:ℝ) < 1) x).trans ?_
  rw [Pi.add_apply,conv_comm T (radial T),← add_mul]
  norm_num

theorem split_price (p : unitInterval) (n l : ℕ) (x : Point) {r : ℝ} (hr : 0 < r) :
    markedRate p n l x ≤
      ENNReal.ofReal (1+r) * (4 * W p (n+1) (l+1) x) +
      ENNReal.ofReal (1+r⁻¹) * Prefixes.V p (n+2) (l+1) x := by
  let T := positiveTau nnSteps p
  let Z := conv (convPow T n) (convPow J l)
  have hi := weighted_conv (convPow T 2) J hr
  rw [radial_J,conv_comm _ J] at hi
  have h1 := conv_mono hi (le_refl Z)
  rw [conv_comm (_+_) Z,Spread.conv_add,conv_comm Z,conv_comm Z,conv_scale,conv_scale] at h1
  have h2 := conv_mono (conv_mono (double_line T) (le_refl J)) (le_refl Z)
  rw [conv_scale,conv_scale] at h2
  have h3 : conv (conv (conv (radial T) T) J) Z = W p (n+1) (l+1) := by
    change _ = conv (conv (radial T) (conv (convPow T n) T)) (conv (convPow J l) J)
    unfold Z
    rw [conv_assoc _ J,← conv_assoc J,conv_comm J,conv_assoc (convPow T n),
      conv_comm J,← conv_assoc,conv_assoc (radial T),conv_comm T]
  have h4 : conv (conv (convPow T 2) J) Z = Prefixes.V p (n+2) (l+1) := by
    change _ = conv (conv (convPow J l) J) (convPow T (n+2))
    unfold Z
    rw [conv_assoc _ J,← conv_assoc J,conv_comm J,conv_assoc (convPow T n),
      conv_comm J,← conv_assoc,conv_comm (convPow T 2),Prefixes.add_steps,conv_comm]
  rw [h3] at h2
  rw [conv_comm (convPow T 2) J] at h4
  rw [h4] at h1
  rw [markedRate,conv_assoc]
  exact (h1 x).trans (add_le_add (mul_le_mul_right (h2 x) _) le_rfl)

theorem minkowski (p : unitInterval) (n l : ℕ) (x : Point) {U P : ℝ}
    (hu : 0 < U) (hp : 0 < P) (hw : W p (n+1) (l+1) x ≤ ENNReal.ofReal U)
    (hv : Prefixes.V p (n+2) (l+1) x ≤ ENNReal.ofReal P) :
    pivotPrice p n l x ≤ ENNReal.ofReal ((2*Real.sqrt U+Real.sqrt P)^2+n*U) := by
  let r := Real.sqrt P/(2*Real.sqrt U)
  have hr : 0 < r := by unfold r; positivity
  refine (add_le_add (split_price p n l x hr) (mul_le_mul_right hw n)).trans ?_
  rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  refine add_le_add ?_ le_rfl
  refine (add_le_add (mul_le_mul_right (mul_le_mul_right hw 4) (ENNReal.ofReal (1+r)))
    (mul_le_mul_right hv (ENNReal.ofReal (1+r⁻¹)))).trans_eq ?_
  rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold r
  have hut := Real.sqrt_pos.mpr hu
  have hpt := Real.sqrt_pos.mpr hp
  generalize hu' : Real.sqrt U = u at *
  generalize hp' : Real.sqrt P = v at *
  have hur : U = u^2 := by rw [← hu',Real.sq_sqrt hu.le]
  have hpr : P = v^2 := by rw [← hp',Real.sq_sqrt hp.le]
  rw [hur,hpr]
  field_simp
  ring

end C710.Continuation
