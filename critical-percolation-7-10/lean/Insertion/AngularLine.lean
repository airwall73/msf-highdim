module

public import Insertion.TwoStepShift

@[expose] public section


/-! S12 and S14, lines 450–456, 491–501.
Split the cosine loss between a step and the remaining connection. -/
noncomputable section
namespace C710.HKS.Double
open Finset Diagrams Inversion Spread Criterion Bootstrap Symbol
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

def w (k : Frequency d) (x : Site d) := ENNReal.ofReal (weight k x)

theorem split_loss (k : Frequency d) (x y : Site d) :
    w k (x+y) ≤ ENNReal.ofReal (9/2) * w k x + ENNReal.ofReal (9/7) * w k y ∧
    w k (x+y) ≤ 2 * (w k x + w k y) := by
  have hw (a : ℝ) : Real.sin a ^ 2 ≤ 2*(1-Real.cos a) := by
    nlinarith [Real.sin_sq_add_cos_sq a,sq_nonneg (1-Real.cos a)]
  have h1 := hw (phase k x)
  have h2 := hw (phase k y)
  have h3 := mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (phase k x)))
    (sub_nonneg.mpr (Real.cos_le_one (phase k y)))
  have he : phase k (x+y) = phase k x+phase k y := by simp [phase,mul_add,sum_add_distrib]
  unfold w
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9/2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9/7),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (weight_nonneg k x))
      (mul_nonneg (by norm_num) (weight_nonneg k y)),
    ← ENNReal.ofReal_add (weight_nonneg k x) (weight_nonneg k y),
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  constructor <;> apply ENNReal.ofReal_le_ofReal <;> unfold weight <;> rw [he,Real.cos_add]
  · linarith [sq_nonneg (7*Real.sin (phase k x)-2*Real.sin (phase k y))]
  · linarith [sq_nonneg (Real.sin (phase k x)-Real.sin (phase k y))]

theorem conv_loss (k : Frequency d) (A T : PositiveKernel d) :
    lost k (conv A T) ≤ (fun y => ENNReal.ofReal (9/2) * conv (lost k A) T y) +
      fun y => ENNReal.ofReal (9/7) * conv A (lost k T) y := by
  intro x
  simp only [lost,Pi.add_apply,conv,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  have he := (split_loss k y (x-y)).1
  rw [add_sub_cancel] at he
  refine (mul_le_mul_right he (A y*T (x-y))).trans_eq ?_
  unfold w
  rw [mul_add]
  congr 1 <;> ac_rfl

theorem loss_step (h : Admissible S) (hn : S.Nonempty) (k : Frequency d) (a : ℝ≥0∞) :
    ∑' x, lost k (fun y => a * positiveStep S y) x = a * ENNReal.ofReal (1-stepSymbol S k) := by
  have hD (x) : 0 ≤ stepKernel S x := by by_cases hx : x ∈ S <;> simp [stepKernel,hx]
  have hf : Summable (fun x => stepKernel S x * weight k x) := by
    apply summable_of_ne_finset_zero (s := h.finite.toFinset)
    intro x hx
    simp [stepKernel,show x ∉ S from fun he => hx (h.finite.mem_toFinset.mpr he)]
  simp only [lost,positiveStep,mul_assoc,ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_mul (hD _),← ENNReal.ofReal_tsum_of_nonneg
      (fun x => mul_nonneg (hD x) (weight_nonneg k x)) hf]
  exact congrArg (fun r => a * ENNReal.ofReal r) (cosine_loss h.finite hn k)

theorem loss_first (h : Admissible S) (p : unitInterval) (k : Frequency d) :
    lost k (positiveTau S p) ≤ lost k (smeared S p) := by
  intro x
  by_cases hx : x = 0
  · simp [hx,lost,weight,phase]
  have hl := Deletion.first_step h p x
  simp [atom,hx] at hl
  exact mul_le_mul_left hl _

end C710.HKS.Double
