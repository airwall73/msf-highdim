module

public import Insertion.LoopGreen

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Control the unmarked and return kernels by the common walk inputs. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open MeasureTheory Torus Numeric Inversion Finset
open scoped ComplexConjugate
variable {S : Set (Site d)} {f : Site d → ℝ} {v : Frequency d → ℂ}

theorem shift_of_bound (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (hf : Summable f)
    (hm : ∀ p, 0 < 1-stepSymbol S p →
      ‖fourier f p‖ ≤ 1101/1000 * |stepSymbol S p| * green S p) :
    ShiftControl f := by
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have hv := continuous_fourier hf
  have hl : 0 < linePrice := by norm_num [linePrice]
  refine ⟨fun p => ‖fourier f p‖^3/linePrice,by fun_prop,fun p => by positivity,
    fun p => ?_,fun a => ?_,fun p => le_of_eq (by field_simp)⟩
  · have hq : fourier f (-p) = conj (fourier f p) := by
      simp [fourier,Complex.conj_tsum,character,← Complex.exp_conj,sum_neg_distrib,mul_comm]
    simp only [hq,RCLike.norm_conj]
  obtain ⟨hi,hh⟩ := charged_price hd h hu hc a
  rw [integral_div,div_le_iff₀ hl,one_mul]
  apply le_trans (b := ∫ l, (1101/1000:ℝ)^3 * charged S a l ∂torusMeasure d)
  · apply integral_mono_ae (integrable_continuous (by fun_prop)) (hi.const_mul _)
    filter_upwards [regular_shift hd h hu a] with p hp
    apply (pow_le_pow_left₀ (norm_nonneg _) (hm _ hp) 3).trans
    rw [mul_pow,mul_pow,charged,pure,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hp' : 0 ≤ green S (p+a) := inv_nonneg.mpr hp.le
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp' _)
    rw [pow_succ, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (Symbol.step_abs_le h.finite hn _)
  rw [integral_const_mul]
  unfold linePrice
  linarith

theorem j_weight {x : ℝ} (hx : 0 ≤ x) :
    x^3 ≤ (3*x^2+1/256)^2 := by
  linarith only [mul_nonneg (sq_nonneg (x-1/16))
    (show 0 ≤ 9*x^2+x/8+1/256 by positivity)]

theorem control_return (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (hv : Continuous v)
    (hm : ∀ p, 0 < 1-stepSymbol S p →
      ‖v p‖ ≤ 121/100 * |stepSymbol S p| * green S p ^ 2) :
    Control v ((21/1000)^2) := by
  apply control_of_sqrt hv (by norm_num : (0:ℝ) < 21/1000) le_rfl
  obtain ⟨hi,hh⟩ := charged_price hd h hu hc 0
  obtain ⟨hi',hh'⟩ := pure_price hd h hu hc 0
  apply le_trans (b := ∫ p, (1331/1000:ℝ)*(3*charged S 0 p + pure S 0 p /256) ∂torusMeasure d)
  · apply integral_mono_ae (integrable_continuous (by fun_prop))
      (((hi.const_mul _).add (hi'.div_const _)).const_mul _)
    filter_upwards [regular_shift hd h hu 0] with p hp
    rw [add_zero] at hp
    have hg : 0 ≤ green S p := inv_nonneg.mpr hp.le
    simp only [Pi.add_apply,charged,pure,add_zero]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(pow_le_pow_left₀ (norm_nonneg _) (hm _ hp) _).trans ?_⟩
    have hu' := j_weight (abs_nonneg (stepSymbol S p))
    rw [sq_abs] at hu'
    have hw := mul_le_mul_of_nonneg_left hu'
      (show 0 ≤ (121/100:ℝ)^3 * green S p ^ 6 by positivity)
    linarith only [hw]
  rw [integral_const_mul,integral_add (hi.const_mul _) (hi'.div_const _),
    integral_const_mul,integral_div]
  linarith

end C710.HKS.Gap
