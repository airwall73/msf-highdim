module

public import Insertion.HKSStage

@[expose] public section


/-! S12/S14, lines 450–456, 491–501. Control of the translated
two-step pairing by the absolute angular difference. -/
noncomputable section
namespace C710.HKS.Double
open MeasureTheory Finset Torus Numeric Filter Diagrams Inversion Criterion Symbol
open scoped Topology ENNReal
variable {d : ℕ} {S : Set (Site d)} {f : Site d → ℝ}

theorem weighted_mode (hf : Summable f) {v : Frequency d → ℝ}
    (hv : ∀ l, fourier f l = (v l:ℂ)) (k l : Frequency d) :
    fourier (fun x => f x * weight k x) l = (drop v k l : ℂ) := by
  have ha (j) : HasSum (fun x => (f x:ℂ) * character j x) (v j:ℂ) :=
    by rw [← hv]; exact (Lace.summable_series hf j).hasSum
  unfold drop
  push_cast
  apply HasSum.tsum_eq
  refine ((ha l).sub (((ha (l+k)).add (ha (l-k))).div_const 2)).congr_fun fun x => ?_
  have he (a) : character a x = Complex.exp ((phase a x:ℂ)*Complex.I) := by
    rw [mul_comm]; rfl
  simp only [he,weight]
  rw [show phase (l+k) x = phase l x + phase k x by simp [phase,add_mul,sum_add_distrib],
    show phase (l-k) x = phase l x - phase k x by simp [phase,sub_mul,sum_sub_distrib]]
  push_cast
  rw [Complex.cos,neg_mul,add_mul,sub_mul,Complex.exp_add,sub_eq_add_neg _ (_*Complex.I),Complex.exp_add]
  ring

theorem shifted (hf : Summable f) (hp : ∀ x, 0 ≤ f x)
    {g : PositiveKernel d} {u v : Frequency d → ℝ}
    (hv : ∀ l, fourier f l = (v l:ℂ))
    (hr : Represents g (fun l => (u l:ℂ))) (k : Frequency d) (z : Site d) :
    conv (fun x => ENNReal.ofReal (f x) * ENNReal.ofReal (weight k x)) g z ≤
      ENNReal.ofReal (∫ l, |u l * drop v k l| ∂torusMeasure d) := by
  let t := fun x => f x * weight k x
  have ht : Summable t := (Angular.loss_sum hf k).summable
  have he := (hr.convolve ht (fun x => mul_nonneg (hp _) (weight_nonneg _ _))).coeff z
  simp only [t,ENNReal.ofReal_mul (hp _)] at he
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
  unfold inverseCoeff
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  simp only [weighted_mode hf hv]
  simp [character,Complex.norm_exp,abs_mul,mul_comm]

end C710.HKS.Double
