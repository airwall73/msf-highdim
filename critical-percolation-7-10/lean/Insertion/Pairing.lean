module

public import Insertion.ThreeGreens

@[expose] public section


/-! S12 and S14, lines 450–456 and 491–498. Pair a nonnegative
summable line with a represented kernel at the origin. The cosine
weight on the line gives precisely the centered difference. -/
noncomputable section
namespace C710.HKS.Double

open MeasureTheory Finset Torus Numeric Filter Diagrams Inversion Criterion Symbol
open scoped Topology ENNReal
variable {d : ℕ} {S : Set (Site d)} {f : Site d → ℝ}

def drop (u : Frequency d → ℝ) (k l : Frequency d) :=
  u l - (u (l+k) + u (l-k))/2

theorem flip_loss (hf : Summable f) (k l : Frequency d) :
    (fourier (fun x => f (-x)*weight k (-x)) l).re =
      drop (fun t => (fourier f t).re) k l := by
  have ha := cosine_sum hf
  have hh := (ha l).sub (((ha (l+k)).add (ha (l-k))).div_const 2)
  have he : Summable (fun x => f x * weight k x) := (Angular.loss_sum hf k).summable
  let t := fun x => f (-x)*weight k (-x)
  have ht : Summable t := (Equiv.neg (Site d)).summable_iff.mpr he
  have H : HasSum (fun x => t x * Real.cos (phase l x))
      (drop (fun t => (fourier f t).re) k l) := by
    apply (Equiv.neg (Site d)).hasSum_iff.mp
    refine hh.congr_fun fun x => ?_
    simp only [Function.comp_apply,Equiv.neg_apply,t,neg_neg]
    rw [show phase l (-x) = -phase l x by simp [phase],
    show phase (l+k) x = phase l x + phase k x by simp [phase,add_mul,sum_add_distrib],
    show phase (l-k) x = phase l x - phase k x by simp [phase,sub_mul,sum_sub_distrib],
    Real.cos_neg,Real.cos_add,Real.cos_sub,weight]
    ring
  exact (cosine_sum ht l).unique H

theorem pairing (hf : Summable f) (hp : ∀ x, 0 ≤ f x)
    {g : PositiveKernel d} {u : Frequency d → ℝ} {v : Frequency d → ℝ}
    (hv : ∀ l, (fourier f l).re = v l)
    (hr : Represents g (fun l => (u l:ℂ))) (k : Frequency d) (s : Finset (Site d)) :
    ∑ x ∈ s, g x * ENNReal.ofReal (f x) * ENNReal.ofReal (weight k x) ≤
      ENNReal.ofReal (∫ l, u l * drop v k l ∂torusMeasure d) := by
  let t := fun x => f (-x) * weight k (-x)
  have ht : Summable t := (Equiv.neg (Site d)).summable_iff.mpr (Angular.loss_sum hf k).summable
  have he := (hr.convolve ht (fun x => mul_nonneg (hp _) (weight_nonneg _ _))).coeff 0
  rw [conv_comm] at he
  have hi := integral_re (integrable_continuous ((continuous_fourier ht).mul hr.continuous))
  have hx : (inverseCoeff (fun l => fourier t l * (u l:ℂ)) 0).re =
      ∫ l, u l * drop v k l ∂torusMeasure d := by
    have hz (l : Frequency d) : character (-l) 0 = 1 := by simp [character]
    simp only [inverseCoeff,hz,mul_one]
    change (∫ l, (fourier t l * (u l:ℂ)).re ∂torusMeasure d) =
      (∫ l, fourier t l * (u l:ℂ) ∂torusMeasure d).re at hi
    rw [← hi]
    refine integral_congr_ae (Eventually.of_forall fun l => ?_)
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,t,flip_loss hf,hv]
    exact mul_comm _ _
  rw [hx] at he
  apply le_trans _ (le_of_eq he)
  simp only [conv,zero_sub,t,neg_neg,ENNReal.ofReal_mul (hp _),mul_assoc]
  exact ENNReal.sum_le_tsum _

theorem represented (h : Admissible S) (hf : Summable f) (hp : ∀ x, 0 ≤ f x)
    {v : Frequency d → ℝ} (hv : ∀ l, fourier f l = (v l:ℂ)) :
    Represents (conv (positiveStep S) (conv (positiveStep S) (fun x => ENNReal.ofReal (f x))))
      (fun l => ((stepSymbol S l ^ 2 * v l : ℝ) : ℂ)) := by
  have hd : Summable (stepKernel S) := by
    apply summable_of_ne_finset_zero (s := h.finite.toFinset)
    intro y hy
    simp [stepKernel,show y ∉ S from fun hy' => hy (h.finite.mem_toFinset.mpr hy')]
  have hn (x) : 0 ≤ stepKernel S x := by by_cases hx : x ∈ S <;> simp [stepKernel,hx]
  have hh := (((constant_represents.convolve hf hp).convolve hd hn).convolve hd hn)
  simp only [Spread.conv_atom_right,mul_one,hv,← Walk.real_step h] at hh
  simp only [Complex.ofReal_mul,sq,mul_assoc]
  exact hh

end C710.HKS.Double
