module

public import C710.Proofs.CosineMass
public import C710.Proofs.HKSBootstrap

@[expose] public section


/-! The ordinary lace denominator at subcriticality. -/
noncomputable section
namespace C710.Spectral

open Filter Topology Finset Lace Criterion Deconvolution Deconvolution.Endpt

variable {d j : ℕ} {S : Set (Site d)} {f N F T : Site d → ℝ} {B c : ℝ}
  {k : Frequency d} {i : Fin d} {p : unitInterval}

open Symbol

theorem CosineMass.variation (hf : CosineMass S f) (hk : k ∈ torusBox d) :
    |(fourier f 0).re - (fourier f k).re| ≤
      (181/1000 - ∑' x, |f x|) * (1-stepSymbol S k) := by
  have hh : HasSum (fun x => f x * (1-Real.cos (phase k x)))
      ((fourier f 0).re - (fourier f k).re) := by
    refine ((cosine_sum hf.sum 0).sub (cosine_sum hf.sum k)).congr_fun fun x => ?_
    simp [phase,mul_sub]
  rw [← hh.tsum_eq,← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hh.summable.norm).trans
  apply le_trans _ (hf.loss hk)
  apply le_of_eq
  exact tsum_congr fun x => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]

/-- S15, lines 506–510. At zero the product identity and the exact step mass
give F̂(0) = 1/(1+zχ), in particular a positive number. -/
theorem origin (h : Admissible S) (hf : Summable f)
    (hp : 0 < zc S) (he : fourier (tau S p) 0 * fourier (denominator S (z S p) f) 0 =
      fourier (numerator f) 0) :
    (fourier (denominator S (z S p) f) 0).re =
      (1+z S p * ∑' x, tau S p x)⁻¹ ∧ 0 < (fourier (denominator S (z S p) f) 0).re := by
  have hz : 0 ≤ z S p := mul_nonneg (Nat.cast_nonneg _) p.property.1
  have ht : 0 ≤ ∑' x, tau S p x := tsum_nonneg fun _ => MeasureTheory.measureReal_nonneg
  have hh : 0 < 1+z S p * ∑' x, tau S p x := by positivity
  have h0 := denominator_eq h.finite hf (z S p) 0
  rw [step_zero h.finite hp,one_mul,← he,fourier_zero (tau S p)] at h0
  have hr := congrArg Complex.re h0
  simp only [Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hr
  suffices ha : (fourier (denominator S (z S p) f) 0).re = (1+z S p * ∑' x, tau S p x)⁻¹ by
    exact ⟨ha,ha.symm ▸ inv_pos.mpr hh⟩
  rw [← one_div,eq_div_iff hh.ne']
  linarith

/-- S15, lines 506–511. The joint allowance 0.181 is spent only once
in the numerator lower bound and the cosine difference. -/
theorem increment (h : Admissible S) (hne : S.Nonempty) (hpc : 0 < zc S)
    (hf : CosineMass S f) (p : unitInterval) (hk : k ∈ torusBox d) :
    z S p * (819/1000) * (1-stepSymbol S k) ≤
      (fourier (denominator S (z S p) f) k).re - (fourier (denominator S (z S p) f) 0).re := by
  let M := ∑' x, |f x|
  have hj := step_abs_le h.finite hne k
  have h0 : -M ≤ (fourier f 0).re := by
    rw [fourier_zero,Complex.ofReal_re]
    apply (abs_le.mp _).1
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf.sum.norm
  have hn : 0 ≤ 1-stepSymbol S k := sub_nonneg.mpr (abs_le.mp hj).2
  have hv : -((181/1000-M) * (1-stepSymbol S k)) ≤
      stepSymbol S k * ((fourier f 0).re - (fourier f k).re) := by
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hj).trans (hf.variation hk)
  have hz : 0 ≤ z S p := mul_nonneg (Nat.cast_nonneg _) p.property.1
  rw [denominator_eq h.finite hf.sum,denominator_eq h.finite hf.sum,step_zero h.finite hpc,
    one_mul,← Walk.real_step h,numerator_eq hf.sum,numerator_eq hf.sum]
  simp only [Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_re,zero_mul,sub_zero]
  rw [mul_assoc]
  convert mul_le_mul_of_nonneg_left
    (show 819/1000*(1-stepSymbol S k) ≤ (1+(fourier f 0).re) -
      stepSymbol S k * (1+(fourier f k).re) by
        linarith [mul_le_mul_of_nonneg_right h0 hn]) hz using 1
  ring

end C710.Spectral
