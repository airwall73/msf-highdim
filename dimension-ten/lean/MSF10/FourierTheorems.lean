import MSF10.OdeBlock
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Fourier identities for absolutely summable kernels on the ten-dimensional lattice. -/

noncomputable section

namespace MSF10

open MeasureTheory
open WP2 (Site)
open scoped Classical ComplexConjugate

open private character_add character_norm character_neg character_continuous
  fourier_summable fourier_coefficient_zero fourier_integrable from MSF10.OdeBlock

/-- [PROVED] The normalized box integral of a lattice character is the delta at zero.
The product of one-dimensional integrals is computed in the deleted-edge resolvent block. -/
theorem characterOrthogonality (x : Site dd) :
    torusIntegral (fun k => character k x) = if x = 0 then 1 else 0 :=
  characterOrthogonality_proved x

private theorem character_neg_frequency (k : Frequency) (x : Site dd) :
    character (-k) x = character k (-x) := by
  simp only [character, phase, Pi.neg_apply, Int.cast_neg, neg_mul, mul_neg]

/-- [PROVED] An absolutely summable kernel has an integrable Fourier transform whose
inverse coefficients recover the kernel at every site. -/
theorem fourierInversion (f : Site dd → ℂ) (hf : Summable (fun x => ‖f x‖)) :
    Integrable (fourier f) torusMeasure ∧ ∀ x, inverseFourier (fourier f) x = f x := by
  refine ⟨fourier_integrable hf, fun x => ?_⟩
  have hshift : Summable (fun y : Site dd => ‖f (y + x)‖) :=
    (Equiv.addRight x).summable_iff.mpr hf
  -- Translating the kernel reduces the inversion integral to its zero coefficient.
  calc
    inverseFourier (fourier f) x = torusIntegral (fourier (fun y => f (y + x))) := by
      apply congrArg torusIntegral
      funext k
      change (∑' y, f y * character k y) * character (-k) x =
        ∑' y, f (y + x) * character k y
      rw [← (Equiv.addRight x).tsum_eq (fun y => f y * character k y), ← tsum_mul_right]
      apply tsum_congr
      intro y
      rw [mul_assoc, character_neg_frequency, ← character_add]
      simp
    _ = f (0 + x) := fourier_coefficient_zero hshift
    _ = f x := by rw [zero_add]

/-- [PROVED] The Fourier transform of a convolution of absolutely summable real
kernels is the pointwise product of their transforms. -/
theorem fourierConvolution (f g : Site dd → ℝ) (hf : Summable (fun x => |f x|))
    (hg : Summable (fun x => |g x|)) (k : Frequency) :
    fourier (fun x => (conv f g x : ℂ)) k =
      fourier (fun x => (f x : ℂ)) k * fourier (fun x => (g x : ℂ)) k :=
  fourierConvolution_proved f g hf hg k

private theorem phase_add_single (k : Frequency) (x : Site dd) (i : Fin dd) (t : ℝ) :
    phase (k + Pi.single i t) x = phase k x + t * (x i : ℝ) := by
  simp [phase, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul]

private theorem coordDeriv_fourier_re (f : Site dd → ℂ) (i : Fin dd)
    (hf : Summable (fun x => ‖f x‖))
    (hweighted : Summable (fun x => ‖f x * (Complex.I * (x i : ℂ))‖))
    (k : Frequency) :
    coordDeriv i (fun q => (fourier f q).re) k =
      (fourier (fun x => f x * (Complex.I * (x i : ℂ))) k).re := by
  let g (x : Site dd) := f x * (Complex.I * (x i : ℂ))
  have hterm (x : Site dd) (t : ℝ) :
      HasDerivAt (fun s : ℝ => f x * character (k + Pi.single i s) x)
        (g x * character (k + Pi.single i t) x) t := by
    have hphase : HasDerivAt (fun s => phase (k + Pi.single i s) x) (x i : ℝ) t := by
      simpa only [phase_add_single, id, one_mul] using
        (((hasDerivAt_id t).mul_const (x i : ℝ)).const_add (phase k x))
    simpa only [g, character, Complex.ofReal_intCast, mul_assoc, mul_comm, mul_left_comm] using
      (hphase.ofReal_comp.const_mul Complex.I).cexp.const_mul (f x)
  have hseries : HasDerivAt (fun t : ℝ => fourier f (k + Pi.single i t))
      (fourier g (k + Pi.single i 0)) 0 :=
    hasDerivAt_tsum hweighted hterm
      (fun x t => by rw [norm_mul, character_norm, mul_one])
      ((fourier_summable hf (k + Pi.single i 0)).of_norm) 0
  simpa only [coordDeriv, Function.comp_def, Complex.reCLM_apply, Pi.single_zero, add_zero, g]
    using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hseries).deriv

/-- [PROVED] Multiplication by squared displacement transforms to the negative
frequency Laplacian when the kernel and its squared-displacement weighting are summable. -/
theorem fourierWeightedLaplacian (f : Site dd → ℝ) (hf : Summable (fun x => |f x|))
    (hweighted : Summable (fun x => normsq x * |f x|)) (k : Frequency) :
    fourierReal (fun x => normsq x * f x) k = -laplacian (fourierReal f) k := by
  let first (i : Fin dd) (x : Site dd) : ℂ := (f x : ℂ) * (Complex.I * (x i : ℂ))
  let second (i : Fin dd) (x : Site dd) : ℂ := first i x * (Complex.I * (x i : ℂ))
  have hsecond (i : Fin dd) (x : Site dd) :
      second i x = -(((x i : ℝ) ^ 2 * f x : ℝ) : ℂ) := by
    dsimp only [second, first]
    push_cast
    linear_combination ((x i : ℂ) ^ 2 * (f x : ℂ)) * Complex.I_sq
  have hsecondNorm (i : Fin dd) (x : Site dd) : ‖second i x‖ = (x i : ℝ) ^ 2 * |f x| := by
    rw [hsecond, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hsecondSum (i : Fin dd) : Summable (fun x => ‖second i x‖) :=
    hweighted.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => by
      rw [hsecondNorm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact Finset.single_le_sum (f := fun j : Fin dd => (x j : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hfirstSum (i : Fin dd) : Summable (fun x => ‖first i x‖) :=
    (hf.add (hsecondSum i)).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => by
      have hcoord : |(x i : ℝ)| ≤ 1 + (x i : ℝ) ^ 2 := by
        have hsq := sq_nonneg (|(x i : ℝ)| - 1)
        rw [sub_sq, sq_abs] at hsq
        linarith [abs_nonneg (x i : ℝ)]
      calc
        ‖first i x‖ = |f x| * |(x i : ℝ)| := by
          simp only [first, norm_mul, Complex.norm_I, ← Complex.ofReal_intCast, Complex.norm_real,
            Real.norm_eq_abs, one_mul]
        _ ≤ |f x| * (1 + (x i : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hcoord (abs_nonneg _)
        _ = |f x| + ‖second i x‖ := by
          rw [hsecondNorm]
          ring
  have hfNorm : Summable (fun x => ‖(f x : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hf
  have hderiv (i : Fin dd) :
      coordDeriv i (fourierReal f) = fun q => (fourier (first i) q).re :=
    funext fun q => coordDeriv_fourier_re _ i hfNorm (hfirstSum i) q
  have hsecondDeriv (i : Fin dd) :
      coordDeriv i (coordDeriv i (fourierReal f)) k = (fourier (second i) k).re := by
    rw [hderiv i]
    exact coordDeriv_fourier_re _ i (hfirstSum i) (hsecondSum i) k
  have hcoeff (x : Site dd) : (∑ i, second i x) = -((normsq x * f x : ℝ) : ℂ) := by
    simp only [hsecond, normsq, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
      ← Finset.sum_neg_distrib, Finset.sum_mul]
  have hlap : laplacian (fourierReal f) k = -fourierReal (fun x => normsq x * f x) k := by
    unfold laplacian
    simp only [hsecondDeriv, ← Complex.re_sum, fourierReal, ← Complex.neg_re, fourier]
    rw [← Summable.tsum_finsetSum (fun i _ => (fourier_summable (hsecondSum i) k).of_norm),
      ← tsum_neg]
    congr 1
    apply tsum_congr
    intro x
    rw [← Finset.sum_mul, hcoeff, neg_mul]
  rw [hlap, neg_neg]

/-- [PROVED] The integral of the squared Fourier norm equals the sum of the
squared coefficient norms for an absolutely summable kernel. -/
theorem fourierPlancherel (f : Site dd → ℂ) (hf : Summable (fun x => ‖f x‖)) :
    Integrable (fun k => ‖fourier f k‖ ^ 2) torusMeasure ∧
      torusIntegral (fun k => ‖fourier f k‖ ^ 2) = ∑' x, ‖f x‖ ^ 2 := by
  obtain ⟨hF, hInverse⟩ := fourierInversion f hf
  have hbound (k : Frequency) : ‖‖fourier f k‖‖ ≤ ∑' x, ‖f x‖ := by
    simpa only [norm_norm, fourier, norm_mul, character_norm, mul_one] using
      norm_tsum_le_tsum_norm (fourier_summable hf k)
  have hnormSq : Integrable (fun k => ‖fourier f k‖ ^ 2) torusMeasure := by
    simpa only [pow_two] using
      hF.norm.mul_bdd hF.aestronglyMeasurable.norm (Filter.Eventually.of_forall hbound)
  refine ⟨hnormSq, ?_⟩
  let term (x : Site dd) (k : Frequency) := conj (f x) * (fourier f k * character (-k) x)
  have htermNorm (x : Site dd) (k : Frequency) : ‖term x k‖ = ‖f x‖ * ‖fourier f k‖ := by
    simp only [term, norm_mul, Complex.norm_conj, character_norm, mul_one]
  have hterm (x : Site dd) : Integrable (term x) torusMeasure := by
    refine (hF.norm.const_mul ‖f x‖).mono' ?_
      (Filter.Eventually.of_forall fun k => (htermNorm x k).le)
    exact aestronglyMeasurable_const.mul
      (hF.aestronglyMeasurable.mul
        (((character_continuous x).comp continuous_neg).aestronglyMeasurable))
  have habsolute : Summable (fun x => ∫ k, ‖term x k‖ ∂torusMeasure) := by
    simp_rw [htermNorm, integral_const_mul]
    exact hf.mul_right _
  have hsum : (fun k => ((‖fourier f k‖ ^ 2 : ℝ) : ℂ)) = fun k => ∑' x, term x k := by
    funext k
    have hconj : conj (fourier f k) = ∑' x, conj (f x) * character (-k) x := by
      simp only [fourier, Complex.conj_tsum, map_mul, character_neg_frequency, character_neg]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, hconj, ← tsum_mul_right]
    apply tsum_congr
    intro x
    dsimp only [term]
    rw [mul_right_comm, mul_assoc]
  apply Complex.ofReal_injective
  unfold torusIntegral
  rw [← integral_complex_ofReal, hsum, ← integral_tsum_of_summable_integral_norm hterm habsolute,
    Complex.ofReal_tsum]
  apply tsum_congr
  intro x
  calc
    (∫ k, term x k ∂torusMeasure) = conj (f x) * inverseFourier (fourier f) x :=
      integral_const_mul _ _
    _ = _ := by rw [hInverse x, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

end MSF10
