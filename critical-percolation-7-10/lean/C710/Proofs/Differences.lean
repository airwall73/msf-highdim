module

public import C710.Proofs.CriticalTransform

@[expose] public section


/-! Parseval for real summable coefficients and the multiplier in §2.1. -/

noncomputable section
namespace C710.Tails

open MeasureTheory Lace Symbol
open scoped ComplexConjugate

variable {d : ℕ} {f : Site d → ℝ}

/-- T05, lines 142–145. Parseval for absolutely summable real lattice
coefficients under the project's torus probability normalization. -/
theorem parseval (hf : Summable f) :
    HasSum (fun x => f x ^ 2) (∫ k, ‖fourier f k‖ ^ 2 ∂torusMeasure d) := by
  let A := fun (y : Site d) (k : Frequency d) =>
    (f y : ℂ) * (fourier f k * character (-k) y)
  have hc := Inversion.continuous_fourier hf
  have hi (y) : Integrable (A y) (torusMeasure d) :=
    Torus.integrable_continuous (by unfold A character; fun_prop)
  have hsum : Summable fun y => ∫ k, ‖A y k‖ ∂torusMeasure d := by
    have hn (k : Frequency d) (y : Site d) : ‖character (-k) y‖ = 1 := by
      simp [character, Complex.norm_exp]
    simp only [A, norm_mul, hn, mul_one, Complex.norm_real, integral_const_mul]
    exact hf.norm.mul_right _
  have h := hasSum_integral_of_summable_integral_norm hi hsum
  have he (k) : ∑' y, A y k = ((‖fourier f k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    conv_rhs => rhs; rw [fourier, Complex.conj_tsum]
    rw [← tsum_mul_left]
    exact tsum_congr fun y => by
      simp [A, character, ← Complex.exp_conj, Finset.sum_neg_distrib, mul_left_comm]
  have ha (y) : (∫ k, A y k ∂torusMeasure d) = ((f y ^ 2 : ℝ) : ℂ) := by
    unfold A
    rw [integral_const_mul]
    change (f y : ℂ) * inverseCoeff (fourier f) y = _
    rw [invert hf, Complex.ofReal_pow, sq]
  simp only [ha, he, integral_complex_ofReal] at h
  simpa only [Complex.ofReal_re] using Complex.hasSum_re h

/-- T03 and T05, lines 136–143. The actual second forward difference. -/
def forward (f : Site d → ℝ) (i : Fin d) (h : ℝ) (k : Frequency d) :=
  fourier f (k + Pi.single i h + Pi.single i h) -
    2 * fourier f (k + Pi.single i h) + fourier f k

/-- T05, line 143. The real multiplier of the centered difference. -/
def loss (t : ℝ) := 2 * (1 - Real.cos t)

/-- T05, line 143. Its square is exactly the fourth power of the chord. -/
theorem chord (t : ℝ) :
    loss t ^ 2 = ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 4 := by
  rw [show 4 = 2*2 by decide, pow_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq]
  simp [loss, Complex.norm_exp, Complex.exp_re]
  ring

/-- T05, line 143. The central difference is a Fourier series with real
coefficients, after shifting the frequency by h. -/
theorem difference_identity (hf : Summable f) (i : Fin d) (h : ℝ) (k : Frequency d) :
    forward f i h k =
      -fourier (fun x => f x * loss (h * x i)) (k + Pi.single i h) := by
  let v : Frequency d := Pi.single i h
  have hc (r : Frequency d) (x : Site d) :
      character (r+v) x = character r x * Complex.exp ((h * x i : ℝ) * Complex.I) := by
    have hv : phase v x = h * x i := by simp [v,phase,Pi.single_apply]
    rw [character, character, ← Complex.exp_add]
    change Complex.exp (Complex.I * (phase (r+v) x : ℂ)) = _
    rw [show phase (r+v) x = phase r x + phase v x by simp [phase, add_mul, Finset.sum_add_distrib],
      hv, Complex.ofReal_add]
    congr 1
    unfold phase
    ring
  have ht := (((summable_series hf (k+v+v)).hasSum.sub
    ((summable_series hf (k+v)).hasSum.mul_left 2)).add (summable_series hf k).hasSum).neg
  apply neg_eq_iff_eq_neg.mp
  symm
  apply HasSum.tsum_eq
  refine ht.congr_fun fun x => ?_
  simp only [show Pi.single i h = v from rfl, hc, Complex.ofReal_mul, loss, Complex.ofReal_sub, Complex.ofReal_ofNat,
    Complex.ofReal_one, Complex.ofReal_cos, Complex.ofReal_intCast]
  have hz (z : ℂ) : Complex.exp (z * Complex.I)^2 -
      2 * Complex.cos z * Complex.exp (z * Complex.I) + 1 = 0 := by
    rw [Complex.exp_mul_I]
    linear_combination Complex.sin z ^ 2 * Complex.I_sq - Complex.sin_sq_add_cos_sq z
  linear_combination (f x : ℂ) * character k x * hz ((h : ℂ) * x i)

/-- T05, lines 142–143. Use the centered difference in T03. Equivalently
this is the forward difference evaluated at k−heᵢ, on the same torus. -/
def squaredDifference (f : Site d → ℝ) (i : Fin d) (h : ℝ) :=
  ∫ k, ‖forward f i h (k - Pi.single i h)‖ ^ 2 ∂torusMeasure d

/-- T05, lines 142–145. Plancherel weight on each finite test set. -/
theorem weighted_difference (hf : Summable f) (i : Fin d) (h : ℝ) (s : Finset (Site d)) :
    ∑ x ∈ s, loss (h * x i) ^ 2 * f x ^ 2 ≤ squaredDifference f i h := by
  have hg : Summable (fun x => f x * loss (h * x i)) := by
    refine Summable.of_norm_bounded (hf.norm.mul_right 4) fun x => ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_le, loss]
    constructor <;> linarith [Real.neg_one_le_cos (h * x i), Real.cos_le_one (h * x i)]
  have hh := parseval hg
  simp_rw [squaredDifference, difference_identity hf, sub_add_cancel, norm_neg]
  rw [← hh.tsum_eq]
  apply le_trans _ (hh.summable.sum_le_tsum s (fun _ _ => sq_nonneg _))
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by rw [mul_pow, mul_comm])

end C710.Tails
