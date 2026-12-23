module

public import C710.Proofs.Iteration
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section


/-! Top derivative of a finite Fourier truncation, §2.4. -/

noncomputable section
namespace C710.Deconvolution

open Finset MeasureTheory Lace

variable {d : ℕ} {s L : ℝ} {m : ℕ} {f : Site d → ℝ}

/-- D02, lines 335–337. Spatial truncation in the supremum norm. -/
def box (d : ℕ) (L : ℝ) : Finset (Site d) :=
  (isCompact_closedBall (0 : Site d) L).finite_of_discrete.toFinset

/-- D02 and D05, lines 335–337 and 354–355. A finite Fourier series. -/
def series (t : Finset (Site d)) (a : Site d → ℂ) (k : Frequency d) : ℂ :=
  ∑ x ∈ t, a x * character k x

/-- D05, lines 354–355. The L^(5/2) norm on the normalized box. -/
def fiveHalves (u : Frequency d → ℂ) : ℝ :=
  (∫ k, ‖u k‖ ^ (5/2 : ℝ) ∂torusMeasure d) ^ (2/5 : ℝ)

/-- D04–D05, lines 348–355. Outstanding finite Fourier Hausdorff–Young
inequality at 5/3 on the normalized torus. The hypothesis is uniform over
all supports and arbitrary complex coefficients. -/
def FiniteHY (d : ℕ) : Prop :=
  ∀ (t : Finset (Site d)) (a : Site d → ℂ),
    fiveHalves (series t a) ≤ (∑ x ∈ t, ‖a x‖ ^ (5/3 : ℝ)) ^ (3/5 : ℝ)

/-- D05, lines 354–355. Each directional derivative multiplies a Fourier
coefficient by i times the corresponding coordinate. -/
def multiplier (i : Fin d) (m : ℕ) (f : Site d → ℝ) (x : Site d) : ℂ :=
  (f x : ℂ) * (Complex.I * (x i : ℂ)) ^ m

/-- D05, lines 354–355. Differentiate one character on the full periodic line. -/
theorem character_derivative (i : Fin d) (k : Frequency d) (x : Site d) (t : ℝ) :
    HasDerivAt (fun r => character (k + Pi.single i r) x)
      (character (k + Pi.single i t) x * (Complex.I * (x i : ℂ))) t := by
  have he (r : ℝ) : character (k + Pi.single i r) x =
      Complex.exp (Complex.I * ((Symbol.phase k x + r * (x i : ℝ) : ℝ) : ℂ)) := by
    simp [character, Symbol.phase, add_mul, sum_add_distrib, Pi.single_apply]
  simp_rw [he]
  have hh := ((((hasDerivAt_id' t).mul_const (x i : ℝ)).const_add
    (Symbol.phase k x)).ofReal_comp.const_mul Complex.I).cexp
  simpa only [one_mul, Complex.ofReal_intCast] using hh

/-- D05, lines 354–355. Iterated pure derivatives of the truncated
multiplier are precisely the indicated finite Fourier polynomials. -/
theorem series_derivative (t : Finset (Site d)) (i : Fin d) (f : Site d → ℝ)
    (k : Frequency d) (m : ℕ) :
    iteratedDeriv m (fun r => series t (fun x => (f x : ℂ)) (k + Pi.single i r)) =
      fun r => series t (multiplier i m f) (k + Pi.single i r) := by
  induction m with
  | zero => simp [series, multiplier]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    ext1 r
    apply HasDerivAt.deriv
    unfold series
    apply HasDerivAt.fun_sum (A := fun x a => multiplier i m f x *
      character (k + Pi.single i a) x)
    intro x _
    convert (character_derivative i k x r).const_mul (multiplier i m f x) using 1
    unfold multiplier
    rw [pow_succ]
    ring

/-- D05, lines 354–355. Bound |x_i|^m by L^(m−s) times the s-weight
on the truncation, with no loss at x_i = 0. -/
theorem multiplier_le (hs : 0 ≤ s) (hm : s < m) (i : Fin d) (f : Site d → ℝ)
    {x : Site d} (hx : x ∈ box d L) :
    ‖multiplier i m f x‖ ≤ L ^ ((m : ℝ)-s) * |bracket x ^ s * f x| := by
  have hx' : ‖x‖ ≤ L := by
    simpa [box, Metric.mem_closedBall] using hx
  have hL := (norm_nonneg x).trans hx'
  have hb : 0 ≤ bracket x := (bracket_pos _).le
  have hi := norm_le_pi_norm x i
  have ht : ‖x i‖ ≤ bracket x := hi.trans (le_add_of_nonneg_left zero_le_one)
  simp only [multiplier, norm_mul, norm_pow, Complex.norm_I, one_mul,
    ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg (weight_nonneg _ _), mul_comm, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hi' : |(x i : ℝ)| = ‖x i‖ := (Int.norm_eq_abs _).symm
  rw [hi', ← Real.rpow_natCast, show (m : ℝ) = (m-s : ℝ) + s by ring]
  rw [Real.rpow_add' (norm_nonneg _) (by linarith), add_sub_cancel_right]
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hi.trans hx') (sub_nonneg.mpr hm.le))
    (Real.rpow_le_rpow (norm_nonneg _) ht hs) (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg hL _)

/-- D05, lines 354–355. The ℓ^(5/3) input for Hausdorff–Young is at most
the full weighted norm times L^(m−s). -/
theorem truncated_weight (hs : 0 ≤ s) (hm : s < m) (hL : 0 ≤ L) (i : Fin d)
    (hf : weightedLp f s) :
    (∑ x ∈ box d L, ‖multiplier i m f x‖ ^ (5/3 : ℝ)) ^ (3/5 : ℝ) ≤
      L ^ ((m : ℝ)-s) * (∑' x, |bracket x ^ s * f x| ^ (5/3 : ℝ)) ^ (3/5 : ℝ) := by
  let A := L ^ ((m : ℝ)-s)
  let W := fun x => |bracket x ^ s * f x| ^ (5/3 : ℝ)
  have hA : 0 ≤ A := Real.rpow_nonneg hL _
  have hW (x) : 0 ≤ W x := by unfold W; positivity
  have hb : ∑ x ∈ box d L, ‖multiplier i m f x‖ ^ (5/3 : ℝ) ≤
      A ^ (5/3 : ℝ) * ∑' x, W x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((show Summable W from hf).sum_le_tsum (box d L) (fun x _ => hW x)) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    unfold W
    rw [← Real.mul_rpow hA (abs_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (multiplier_le hs hm i f hx) (by norm_num)
  have ht := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0 : ℝ) ≤ 3/5)
  rw [Real.mul_rpow (by positivity) (tsum_nonneg hW), ← Real.rpow_mul hA,
    show (5/3 : ℝ) * (3/5) = 1 by norm_num, Real.rpow_one] at ht
  exact ht

/-- D05, lines 354–355. For every m > s (in particular m = ⌈s⌉ when
s is nonintegral), the top derivative costs at most L^(m−s) times the
fixed full weighted norm, conditional on finite Hausdorff–Young. -/
theorem top_derivative (hy : FiniteHY d) (hs : 0 ≤ s) (hm : s < m) (hL : 0 ≤ L)
    (i : Fin d) (hf : weightedLp f s) :
    fiveHalves (fun k => iteratedDeriv m
      (fun r => series (box d L) (fun x => (f x : ℂ)) (k + Pi.single i r)) 0) ≤
      L ^ ((m : ℝ)-s) * (∑' x, |bracket x ^ s * f x| ^ (5/3 : ℝ)) ^ (3/5 : ℝ) := by
  simp only [series_derivative, Pi.single_zero, add_zero]
  exact (hy _ _).trans (truncated_weight hs hm hL i hf)

end C710.Deconvolution
