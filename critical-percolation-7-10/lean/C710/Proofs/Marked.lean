module

public import C710.Proofs.CubeStep

@[expose] public section


/-! Uniform Fourier bounds in §§2.2 and 3. -/

noncomputable section
namespace C710.Marked

open Numeric Diagrams MeasureTheory Inversion
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {C : ℝ}

/-- S03, lines 450–453. Each of the two marked steps supplies a factor z. -/
theorem two_steps (a : ℝ≥0∞) (D T : PositiveKernel d) (x : Site d) :
    conv (fun y => a * D y) (conv (fun y => a * D y) T) x =
      a^2 * conv (conv D D) T x := by
  rw [conv_scale, conv_scale, conv_comm D, conv_scale, conv_comm (conv D T) D,
    conv_assoc, sq, mul_assoc]

/-- S03, lines 450–453. The unweighted HKS majorants for one to three
two-point lines and two marked steps, with K₁ = 1.01 and K₂ = 1.09. -/
theorem marked (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hz : z S p ≤ 101 / 100) (hr : CubeStep.Regular S p (109 / 100))
    (n : ℕ) (_hn : 1 ≤ n) (hn' : n ≤ 3) (x : Site d) :
    let A := fun y => ENNReal.ofReal (z S p) * positiveStep S y
    conv A (conv A (convPow (positiveTau S p) n)) x ≤
      ENNReal.ofReal ((101/100)^2 * (109/100)^n * walkIntegral S n) := by
  dsimp only
  rw [two_steps, mul_assoc _ ((109/100 : ℝ)^n), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num)]
  rw [← Spread.pow_two]
  exact mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hz) 2)
    (CubeStep.unscaled (n := n) (by omega) h hu hr x)

/-- LEXP, lines 195 and 310. Only summability of the subcritical two-point
function is needed for the inversion used in L04. -/
def SubcriticalSum (S : Set (Site d)) : Prop :=
  ∀ p : unitInterval, z S p < zc S → Summable (tau S p)

/-- L04, line 195. The inverse multiplier of a convolution power is T̂_z^n. -/
theorem power (hs : Summable (tau S p)) (n : ℕ) :
    Represents (convPow (positiveTau S p) n) (fun k => fourier (tau S p) k ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact constant_represents
  | succ n ih =>
    simp only [convPow, pow_succ']
    rw [conv_comm]
    exact ih.convolve hs fun _ => measureReal_nonneg

/-- L04, line 195. The Euclidean frequency length dominates the box norm. -/
theorem norm_le (k : Frequency d) : ‖k‖ ≤ frequencyNorm k := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun j => k j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- L04, lines 110 and 195. Only the zeroth-order part of IF is needed. -/
theorem zeroth (hd : 7 ≤ d) (hC : 0 < C) (hf : fourierBound S p C)
    {k : Frequency d} (hk : k ∈ torusBox d) (hne : k ≠ 0) :
    ‖fourier (tau S p) k‖ ≤ C / ‖k‖ ^ 2 := by
  have hh := (hf k hk hne ⟨0, by omega⟩).2.2 0 (by decide)
  have hnorm := norm_pos_iff.mpr hne
  refine le_trans ?_ (div_le_div_of_nonneg_left hC.le (by positivity)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le k) 2))
  simpa using hh

/-- L04, line 195. Uniform t_z bound with an explicit finite constant
depending only on d and the constant in IF. -/
theorem triangle (hd : 7 ≤ d) (hC : 0 < C) (hf : fourierBound S p C)
    (hs : SubcriticalSum S) (hp : z S p < zc S) :
    tDiagram S p ≤ ENNReal.ofReal
      (∫ k : Frequency d, C^3 * (‖k‖ ^ (2*3))⁻¹ ∂torusMeasure d) := by
  apply iSup_le
  intro x
  rw [(power (hs p hp) 3).coeff]
  apply ENNReal.ofReal_le_ofReal
  refine (Complex.re_le_norm _).trans ?_
  unfold inverseCoeff
  apply norm_integral_le_of_norm_le ((Torus.inverse_power_integrable (h := 3)
    (d := d) (by omega)).const_mul _)
  filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
  have hc : ‖character (-k) x‖ = 1 := by simp [character, Complex.norm_exp]
  rw [norm_mul, hc, mul_one, norm_pow, pow_mul, ← inv_pow, ← mul_pow, ← div_eq_mul_inv]
  exact pow_le_pow_left₀ (norm_nonneg _) (zeroth hd hC hf hk.1 hk.2) _

end C710.Marked
