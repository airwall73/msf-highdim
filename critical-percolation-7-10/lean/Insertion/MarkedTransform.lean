module

public import Insertion.TauDerivatives

@[expose] public section


/-! N24, lines 707–726. The actual inserted line has two Fourier derivatives. -/
noncomputable section
namespace C710.Continuation.Derivative
open Orbit Numeric Spectral Criterion Lace Deconvolution Deconvolution.Endpt Symbol MeasureTheory Inversion

open Diagrams
open scoped ENNReal
variable {f g : Point → ℝ} {p : unitInterval}

theorem finite_sum (hf : Spectral.Finite f) : Summable f :=
  Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x =>
    le_mul_of_one_le_left (abs_nonneg (f x)) (one_le_pow₀
      (show 1 ≤ bracket x from le_add_of_nonneg_right (norm_nonneg _)))) hf)

theorem terms {x : Point} (hf : Summable f) (hg : Summable g) :
    Summable fun y => f y * g (x-y) :=
  ((hf.norm.mul_norm hg.norm).of_norm.comp_injective (displacements 10).injective).prod_factor x

theorem weighted_prod (f g : Point → ℝ) (x y : Point) :
    bracket x^2 * ‖f y*g (x-y)‖ ≤
      (bracket y^2 * |f y|) * (bracket (x-y)^2 * |g (x-y)|) := by
  have hl : bracket x ≤ bracket y * bracket (x-y) := by
    unfold bracket
    nlinarith [show ‖x‖ ≤ ‖y‖ + ‖x-y‖ from by simpa using norm_add_le y (x-y),
      mul_nonneg (norm_nonneg y) (norm_nonneg (x-y))]
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bracket_pos _).le hl 2)
    (by positivity : 0 ≤ |f y| * |g (x-y)|)).trans_eq (by ring)

def wt (f : Point → ℝ) (x : Point) := bracket x^2 * |f x|

theorem wt_convolution (hf : Spectral.Finite f) (hg : Spectral.Finite g) (x : Point) :
    wt (convolution f g) x ≤ convolution (wt f) (wt g) x := by
  have hs := terms (x := x) (finite_sum hf) (finite_sum hg)
  have ht : |convolution f g x| ≤ ∑' y, ‖f y * g (x-y)‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm hs.norm
  have hu := mul_le_mul_of_nonneg_left ht (sq_nonneg (bracket x))
  rw [← tsum_mul_left] at hu
  have hf' : Summable (wt f) := hf
  have hg' : Summable (wt g) := hg
  have hv := (hs.norm.mul_left (bracket x^2)).tsum_le_tsum
    (weighted_prod f g x) (terms (x := x) hf' hg')
  exact hu.trans hv

theorem finite_conv (hf : Spectral.Finite f) (hg : Spectral.Finite g) :
    Spectral.Finite (convolution f g) :=
  Summable.of_nonneg_of_le (g := wt (convolution f g)) (f := convolution (wt f) (wt g))
    (fun x => mul_nonneg (sq_nonneg (bracket x)) (abs_nonneg (convolution f g x)))
    (wt_convolution hf hg) (convolution_sum hf hg)

def pair (p : unitInterval) := convolution (tau nnSteps p) (tau nnSteps p)
def line (p : unitInterval) := convolution (pair p) walk

theorem line_finite (hp : p < pc nnSteps) : Spectral.Finite (line p) :=
  finite_conv (finite_conv (tau_finite hp) (tau_finite hp)) walk_finite

theorem line_mode (hp : p < pc nnSteps) (k : Wave) :
    fourier (line p) k = fourier (tau nnSteps p) k * fourier (tau nnSteps p) k *
      fourier walk k := by
  have hf := tau_finite hp
  rw [line,pair,convolution_eq (finite_sum (finite_conv hf hf)) (finite_sum walk_finite),
    convolution_eq (finite_sum hf) (finite_sum hf)]

theorem conv_ofReal (hf : Summable f) (hg : Summable g)
    (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x) :
    conv (fun x => ENNReal.ofReal (f x)) (fun x => ENNReal.ofReal (g x)) =
      fun x => ENNReal.ofReal (convolution f g x) := by
  funext x
  have hs : Summable fun y => f y * g (x-y) :=
    ((hf.norm.mul_norm hg.norm).of_norm.comp_injective (displacements 10).injective).prod_factor x
  rw [conv, convolution, ENNReal.ofReal_tsum_of_nonneg
    (fun y => mul_nonneg (hf' y) (hg' _)) hs]
  exact tsum_congr fun y => (ENNReal.ofReal_mul (hf' y)).symm

theorem pair_pos (p : unitInterval) (x : Point) : 0 ≤ pair p x :=
  tsum_nonneg fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg

theorem line_pos (p : unitInterval) (x : Point) : 0 ≤ line p x :=
  tsum_nonneg fun _ => mul_nonneg (pair_pos _ _) (walk_nonneg _)

theorem inserted_eq (hp : p < pc nnSteps) :
    inserted p = fun x => ENNReal.ofReal (line p x) := by
  have hs := Bootstrap.nn_sum hp
  have he : convPow (positiveTau nnSteps p) 2 = fun x => ENNReal.ofReal (pair p x) := by
    rw [convPow,Spread.pow_one]
    exact conv_ofReal hs hs (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
  rw [inserted,conv_comm,he]
  exact conv_ofReal (convolution_sum hs hs) (finite_sum walk_finite) (pair_pos _) walk_nonneg

end C710.Continuation.Derivative
