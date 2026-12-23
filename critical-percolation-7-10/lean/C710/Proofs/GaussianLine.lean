module

public import C710.Proofs.BoxMass
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

@[expose] public section


/-! The one-dimensional Gaussian estimate used in the paper's proof of T02. -/

noncomputable section
namespace C710.Gaussian

open Real
open scoped Real

variable {L t a : ℝ}

/-- T01, lines 132–134. Absolute summability of the lattice Gaussian
for every positive parameter, by comparison with geometric series. -/
theorem summable (ha : 0 < a) : Summable (fun n : ℤ => exp (-a * (n:ℝ)^2)) := by
  have hs : Summable (fun n : ℕ => exp (-a * (n:ℝ)^2)) := by
    refine (summable_geometric_of_lt_one (exp_pos (-a)).le (by simpa using ha)).of_nonneg_of_le
      (fun _ => (exp_pos _).le) ?_
    intro n
    rw [← exp_nat_mul,exp_le_exp]
    have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    linarith [mul_le_mul_of_nonneg_left hn ha.le]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using hs

/-- T01, line 133. Split one half of the exponent off at the nearest
integer and use the other half to sum all periodic images. -/
theorem image_square (ht : |t| ≤ 1/2) (n : ℤ) :
    t^2/2 + (n:ℝ)^2/8 ≤ ((n:ℝ)-t)^2 := by
  by_cases hn : n = 0
  · subst n
    norm_num
    nlinarith
  have h₁ : (1:ℝ) ≤ |(n:ℝ)| := by
    exact_mod_cast (show 1 ≤ |n| by
      rcases lt_or_gt_of_ne hn with h|h
      · rw [abs_of_neg h]; omega
      rw [abs_of_pos h]; omega)
  have h₂ := abs_sub_abs_le_abs_sub (n:ℝ) t
  have h₃ := pow_le_pow_left₀ (abs_nonneg t) (show |t| ≤ |(n:ℝ)-t| by linarith) 2
  have h₄ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ |(n:ℝ)|/2)
    (show |(n:ℝ)|/2 ≤ |(n:ℝ)-t| by linarith) 2
  rw [sq_abs,sq_abs] at h₃
  rw [div_pow,sq_abs,sq_abs] at h₄
  linarith

def image (L t : ℝ) (n : ℤ) := exp (-π * L^2 * ((n:ℝ)-t)^2)
def mass := ∑' n : ℤ, exp (-(π/8) * (n:ℝ)^2)

/-- T01, lines 133–134. The periodic images have a common summable
majorant after removing the central Gaussian factor. -/
theorem periodized (hL : 1 ≤ L) (ht : |t| ≤ 1/2) :
    Summable (image L t) ∧
      ∑' n, image L t n ≤ exp (-π * L^2 * t^2 / 2) * mass := by
  have hb (n : ℤ) : image L t n ≤
      exp (-π * L^2 * t^2 / 2) * exp (-(π/8) * (n:ℝ)^2) := by
    rw [image,← exp_add,exp_le_exp]
    have hm := mul_le_mul_of_nonneg_left (image_square ht n) (by positivity : 0 ≤ π * L^2)
    have hl := mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ L^2)
      (by positivity : 0 ≤ π * (n:ℝ)^2)
    linarith
  have hg := (summable (by positivity : 0 < π/8)).mul_left (exp (-π * L^2 * t^2 / 2))
  have hs := hg.of_nonneg_of_le (fun _ => (exp_pos _).le) hb
  refine ⟨hs,(hs.tsum_le_tsum hb hg).trans_eq ?_⟩
  rw [tsum_mul_left,mass]

def wave (L k : ℝ) (n : ℤ) : ℂ :=
  (exp (-π * (L^2)⁻¹ * (n:ℝ)^2) : ℂ) * Complex.exp (Complex.I * (k * (n:ℝ) : ℝ))

/-- T01, lines 132–134. Absolute summability also holds after modulation. -/
theorem wave_sum (hL : 1 ≤ L) (k : ℝ) : Summable (wave L k) := by
  apply Summable.of_norm
  have hs := summable (by positivity : 0 < π*(L^2)⁻¹)
  refine hs.congr fun n => ?_
  rw [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,exp_zero,mul_one]
  simp only [neg_mul]

/-- T01, lines 133–134. Poisson summation with phase convention +ikx.
Here t is the frequency in cycles per lattice spacing. -/
theorem poisson (hL : 1 ≤ L) (t : ℝ) :
    (∑' n, wave L (2*π*t) n) = (L:ℂ) * (↑(∑' n, image L t n) : ℂ) := by
  have ha : 0 < (L^2)⁻¹ := by positivity
  have hp := Complex.tsum_exp_neg_quadratic
    (by rw [Complex.ofReal_re]; exact ha : 0 < ((↑((L^2)⁻¹) : ℂ)).re) (Complex.I * t)
  have hr : 1 / (↑((L^2)⁻¹) : ℂ) ^ (1 / 2 : ℂ) = (L:ℂ) := by
    have h : (1:ℝ) / ((L^2)⁻¹) ^ (1 / 2 : ℝ) = L := by
      rw [Real.rpow_div_two_eq_sqrt _ ha.le,Real.rpow_one,sqrt_inv,sqrt_sq (by positivity)]
      simp
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_cpow ha.le,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal h
  rw [hr] at hp
  refine Eq.trans ?_ (hp.trans ?_)
  · apply tsum_congr
    intro n
    rw [wave,Complex.ofReal_exp,← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro n
  rw [image,Complex.ofReal_exp,← mul_assoc Complex.I,← pow_two,Complex.I_sq]
  push_cast
  rw [div_inv_eq_mul]
  congr 1
  ring

/-- T01, lines 133–134. The one-dimensional Fourier bound on [-π,π]. -/
theorem wave_bound (hL : 1 ≤ L) {k : ℝ} (hk : |k| ≤ π) :
    ‖∑' n, wave L k n‖ ≤ L * mass * exp (-(1/(8*π)) * L^2 * k^2) := by
  let u := k/(2*π)
  have hu : |u| ≤ 1/2 := by
    rw [show u = k/(2*π) from rfl,abs_div,abs_of_pos (by positivity : 0 < 2*π),
      div_le_iff₀ (by positivity)]
    linarith
  have h := poisson hL u
  rw [show 2*π*u = k by unfold u; field_simp] at h
  have hn : 0 ≤ ∑' n, image L u n := tsum_nonneg fun _ => (exp_pos _).le
  rw [h,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ L),abs_of_nonneg hn]
  refine (mul_le_mul_of_nonneg_left (periodized hL hu).2 (by linarith : 0 ≤ L)).trans_eq ?_
  rw [show -π * L^2 * u^2 / 2 = -(1/(8*π)) * L^2 * k^2 by unfold u; field_simp; ring]
  ring

end C710.Gaussian
