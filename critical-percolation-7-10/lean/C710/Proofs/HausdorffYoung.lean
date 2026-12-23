module

public import C710.Proofs.PairStrip

@[expose] public section


/-! Hausdorff–Young with constant one. -/
noncomputable section
namespace C710.Deconvolution.HY

open MeasureTheory Finset Filter Topology Complex.HadamardThreeLines
open scoped ComplexConjugate

variable {d : ℕ} {p q : ℝ} {z : ℂ} {g : Frequency d → ℂ}
variable (t : Finset (Site d)) (a : Site d → ℂ) {r : ℝ}

theorem untilt (x : ℂ) (hp : p * (1-r) = 1) :
    tilt p x ((2*r : ℝ) : ℂ) = x := by
  have he : (p:ℂ)-1-p/2*((2*r : ℝ) : ℂ) = 0 := by
    push_cast
    have h : (p:ℂ)*(1-r) = 1 := by exact_mod_cast hp
    linear_combination h
  rw [tilt,he]; simp

theorem dual_test (x : ℂ) (hq : 2 < q) (hr : q*r = 1) :
    x * tilt q (conj x) ((2*r : ℝ) : ℂ) = ((‖x‖ ^ q : ℝ) : ℂ) := by
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow (show q ≠ 0 by linarith)]
  have he : (q:ℂ)-1-q/2*((2*r : ℝ) : ℂ) = ((q-2:ℝ) : ℂ) := by
    push_cast
    have h : (q:ℂ)*r = 1 := by exact_mod_cast hr
    linear_combination -h
  rw [tilt,he,← mul_assoc,Complex.mul_conj,Complex.norm_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  rw [← Real.rpow_def_of_pos (norm_pos_iff.mpr hx),← Real.rpow_two,
    ← Real.rpow_add (norm_pos_iff.mpr hx)]
  ring_nf

/-- D04, lines 348–355. Hausdorff–Young for finite lattice polynomials
and every q > 2, with reciprocal r and conjugate p. -/
theorem finite (hp : 0 < p) (hq : 2 < q) (hr : q*r = 1) (hc : p*(1-r) = 1) :
    mass q (series t a) ^ r ≤ (∑ x ∈ t, ‖a x‖ ^ p) ^ (1-r) := by
  have hr' : 0 < r := by nlinarith
  have hz : ((2*r:ℝ) : ℂ) ∈ verticalClosedStrip 0 1 := by
    change 0 ≤ (↑(2*r:ℝ) : ℂ).re ∧ (↑(2*r:ℝ) : ℂ).re ≤ 1
    rw [Complex.ofReal_re]
    constructor <;> nlinarith
  have hg : Continuous fun k => conj (series t a k) := by
    have hh := series_cont t a
    fun_prop
  have h := three_lines t a hg hp hq hz
  have hm : 0 ≤ mass q (series t a) := integral_nonneg fun _ => by positivity
  simp only [pair,mass,untilt _ hc,dual_test _ hq hr,integral_complex_ofReal,
    Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs, Complex.ofReal_re,
    show 1-2*r/2 = 1-r by ring] at h
  change |mass q (series t a)| ≤ ((∑ x ∈ t, ‖a x‖ ^ p) * mass q (series t a)) ^ (1-r) at h
  rw [abs_of_nonneg hm, Real.mul_rpow (by positivity) hm] at h
  rcases hm.eq_or_lt with he|he
  · rw [← he,Real.zero_rpow hr'.ne']
    positivity
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos he (1-r))
  rw [← Real.rpow_add he,show r + (1-r) = 1 by ring,Real.rpow_one]
  exact h

/-- D05, lines 354–355. Discharge the finite 5/3 input at the exact constant. -/
theorem five_thirds (d : ℕ) : FiniteHY d := by
  intro t a
  simpa only [show (1:ℝ)-2/5 = 3/5 by norm_num, fiveHalves,mass] using
    finite t a (p := 5/3) (q := 5/2) (r := 2/5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

end C710.Deconvolution.HY
