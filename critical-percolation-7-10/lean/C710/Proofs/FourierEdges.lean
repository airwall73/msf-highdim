module

public import C710.Proofs.StripPower
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section


/-! Orthogonality and the two boundary estimates for D04. -/
noncomputable section
namespace C710.Deconvolution.HY

open MeasureTheory Finset Filter Topology Complex.HadamardThreeLines
open scoped ComplexConjugate

variable {d : ℕ} {p q : ℝ} {z : ℂ} {g : Frequency d → ℂ}
variable (t : Finset (Site d)) (a : Site d → ℂ)

theorem series_cont : Continuous (series t a) := by
  unfold series character
  fun_prop

theorem orthogonal (x y : Site d) (u v : ℂ) :
    (∫ k, (u * character k x) * conj (v * character k y) ∂torusMeasure d) =
      if x = y then u * conj v else 0 := by
  have he (k : Frequency d) : (u * character k x) * conj (v * character k y) =
      (u * conj v) * character k (x-y) := by
    rw [map_mul,mul_mul_mul_comm]
    congr 1
    unfold character
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Pi.sub_apply, Int.cast_sub,
      mul_sub, sum_sub_distrib,Complex.ofReal_sub]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul]
  split_ifs with h
  · subst y
    simp [character, integral_const, probReal_univ]
  · rw [Torus.integral_character (sub_ne_zero.mpr h),mul_zero]

/-- D04, lines 348–355. Exact finite Parseval with complex coefficients. -/
theorem parseval :
    (∫ k, ‖series t a k‖ ^ 2 ∂torusMeasure d) = ∑ x ∈ t, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  have he (k) : ((‖series t a k‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ t, ∑ y ∈ t, a x * character k x * conj (a y * character k y) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp [series,map_sum,sum_mul,mul_sum]
    rw [sum_comm]
  simp_rw [he]
  have hi (x y : Site d) : Integrable
      (fun k => a x * character k x * conj (a y * character k y)) (torusMeasure d) :=
    Torus.integrable_continuous (by unfold character; fun_prop)
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  apply sum_congr rfl
  intro x hx
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  simp_rw [orthogonal]
  simp [hx,Complex.mul_conj,Complex.normSq_eq_norm_sq]

def pair (p q : ℝ) (g : Frequency d → ℂ) (z : ℂ) : ℂ :=
  ∫ k, series t (fun x => tilt p (a x) z) k * tilt q (g k) z ∂torusMeasure d

def mass (q : ℝ) (g : Frequency d → ℂ) : ℝ :=
  ∫ k, ‖g k‖ ^ q ∂torusMeasure d

theorem mass_int (hg : Continuous g) (hq : 0 ≤ q) :
    Integrable (fun k => ‖g k‖ ^ q) (torusMeasure d) :=
  Torus.integrable_continuous (hg.norm.rpow_const fun _ => Or.inr hq)

theorem pair_le (hg : Continuous g) (hp : 0 < p * (1-z.re/2)) (hq : 0 < q * (1-z.re/2)) :
    ‖pair t a p q g z‖ ≤
    (∑ x ∈ t, ‖a x‖ ^ (p * (1-z.re/2))) * mass (q * (1-z.re/2)) g := by
  rw [pair, mass, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((mass_int hg hq.le).const_mul _) (ae_of_all _ fun k => ?_)
  rw [norm_mul,tilt_norm _ hq]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum ?_)) (by positivity)
  exact fun x _ => by rw [norm_mul,unit_mode,mul_one,tilt_norm _ hp]

theorem square (x : ℂ) (hr : 0 < p) (hz : z.re = 1) :
    ‖tilt p x z‖ ^ 2 = ‖x‖ ^ p := by
  rw [tilt_norm _ (show 0 < p * (1-z.re/2) by rw [hz]; linarith),
    ← Real.rpow_mul_natCast (norm_nonneg _)]
  congr 1
  rw [hz]
  push_cast
  ring

/-- D04, lines 348–355. The right edge uses Cauchy–Schwarz and orthogonality. -/
theorem right_edge (hg : Continuous g) (hp : 0 < p) (hq : 0 < q) (hz : z.re = 1) :
    ‖pair t a p q g z‖ ≤ ((∑ x ∈ t, ‖a x‖ ^ p) * mass q g) ^ (1/2 : ℝ) := by
  let f := series t (fun x => tilt p (a x) z)
  let v := fun k => tilt q (g k) z
  have hf : Continuous f := series_cont _ _
  have h1 : MemLp (fun k => ‖f k‖) 2 (torusMeasure d) :=
    (memLp_two_iff_integrable_sq hf.norm.aestronglyMeasurable).2
      (Torus.integrable_continuous (hf.norm.pow 2))
  have h2 : MemLp (fun k => ‖v k‖) 2 (torusMeasure d) := by
    apply (memLp_two_iff_integrable_sq (tilt_meas hg q z).norm.aestronglyMeasurable).2
    simp_rw [square _ hq hz]
    exact mass_int hg hq.le
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun k => norm_nonneg (f k)) (ae_of_all _ fun k => norm_nonneg (v k))
    (by simpa using h1 : MemLp _ (ENNReal.ofReal 2) (torusMeasure d))
    (by simpa using h2 : MemLp _ (ENNReal.ofReal 2) (torusMeasure d))
  simp only [Real.rpow_two,f,v,parseval,square _ hp hz,square _ hq hz] at h
  rw [Real.mul_rpow (by positivity) (show 0 ≤ mass q g from integral_nonneg fun k => by positivity)]
  exact (norm_integral_le_integral_norm _).trans (by simp only [norm_mul]; exact h)

end C710.Deconvolution.HY
