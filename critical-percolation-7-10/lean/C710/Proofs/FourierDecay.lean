module

public import C710.Proofs.Marked
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

@[expose] public section


/-! The Riemann–Lebesgue step in the endpoint argument of §2.4. -/

noncomputable section
namespace C710.Deconvolution

open Filter Topology MeasureTheory Asymptotics Finset
open scoped ENNReal Real

variable {d : ℕ}

/-- D14, line 406. Dual variable x/(2π) for the normalized Fourier character. -/
def dual (x : Site d) : StrongDual ℝ (Frequency d) :=
  ∑ i : Fin d, ((x i : ℝ) / (2 * π)) •
    (ContinuousLinearMap.proj i : Frequency d →L[ℝ] ℝ)

theorem dual_apply (x : Site d) (k : Frequency d) :
    dual x k = (∑ i, k i * (x i : ℝ)) / (2 * π) := by
  rw [dual, _root_.sum_apply, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  simp [div_eq_mul_inv, mul_comm, mul_assoc]

/-- D14, line 406. Euclidean escape also escapes compact subsets of the dual space. -/
theorem dual_escape (d : ℕ) : Tendsto (dual (d := d)) (atInfinity d) (cocompact _) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have ht : Tendsto (euclidean (d := d)) (atInfinity d) atTop := tendsto_comap
  apply tendsto_atTop_mono' _ _ (ht.atTop_div_const (show 0 < 2 * π by positivity))
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
  let k : Frequency d := fun i => x i
  have hk : ‖k‖ ≤ euclidean x := Marked.norm_le k
  have he : dual x k = euclidean x ^ 2 / (2 * π) := by
    rw [dual_apply, euclidean, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    simp [k, pow_two]
  have hu := (dual x).le_opNorm k
  rw [he, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hu
  apply le_of_mul_le_mul_right _ hx
  rw [div_mul_eq_mul_div, ← sq]
  exact hu.trans (mul_le_mul_of_nonneg_left hk (norm_nonneg _))

/-- D14, line 406. Convert Mathlib's 2π Fourier phase to the paper's convention. -/
theorem dual_character (x : Site d) (k : Frequency d) :
    (Real.fourierChar (-(dual x k)) : ℂ) = character (-k) x := by
  rw [Real.fourierChar_apply, dual_apply, mul_neg, mul_div_cancel₀ _ (by positivity)]
  simp [character, sum_neg_distrib, mul_comm]

/-- D14, line 406. Riemann–Lebesgue for the actual normalized box integral. -/
theorem riemann_lebesgue (F : Frequency d → ℂ) :
    Tendsto (inverseCoeff F) (atInfinity d) (𝓝 0) := by
  let c := (ENNReal.ofReal ((2 * π) ^ d))⁻¹
  have ht := (tendsto_integral_exp_smul_cocompact ((torusBox d).indicator F)
    volume).comp (dual_escape d)
  have hh := ht.const_smul c.toReal
  rw [smul_zero] at hh
  apply hh.congr
  intro x
  change c.toReal • (∫ k, Real.fourierChar (-(dual x k)) • (torusBox d).indicator F k) =
    inverseCoeff F x
  rw [← Set.indicator_smul, integral_indicator (show MeasurableSet (torusBox d) from measurableSet_Icc),
    inverseCoeff, torusMeasure, integral_smul_measure]
  simp only [Circle.smul_def, dual_character, smul_eq_mul, mul_comm, c]

/-- WEAK, lines 391–405. The still required full-torus weak derivative
identities tested on characters. H is the difference of inverse coefficients
and F i is its multiplier's pure (d−2)-nd weak derivative in direction i. -/
structure WeakModes (H : Site d → ℝ) where
  F : Fin d → Frequency d → ℂ
  integrable : ∀ i, Integrable (F i) (torusMeasure d)
  tests : ∀ i x, inverseCoeff (F i) x = (Complex.I * (x i : ℂ)) ^ (d-2) * (H x : ℂ)

/-- D14, lines 405–406. Each pure derivative gives decay with its coordinate power. -/
theorem coordinate {H : Site d → ℝ} (h : WeakModes H) (i : Fin d) :
    Tendsto (fun x => |(x i : ℝ)| ^ (d-2) * |H x|) (atInfinity d) (𝓝 0) := by
  have ht := (riemann_lebesgue (h.F i)).norm
  simp only [h.tests, norm_mul, norm_pow, Complex.norm_I, one_mul, norm_zero,
    Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_intCast] at ht
  exact ht

/-- D14, line 406. The largest coordinate controls the Euclidean power.
The finite sum avoids any choice of a direction along the sequence. -/
theorem radial_bound (hd : 7 ≤ d) (x : Site d) (m : ℕ) :
    euclidean x ^ m ≤ (Real.sqrt d)^m * ∑ i, |(x i : ℝ)|^m := by
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset (Fin d)) (fun i => |(x i : ℝ)|)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  have he : euclidean x ≤ Real.sqrt d * |(x i : ℝ)| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _j : Fin d, |(x i : ℝ)| ^ 2 := by
        refine sum_le_sum fun j hj => ?_
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hi j hj) 2
      _ = _ := by simp
  refine le_trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) he m) ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => |(x j : ℝ)|^m)
    (fun _ _ => by positivity) (mem_univ i)) (by positivity)

/-- D14, lines 405–407. The difference coefficient is o(|x|^(2−d)),
given the character tests of WEAK. -/
theorem difference_decay (hd : 7 ≤ d) {H : Site d → ℝ} (h : WeakModes H) :
    IsLittleO (atInfinity d) H (fun x => euclidean x ^ (2 - (d : ℝ))) := by
  have ht : Tendsto (euclidean (d := d)) (atInfinity d) atTop := tendsto_comap
  have hn : ∀ᶠ x : Site d in atInfinity d, euclidean x ^ (2 - (d : ℝ)) = 0 → H x = 0 := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
    exact fun he => False.elim ((Real.rpow_pos_of_pos hx _).ne' he)
  rw [isLittleO_iff_tendsto' hn, tendsto_zero_iff_norm_tendsto_zero]
  have hsum := tendsto_finsetSum (f := fun i x => |(x i : ℝ)| ^ (d-2) * |H x|)
    (a := fun _ => (0 : ℝ)) univ (fun i _ => coordinate h i)
  rw [sum_const_zero] at hsum
  have hb := hsum.const_mul ((Real.sqrt d)^(d-2))
  rw [mul_zero] at hb
  apply squeeze_zero (fun _ => norm_nonneg _) _ hb
  intro x
  have he : (2 : ℝ) - d = -((d-2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hp : 0 ≤ euclidean x := Real.sqrt_nonneg _
  rw [he, Real.rpow_neg hp, Real.rpow_natCast, div_inv_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg hp _), ← sum_mul, ← mul_assoc, mul_comm |H x|]
  exact mul_le_mul_of_nonneg_right (radial_bound hd x _) (abs_nonneg _)

end C710.Deconvolution
