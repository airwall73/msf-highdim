module

public import C710.Proofs.CriticalEquation
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section


/-! Passage to the limit in the critical lace equation, §2.3. -/

noncomputable section
namespace C710.Lace

open MeasureTheory Filter Topology Asymptotics

variable {d : ℕ} {S : Set (Site d)} {u : ℕ → Site d → ℝ}
  {f : Site d → ℝ} {p : ℕ → unitInterval} {U : Frequency d → ℂ}

/-- K04, line 310. Consequences required of the weak L² limit. Use tests
given by continuous functions times indicators of measurable sets.
The uniform L¹ bound follows from the asserted uniform L² bound. -/
structure WeakLimit (S : Set (Site d)) (p : ℕ → unitInterval) (U : Frequency d → ℂ) : Prop where
  integrable : Integrable U (torusMeasure d)
  inverse : ∀ x, inverseCoeff U x = (tau S (pc S) x : ℂ)
  bound : ∃ B : ℝ, ∀ n, (∫ k, ‖fourier (tau S (p n)) k‖ ∂torusMeasure d) ≤ B
  tests : ∀ g : Frequency d → ℂ, Continuous g → ∀ A : Set (Frequency d), MeasurableSet A →
    Tendsto (fun n => ∫ k in A, g k * fourier (tau S (p n)) k ∂torusMeasure d)
      atTop (𝓝 (∫ k in A, g k * U k ∂torusMeasure d))

/-- K05, line 310. An absolute mass bound for a signed multiplier. -/
theorem multiplier_le (hf : Summable f) (k : Frequency d) :
    ‖fourier f k‖ ≤ ∑' x, |f x| := by
  simpa [character, Complex.norm_exp, fourier] using
    norm_tsum_le_tsum_norm (summable_series hf k).norm

/-- K05, line 310. The uniform error in the numerator is at most the
ℓ¹ error in the lace kernel. -/
theorem numerator_error (hc : Converges u f) (n : ℕ) (k : Frequency d) :
    ‖fourier (numerator (u n)) k - fourier (numerator f) k‖ ≤ ∑' x, |u n x - f x| := by
  rw [numerator_eq (hc.source n), numerator_eq hc.target, add_sub_add_left_eq_sub]
  exact difference (hc.source n) hc.target _

/-- K05, line 310. A uniform denominator error tending to zero. -/
theorem denominator_error (hs : Admissible S) (hne : S.Nonempty) (ha : Approach S p)
    (hc : Converges u f) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ n, 0 ≤ r n ∧ ∀ k,
      ‖fourier (denominator S (zc S) f) k -
        fourier (denominator S (z S (p n)) (u n)) k‖ ≤ r n := by
  let M := ∑' x, |numerator f x|
  let r := fun n => |z S (p n) - zc S| * M + zc S * (∑' x, |u n x - f x|)
  refine ⟨r, ?_, fun n => ?_⟩
  · simpa [r] using (((ha.limit.sub_const (zc S)).abs.mul_const M).add
      (hc.norm.const_mul (zc S)))
  have hm : 0 ≤ M := tsum_nonneg fun _ => abs_nonneg _
  have hz := ha.positive
  have hδ : 0 ≤ ∑' x, |u n x - f x| := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨by unfold r; positivity, fun k => ?_⟩
  have hj : ‖fourier (stepKernel S) k‖ ≤ 1 := by
    rw [← Walk.real_step hs, Complex.norm_real, Real.norm_eq_abs]
    exact Symbol.step_abs_le hs.finite hne k
  have hp : 0 ≤ z S (p n) := mul_nonneg (Nat.cast_nonneg _) (p n).property.1
  rw [denominator_eq hs.finite hc.target, denominator_eq hs.finite (hc.source n)]
  let j := fourier (stepKernel S) k
  let N := fourier (numerator f) k
  let V := fourier (numerator (u n)) k
  change ‖1 - (zc S : ℂ) * (j*N) - (1 - (z S (p n) : ℂ) * (j*V))‖ ≤ r n
  rw [show 1 - (zc S : ℂ) * (j*N) - (1 - (z S (p n) : ℂ) * (j*V)) =
    ((z S (p n)-zc S : ℝ) : ℂ) * (j*N) + (z S (p n) : ℂ) * (j*(V-N)) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hj).trans
      (multiplier_le (numerator_sum hc.target) k)) (abs_nonneg _)
  exact mul_le_mul (ha.below n).le ((mul_le_of_le_one_left (norm_nonneg _) hj).trans
    (numerator_error hc n k)) (by positivity) hz.le

/-- K05, line 310. Convert the uniform errors into a bound on each test
integral, using only uniform L¹ control of the subcritical transforms. -/
theorem test_error {g v t a b : Frequency d → ℂ} {r δ B : ℝ}
    (hg : Continuous g) (ht : Continuous t) (hb : Continuous b)
    (he : ∀ k, v k * t k = a k) (hr : 0 ≤ r) (hd : 0 ≤ δ)
    (hf : ∀ k, ‖g k - v k‖ ≤ r) (hn : ∀ k, ‖a k - b k‖ ≤ δ)
    (hB : (∫ k, ‖t k‖ ∂torusMeasure d) ≤ B) (A : Set (Frequency d)) :
    ‖(∫ k in A, g k * t k ∂torusMeasure d) - ∫ k in A, b k ∂torusMeasure d‖ ≤ r*B + δ := by
  have hi := Torus.integrable_continuous (show Continuous fun k => g k * t k from hg.mul ht)
  have hj := Torus.integrable_continuous hb
  have h1 := Torus.integrable_continuous ht
  have h2 : Integrable (fun k => r * ‖t k‖ + δ) (torusMeasure d) :=
    (h1.norm.const_mul r).add (integrable_const δ)
  rw [← integral_sub hi.integrableOn hj.integrableOn]
  refine (norm_integral_le_of_norm_le h2.integrableOn ?_).trans
    ((setIntegral_le_integral h2 (Eventually.of_forall fun _ => by dsimp; positivity)).trans ?_)
  · filter_upwards with k
    rw [show g k * t k - b k = (g k - v k) * t k + (a k - b k) by rw [← he]; ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hn k))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf k) (norm_nonneg _)
  rw [integral_add (h1.norm.const_mul r) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hB hr) _

/-- K05, line 310. Pass to the limit against indicators of every
measurable set and identify the two products almost everywhere. -/
theorem critical_equation (hs : Admissible S) (hne : S.Nonempty) (ha : Approach S p)
    (hc : Converges u f) (he : Equation S p u) (ht : Marked.SubcriticalSum S)
    (hw : WeakLimit S p U) :
    (fun k => fourier (denominator S (zc S) f) k * U k) =ᵐ[torusMeasure d]
      fourier (numerator f) := by
  let g := fourier (denominator S (zc S) f)
  have hn := Inversion.continuous_fourier (numerator_sum hc.target)
  have hg : Continuous g := by
    have hj := Torus.step_continuous hs.finite
    change Continuous (fun k => fourier (denominator S (zc S) f) k)
    simp_rw [denominator_eq hs.finite hc.target, ← Walk.real_step hs]
    fun_prop
  have hk : IsCompact (torusBox d) := isCompact_Icc
  obtain ⟨K, hK⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  have hd : 0 < d := by
    by_contra! hz
    obtain ⟨x, hx⟩ := hne
    exact hs.nonzero ((show x = 0 by ext i; exact (by have := i.isLt; omega)) ▸ hx)
  have hgu : Integrable (fun k => g k * U k) (torusMeasure d) := by
    apply hw.integrable.bdd_mul (c := K) hg.aestronglyMeasurable
    filter_upwards [Torus.almost_everywhere_box d hd] with k h
    exact hK k h.1
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hgu (Torus.integrable_continuous hn)
  intro A hA _
  apply tendsto_nhds_unique (hw.tests g hg A hA)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨r, hr, hr'⟩ := denominator_error hs hne ha hc
  obtain ⟨B, hB⟩ := hw.bound
  have hh := (hr.mul_const B).add hc.norm
  rw [zero_mul, zero_add] at hh
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    test_error hg (Inversion.continuous_fourier (ht _ (ha.below n))) hn
      (he n) (hr' n).1 (tsum_nonneg fun _ => abs_nonneg _) (hr' n).2
      (numerator_error hc n) (hB n) A) hh

end C710.Lace
