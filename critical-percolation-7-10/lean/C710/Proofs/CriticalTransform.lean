module

public import C710.Proofs.ClusterPositive

@[expose] public section


/-! The critical transform along the K01 subsequence, §2.3. -/

noncomputable section
namespace C710.Lace

open MeasureTheory Filter Topology

variable {d : ℕ} {S : Set (Site d)} {p : ℕ → unitInterval} {C : ℝ}
  {u : ℕ → Site d → ℝ} {f : Site d → ℝ} {U : Frequency d → ℂ}

/-- T04 and K04, lines 147 and 310. Recover p ↑ p_c from the sequence of z. -/
theorem Approach.parameters (ha : Approach S p) :
    StrictMono p ∧ Tendsto p atTop (𝓝 (pc S)) := by
  have hdeg : 0 < (degree S : ℝ) := pos_of_mul_pos_left ha.positive (pc S).property.1
  refine ⟨fun i j hij => ?_, tendsto_subtype_rng.mpr ?_⟩
  · exact (mul_lt_mul_iff_right₀ hdeg).mp (ha.increasing hij)
  simpa [zc, z, hdeg.ne'] using ha.limit.div_const (degree S : ℝ)

/-- K04, line 310. Candidate transform on the K01 subsequence. The value
assigned by division at zero has no effect on any torus integral. -/
def transform (S : Set (Site d)) (f : Site d → ℝ) (k : Frequency d) : ℂ :=
  fourier (numerator f) k / fourier (denominator S (zc S) f) k

/-- K04 and K05, lines 309–310. Convergence of both multipliers. -/
theorem multipliers (h : S.Finite) (ha : Approach S p) (hc : Converges u f)
    (k : Frequency d) :
    Tendsto (fun n => fourier (numerator (u n)) k) atTop (𝓝 (fourier (numerator f) k)) ∧
    Tendsto (fun n => fourier (denominator S (z S (p n)) (u n)) k) atTop
      (𝓝 (fourier (denominator S (zc S) f) k)) := by
  have ht : Tendsto (fun n => fourier (numerator (u n)) k) atTop
      (𝓝 (fourier (numerator f) k)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => numerator_error hc n k) hc.norm
  refine ⟨ht, ?_⟩
  simp_rw [fun n => denominator_eq h (hc.source n), denominator_eq h hc.target]
  exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp ha.limit).mul
    (ht.const_mul (fourier (stepKernel S) k))).const_sub _

/-- K04 and K07, lines 310–312. The bounded subcritical transforms preclude
a zero of the limiting denominator at any fixed nonzero frequency. -/
theorem regular (hd : 7 ≤ d) (h : S.Finite) (ha : Approach S p) (hc : Converges u f)
    (he : Equation S p u) (hC : 0 < C) (hf : ∀ n, fourierBound S (p n) C)
    {k : Frequency d} (hk : k ∈ torusBox d) (hne : k ≠ 0) :
    fourier (denominator S (zc S) f) k ≠ 0 := by
  obtain ⟨hN,hF⟩ := multipliers h ha hc k
  intro hz
  rw [hz] at hF
  have hh := hF.norm.mul_const (C / ‖k‖ ^ 2)
  rw [norm_zero, zero_mul] at hh
  have hn : fourier (numerator f) k = 0 := by
    apply norm_le_zero_iff.mp
    refine le_of_tendsto_of_tendsto' hN.norm hh fun n => ?_
    rw [← he n k, norm_mul]
    exact mul_le_mul_of_nonneg_left (Marked.zeroth hd hC (hf n) hk hne) (norm_nonneg _)
  rw [denominator_eq h hc.target, hn, mul_zero, mul_zero, sub_zero] at hz
  exact one_ne_zero hz

/-- K04, line 310. In fact the selected sequence converges pointwise on
the punctured box. Eventual division follows from the preceding lemma. -/
theorem point_limit (hd : 7 ≤ d) (h : S.Finite) (ha : Approach S p) (hc : Converges u f)
    (he : Equation S p u) (hC : 0 < C) (hf : ∀ n, fourierBound S (p n) C)
    {k : Frequency d} (hk : k ∈ torusBox d) (hne : k ≠ 0) :
    Tendsto (fun n => fourier (tau S (p n)) k) atTop (𝓝 (transform S f k)) := by
  obtain ⟨hN,hF⟩ := multipliers h ha hc k
  have hz := regular hd h ha hc he hC hf hk hne
  apply (hN.div hF hz).congr'
  filter_upwards [hF.eventually_ne hz] with n hn
  rw [Pi.div_apply, ← he n k, mul_div_cancel_left₀ _ hn]

/-- K04, line 310. Positivity and the exact Euclidean infrared ceiling
pass through the pointwise limit. -/
theorem spectral (hd : 7 ≤ d) (h : Admissible S) (ha : Approach S p)
    (hs : Marked.SubcriticalSum S) (hC : 0 < C) (hf : ∀ n, fourierBound S (p n) C)
    (hl : ∀ᵐ k ∂torusMeasure d,
      Tendsto (fun n => fourier (tau S (p n)) k) atTop (𝓝 (U k))) : SpectralBound U := by
  refine ⟨C, hC, ?_⟩
  filter_upwards [hl, Torus.almost_everywhere_box d (by omega)] with k ht hk
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
  refine ⟨tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)
    (ht.congr (fun n => (Inversion.real_tau h (p n) k).symm)), ?_, ?_⟩
  · exact ge_of_tendsto hr (Eventually.of_forall fun n =>
      positive_fourier h (hs _ (ha.below n)) k)
  apply le_of_tendsto (hr.const_mul _)
  filter_upwards with n
  have hb : ‖fourier (tau S (p n)) k‖ ≤ C / frequencyNorm k ^ 2 := by
    simpa using (hf n k hk.1 hk.2 ⟨0, by omega⟩).2.2 0 (by decide)
  rw [mul_comm]
  exact (le_div_iff₀ (pow_pos (frequency_pos hk.2) 2)).mp ((Complex.re_le_norm _).trans hb)

/-- K04, line 310. An integrable majorant for IF on the punctured box. -/
def envelope (C : ℝ) (k : Frequency d) := C / ‖k‖ ^ 2

/-- K04, line 310. The common bound belongs to L¹. -/
theorem envelope_integrable (hd : 7 ≤ d) (C : ℝ) :
    Integrable (envelope C) (torusMeasure d) := by
  unfold envelope
  simpa [div_eq_mul_inv] using
    (Torus.inverse_power_integrable (d := d) (h := 1) (by omega)).const_mul C

/-- K04, line 310. Dominated convergence gives all continuous tests on
measurable sets. The finite-measure box is compact. -/
theorem test_limit (hd : 7 ≤ d) (ha : Approach S p) (hs : Marked.SubcriticalSum S)
    (hC : 0 < C) (hf : ∀ n, fourierBound S (p n) C)
    (hl : ∀ᵐ k ∂torusMeasure d,
      Tendsto (fun n => fourier (tau S (p n)) k) atTop (𝓝 (U k)))
    (g : Frequency d → ℂ) (hg : Continuous g) (A : Set (Frequency d)) :
    Tendsto (fun n => ∫ k in A, g k * fourier (tau S (p n)) k ∂torusMeasure d)
      atTop (𝓝 (∫ k in A, g k * U k ∂torusMeasure d)) := by
  obtain ⟨K,hK⟩ := (show IsCompact (torusBox d) from isCompact_Icc).exists_bound_of_continuousOn
    hg.continuousOn
  apply tendsto_integral_of_dominated_convergence (fun k => K * envelope C k)
  · exact fun n => (hg.mul (Inversion.continuous_fourier (hs _ (ha.below n)))).aestronglyMeasurable
  · exact ((envelope_integrable hd C).const_mul K).integrableOn
  · intro n
    apply ae_restrict_of_ae
    filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
    rw [norm_mul]
    exact mul_le_mul (hK _ hk.1) (Marked.zeroth hd hC (hf n) hk.1 hk.2) (norm_nonneg _)
      ((norm_nonneg _).trans (hK k hk.1))
  exact ae_restrict_of_ae (hl.mono fun k hk => hk.const_mul _)

/-- K04, line 310. The selected sequence converges even in mean square,
since the square of the common majorant is integrable for d > 4. -/
theorem mean_square (hd : 7 ≤ d) (ha : Approach S p) (hs : Marked.SubcriticalSum S)
    (hC : 0 < C) (hf : ∀ n, fourierBound S (p n) C)
    (hl : ∀ᵐ k ∂torusMeasure d,
      Tendsto (fun n => fourier (tau S (p n)) k) atTop (𝓝 (U k))) :
    Tendsto (fun n => ∫ k, ‖fourier (tau S (p n)) k - U k‖ ^ 2 ∂torusMeasure d)
      atTop (𝓝 0) := by
  have hm (n) := (Inversion.continuous_fourier (hs _ (ha.below n))).aestronglyMeasurable
    (μ := torusMeasure d)
  have hu := aestronglyMeasurable_of_tendsto_ae _ hm hl
  rw [← show (∫ _k, (0 : ℝ) ∂torusMeasure d) = 0 by simp]
  apply tendsto_integral_of_dominated_convergence
    (fun k => (2*C)^2 * (‖k‖^(2*2))⁻¹)
  · exact fun n => ((hm n).sub hu).norm.pow _
  · exact (Torus.inverse_power_integrable (h := 2) (by omega)).const_mul _
  · intro n
    filter_upwards [hl, Torus.almost_everywhere_box d (by omega)] with k ht hk
    have hb (i) := Marked.zeroth hd hC (hf i) hk.1 hk.2
    have hU := le_of_tendsto ht.norm (Eventually.of_forall hb)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_mul, ← inv_pow, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ((add_le_add (hb n) hU).trans ?_)
    exact le_of_eq (by ring)
  filter_upwards [hl] with k hk
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hk).pow 2

/-- K04, line 310. Recover the critical coefficients by character tests
and T04. Subcritical summability suffices for Fourier inversion. -/
theorem inverse_limit (hd : 7 ≤ d) (ha : Approach S p) (hs : Marked.SubcriticalSum S)
    (hC : 0 < C) (hf : ∀ n, fourierBound S (p n) C)
    (hl : ∀ᵐ k ∂torusMeasure d,
      Tendsto (fun n => fourier (tau S (p n)) k) atTop (𝓝 (U k))) (x : Site d) :
    inverseCoeff U x = (tau S (pc S) x : ℂ) := by
  have ht := test_limit hd ha hs hC hf hl (fun k => character (-k) x)
    (by unfold character; fun_prop) Set.univ
  simp only [Measure.restrict_univ, mul_comm (character _ x)] at ht
  apply tendsto_nhds_unique ht
  have hx := Coupling.tau_tendsto S ha.parameters.1.monotone ha.parameters.2 x
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp hx).congr
  exact fun n => (invert (hs _ (ha.below n)) x).symm

/-- K04, line 310. The precise multiplier tests used in K05, including
the inverse transform, follow from IF and subcritical lace convergence. -/
theorem weak_limit (hd : 7 ≤ d) (h : Admissible S) (ha : Approach S p)
    (hs : Marked.SubcriticalSum S) (hc : Converges u f) (he : Equation S p u)
    (hC : 0 < C) (hf : ∀ n, fourierBound S (p n) C) :
    WeakLimit S p (transform S f) ∧ SpectralBound (transform S f) ∧
    Tendsto (fun n => ∫ k, ‖fourier (tau S (p n)) k - transform S f k‖ ^ 2 ∂torusMeasure d)
      atTop (𝓝 0) := by
  have hl : ∀ᵐ k ∂torusMeasure d,
      Tendsto (fun n => fourier (tau S (p n)) k) atTop (𝓝 (transform S f k)) :=
    (Torus.almost_everywhere_box d (by omega)).mono fun _ hk =>
      point_limit hd h.finite ha hc he hC hf hk.1 hk.2
  have ht (n) := Inversion.continuous_fourier (hs _ (ha.below n))
  have hb (n) : ∀ᵐ k ∂torusMeasure d, ‖fourier (tau S (p n)) k‖ ≤ envelope C k :=
    (Torus.almost_everywhere_box d (by omega)).mono fun _ hk =>
      Marked.zeroth hd hC (hf n) hk.1 hk.2
  have hi := envelope_integrable hd C
  refine ⟨⟨?_, inverse_limit hd ha hs hC hf hl, ⟨_, fun n => integral_mono_ae
    (Torus.integrable_continuous (ht n)).norm hi (hb n)⟩,
    fun g hg A _ => test_limit hd ha hs hC hf hl g hg A⟩,
    spectral hd h ha hs hC hf hl, mean_square hd ha hs hC hf hl⟩
  apply hi.mono' (aestronglyMeasurable_of_tendsto_ae _ (fun n => (ht n).aestronglyMeasurable) hl)
  filter_upwards [hl, ae_all_iff.mpr hb] with k hk hk'
  exact le_of_tendsto hk.norm (Eventually.of_forall hk')

end C710.Lace
