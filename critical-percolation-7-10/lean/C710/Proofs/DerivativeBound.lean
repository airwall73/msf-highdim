module

public import C710.Proofs.QuotientBound
public import C710.Proofs.InteriorDecay

@[expose] public section


/-! Interior quotient estimate with all derivative bounds discharged. -/

noncomputable section
namespace C710.Deconvolution

open MeasureTheory Jet Criterion Filter Lace Wrap Topology

variable {d : ℕ} {N F f : Site d → ℝ} {s L c : ℝ} {S : Set (Site d)}

/-- D06 and D08, lines 357–364 and 379–385. There is no derivative
cost in the open ball where the cutoff vanishes. -/
theorem inside_zero (hL : 1 ≤ L) (hg : Gap F L c) (N : Site d → ℝ) (i : Fin d)
    {k : Frequency d} (hk : k ∈ torusBox d) (hr : frequencyNorm k < 1/L) (n : ℕ) :
    directional i (clipped N F (cutoff d) L) n k = 0 := by
  have h₀ : Tendsto (fun t : ℝ => k + Pi.single i t) (𝓝 0) (𝓝 k) := by
    simpa only [Pi.single_zero,add_zero] using (path_smooth i k).continuous.tendsto 0
  have he : Jet.line i k (clipped N F (cutoff d) L) =ᶠ[𝓝 0] fun _ => (0:ℂ) := by
    filter_upwards [(mask_zero hL hk hr).comp_tendsto h₀] with t ht
    simp only [Function.comp_apply,Pi.zero_apply,mask] at ht
    unfold Jet.line clipped
    rw [ht,zero_mul]
  rw [← at_zero (clip_smooth hL hg N),he.iteratedDeriv_eq]
  simp

/-- D08, lines 379–388. The order m derivative has an integrable
high remainder of size O(L^(m−s)) with a common periodic cutoff. -/
theorem derivative_bound (hd : 7 ≤ d) (hs : 9/2 ≤ s) (hsd : s ≤ (d:ℝ)-2)
    (mn : Moment N (9/4) 1) (mf : Moment F (9/4) 1) (wn : weightedLp N s)
    (wf : weightedLp F s) (hf : LowDerivatives F)
    (hc : 0 < c) (hg : ∀ᶠ L in atTop, Gap F L c) :
    Top N F s (cutoff d) := by
  obtain ⟨C,hC,h⟩ := quotient_bound hd mn hf hc ⌈s⌉₊
  obtain ⟨B,hB,hb⟩ := joint hd hs mn mf wn wf
  refine ⟨C + C*B,by positivity,?_⟩
  filter_upwards [hg,eventually_ge_atTop (1:ℝ)] with L hgap hL
  intro i
  obtain ⟨w,hw,hwi,hwb,hwn,hwf⟩ := hb L hL i
  let u := L ^ ((⌈s⌉₊:ℝ)-s)
  have hu : 0 ≤ u := by unfold u; positivity
  refine ⟨directional i (clipped N F (cutoff d) L),fun k => C * u * w k,rfl,
    fun j _ => clip_steps hL hgap N i j,hwi.const_mul _,?_,?_⟩
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hwb (mul_nonneg hC hu)).trans
    change C * u * B ≤ (C+C*B)*u
    nlinarith [mul_nonneg hC hu]
  · filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
    have hp := (norm_pos_iff.mpr hk.2).trans_le (Marked.norm_le k)
    have hq := charge hs hL hw hwn hwf k
    rcases le_or_gt (1/L) (frequencyNorm k) with hr|hr
    · have hh := estimate hd hs hsd hp hL hr hq hC (h L hL hgap i k hk.1 hr)
      simp only [low,hr,↓reduceIte]
      exact hh.trans (add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hC hB))
          (by positivity)) le_rfl)
    · rw [inside_zero hL hgap N i hk.1 hr,norm_zero]
      simp only [low,not_le.mpr hr,↓reduceIte,mul_zero,zero_add]
      exact mul_nonneg (mul_nonneg hC hu) (zero_le_one.trans hq.one)

/-- D06 and D08, lines 335–389. The internal interior estimate for
the actual critical kernel uses the symmetry already proved in K02. -/
theorem critical_interior (hd : 7 ≤ d) (h : Admissible S) : CriticalInterior S := by
  intro f hf s hs hsd hu
  obtain ⟨_,hf',c,hc,hg⟩ := hf.truncation h.finite
  refine ⟨cutoff d,derivative_bound hd hs hsd.le (numerator_moment hf.mass)
    (denominator_moment h.finite _ (by norm_num) (by norm_num) hf.mass)
    hu.numerator hu.denominator hf' hc ?_⟩
  filter_upwards [hg] with L hL
  exact ⟨hc,hL⟩

end C710.Deconvolution
