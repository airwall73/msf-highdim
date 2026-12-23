module

public import C710.Proofs.WeakLimit
public import Mathlib.Analysis.Convex.Topology

@[expose] public section


/-! The zero set and sign of the critical denominator in §2.3. -/

noncomputable section
namespace C710.Lace

open Filter Topology MeasureTheory
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {f : Site d → ℝ} {U : Frequency d → ℂ}

/-- K04, line 310. Positivity and the weighted bound for the limiting transform. -/
def SpectralBound (U : Frequency d → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᵐ k ∂torusMeasure d, ((U k).re : ℂ) = U k ∧
    0 ≤ (U k).re ∧ frequencyNorm k ^ 2 * (U k).re ≤ C

/-- K07, line 312. The closed torus box is the closure of its interior. -/
theorem box_interior (d : ℕ) : torusBox d ⊆ closure (interior (torusBox d)) := by
  have hc : Convex ℝ (torusBox d) := convex_Icc _ _
  have hi : (0 : Frequency d) ∈ interior (torusBox d) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Metric.ball_mem_nhds _ Real.pi_pos)
    intro k hk
    rw [Metric.mem_ball, dist_zero_right] at hk
    have hb (i) := (norm_le_pi_norm k i).trans hk.le
    exact ⟨fun i => (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (hb i))).1,
      fun i => (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (hb i))).2⟩
  rw [hc.closure_interior_eq_closure_of_nonempty_interior ⟨_, hi⟩]
  exact subset_closure

/-- K07, line 312. Extend a continuous inequality from almost everywhere
to every point of the box, including the faces. -/
theorem extend_le {g h : Frequency d → ℝ} (hg : Continuous g) (hh : Continuous h)
    (he : ∀ᵐ k ∂torusMeasure d, g k ≤ h k) : ∀ k ∈ torusBox d, g k ≤ h k := by
  have ha : (fun k => min (g k) (h k)) =ᵐ[volume.restrict (torusBox d)] g := by
    have hx : ∀ᵐ k ∂volume.restrict (torusBox d), g k ≤ h k := by
      rw [ae_iff, torusMeasure, Measure.smul_apply, smul_eq_mul] at he
      rw [ae_iff]
      exact (mul_eq_zero.mp he).resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    exact hx.mono fun k hk => min_eq_left hk
  have heq := Measure.eqOn_of_ae_eq ha (hg.min hh).continuousOn hg.continuousOn (box_interior d)
  exact fun _ hk => min_eq_left_iff.mp (heq hk)

/-- K07, line 312. A nonzero frequency has positive Euclidean length. -/
theorem frequency_pos {k : Frequency d} (hk : k ≠ 0) : 0 < frequencyNorm k :=
  (norm_pos_iff.mpr hk).trans_le (Marked.norm_le k)

/-- K07, line 312. At a regular point the identity u(1+zjT̂) = 1
forces a quantitative absolute gap and gives the sign where j is positive. -/
theorem point_gap {z j t q C B : ℝ} {v : ℂ} (hz : 0 < z) (hj : |j| ≤ 1)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hb : q ≤ B) (hc : q*t ≤ C)
    (he : v * ((1 + z*j*t : ℝ) : ℂ) = 1) :
    |v.im| ≤ 0 ∧ q ≤ (B + z*C) * |v.re| ∧ min j (-v.re) ≤ 0 := by
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.one_re, Complex.one_im, mul_zero, sub_zero, zero_add] at hr hi
  have hn : 1 + z*j*t ≠ 0 := by intro h; rw [h, mul_zero] at hr; exact zero_ne_one hr
  refine ⟨by rw [(mul_eq_zero.mp hi).resolve_right hn, abs_zero], ?_, ?_⟩
  · have hu : |1 + z*j*t| ≤ 1 + z*t := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_mul, abs_of_pos hz, abs_of_nonneg ht]
      gcongr
      exact mul_le_of_le_one_right hz.le hj
    calc
      q = q * |1 + z*j*t| * |v.re| := by
        rw [mul_assoc, ← abs_mul, mul_comm _ v.re, hr, abs_one, mul_one]
      _ ≤ (B + z*C) * |v.re| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact (mul_le_mul_of_nonneg_left hu hq).trans (by nlinarith [mul_le_mul_of_nonneg_left hc hz.le])
  rcases le_or_gt j 0 with hj' | hj'
  · exact (min_le_left _ _).trans hj'
  have hv : 0 < v.re := pos_of_mul_pos_left (hr.symm ▸ zero_lt_one : 0 < v.re * (1 + z*j*t))
    (by positivity)
  exact (min_le_right _ _).trans (neg_nonpos.mpr hv.le)

/-- K07 and K08, line 312. Propagate the sign along each radial segment.
A zero between a positive value and a negative value violates the gap. -/
theorem radial_sign {j v : Frequency d → ℝ} (hj : Continuous j) (hv : Continuous v)
    (h0 : 0 < j 0) (hs : ∀ k ∈ torusBox d, min (j k) (-v k) ≤ 0)
    (hn : ∀ k ∈ torusBox d, k ≠ 0 → v k ≠ 0) :
    ∀ k ∈ torusBox d, 0 ≤ v k := by
  have hi (k) (hk : k ∈ torusBox d) (hp : 0 < j k) : 0 ≤ v k :=
    neg_nonpos.mp ((min_le_iff.mp (hs k hk)).resolve_left hp.not_ge)
  intro k hk
  by_cases h : k = 0
  · exact hi k hk (h.symm ▸ h0)
  have ht : Tendsto (fun t : ℝ => j (t • k)) (𝓝[>] 0) (𝓝 (j 0)) := by
    have hct : Continuous fun t : ℝ => j (t • k) := by fun_prop
    simpa using hct.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 ∧ 0 < j (r • k) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
      ht.eventually (lt_mem_nhds h0)] with r h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r, hr, hr', hjr⟩ := hev.exists
  have hb : (0 : Frequency d) ∈ torusBox d :=
    ⟨fun _ => neg_nonpos.mpr Real.pi_pos.le, fun _ => Real.pi_pos.le⟩
  have hs' (t : ℝ) (htr : r ≤ t) (ht1 : t ≤ 1) : t • k ∈ torusBox d :=
    (show Convex ℝ (torusBox d) from convex_Icc _ _).smul_mem_of_zero_mem hb hk
      ⟨hr.le.trans htr, ht1⟩
  by_contra! hneg
  have hc : Continuous fun t : ℝ => v (t • k) := by fun_prop
  obtain ⟨t, ht', he⟩ := intermediate_value_Icc' hr'.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (v ((1 : ℝ) • k)) (v (r • k)) from
      ⟨by simpa using hneg.le, hi _ (hs' _ le_rfl hr'.le) hjr⟩)
  exact hn _ (hs' t ht'.1 ht'.2) (smul_ne_zero (hr.trans_le ht'.1).ne' h) he

/-- K07–K08, line 312. Uniform positive quadratic gap from the critical
equation, the K04 spectral bound and the finite-range multiplier identity. -/
theorem global_gap (hs : Admissible S) (hne : S.Nonempty) (hz : 0 < zc S)
    (hf : Summable f) (hu : SpectralBound U)
    (he : (fun k => fourier (denominator S (zc S) f) k * U k) =ᵐ[torusMeasure d]
      fourier (numerator f)) :
    ∃ c : ℝ, 0 < c ∧ ∀ k ∈ torusBox d, (fourier (denominator S (zc S) f) k).im = 0 ∧
      c * frequencyNorm k ^ 2 ≤ (fourier (denominator S (zc S) f) k).re := by
  let v := fourier (denominator S (zc S) f)
  let j := stepSymbol S
  obtain ⟨C, hC, ht⟩ := hu
  have hj : Continuous j := Torus.step_continuous hs.finite
  have h0 : 0 < j 0 := by simp [j, stepSymbol, step_zero hs.finite hz]
  have hv : Continuous v := by
    have hn := Inversion.continuous_fourier (numerator_sum hf)
    change Continuous (fun k => fourier (denominator S (zc S) f) k)
    simp_rw [denominator_eq hs.finite hf, ← Walk.real_step hs]
    have := Torus.step_continuous hs.finite
    fun_prop
  have hq : Continuous fun k : Frequency d => frequencyNorm k ^ 2 := by
    unfold frequencyNorm; fun_prop
  obtain ⟨B, hB⟩ := (show IsCompact (torusBox d) from isCompact_Icc).exists_bound_of_continuousOn
    hq.continuousOn
  let R := |B| + zc S * C
  have hR : 0 < R := by unfold R; positivity
  have ha : ∀ᵐ k ∂torusMeasure d, |(v k).im| ≤ 0 ∧
      frequencyNorm k ^ 2 ≤ R * |(v k).re| ∧ min (j k) (-(v k).re) ≤ 0 := by
    filter_upwards [ht, he, Torus.almost_everywhere_box d (by
      by_contra! hz'
      obtain ⟨x, hx⟩ := hne
      exact hs.nonzero ((show x = 0 by ext i; exact (by have := i.isLt; omega)) ▸ hx))]
      with k htk hek hk
    have hbk : frequencyNorm k ^ 2 ≤ |B| :=
      (le_abs_self _).trans ((show |frequencyNorm k ^ 2| ≤ B from hB k hk.1).trans (le_abs_self _))
    refine point_gap hz (Symbol.step_abs_le hs.finite hne k) htk.2.1 (sq_nonneg _)
      hbk htk.2.2 ?_
    have hvk : v k = 1 - (zc S : ℂ) * ((stepSymbol S k : ℂ) * (v k * U k)) := by
      change v k * U k = fourier (numerator f) k at hek
      rw [hek, Walk.real_step hs]
      exact denominator_eq hs.finite hf _ _
    unfold j
    push_cast
    rw [htk.1]
    linear_combination hvk
  have hr : Continuous fun k => (v k).re := Complex.continuous_re.comp hv
  have hi : Continuous fun k => (v k).im := Complex.continuous_im.comp hv
  have hre := extend_le hq (hr.abs.const_mul R) (ha.mono fun _ h => h.2.1)
  have him := extend_le hi.abs continuous_const (ha.mono fun _ h => h.1)
  have hsg := extend_le (hj.min hr.neg) continuous_const (ha.mono fun _ h => h.2.2)
  have hn (k) (hk : k ∈ torusBox d) (h : k ≠ 0) : (v k).re ≠ 0 := by
    intro hev
    have hb := hre k hk
    simp only [hev, abs_zero, mul_zero] at hb
    exact (pow_pos (frequency_pos h) 2).not_ge hb
  have hpos := radial_sign hj hr h0 hsg hn
  refine ⟨R⁻¹, inv_pos.mpr hR, fun k hk => ⟨abs_nonpos_iff.mp (him k hk), ?_⟩⟩
  apply (inv_mul_le_iff₀ hR).mpr
  simpa only [abs_of_nonneg (hpos k hk)] using hre k hk

end C710.Lace
