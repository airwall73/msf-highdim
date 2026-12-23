module

public import C710.Proofs.Gap
public import C710.Proofs.Green

@[expose] public section


/-! The quotient representation and the constant in equations (9) and (10). -/

noncomputable section
namespace C710.Criterion

open Lace MeasureTheory Filter Topology Asymptotics

variable {d : ℕ} {S : Set (Site d)} {u : ℕ → Site d → ℝ}
  {f : Site d → ℝ} {p : ℕ → unitInterval} {U : Frequency d → ℂ}

/-- IT2, lines 416–419. Quadratic coefficient in terms of the second moment of D*N. -/
def curvature (S : Set (Site d)) (f : Site d → ℝ) : ℝ :=
  zc S / (2 * (d : ℝ)) * ∑' x, euclidean x ^ 2 * average S (numerator f) x

/-- K08, lines 312–316 and 418. The outstanding isotropic second-order
expansion. The sign of the leading coefficient will follow from the gap. -/
def Taylor (S : Set (Site d)) (f : Site d → ℝ) : Prop :=
  IsLittleO (𝓝 0)
    (fun k => fourier (denominator S (zc S) f) k -
      ((curvature S f * frequencyNorm k ^ 2 : ℝ) : ℂ))
    (fun k : Frequency d => frequencyNorm k ^ 2)

/-- K08 and IT2, lines 312–316 and 418. The gap and the quadratic expansion
force a strictly positive second-moment coefficient. -/
theorem curvature_pos (hd : 7 ≤ d) (ht : Taylor S f) {c : ℝ} (hc : 0 < c)
    (hg : ∀ k ∈ torusBox d,
      c * frequencyNorm k ^ 2 ≤ (fourier (denominator S (zc S) f) k).re) :
    0 < curvature S f := by
  let i : Fin d := ⟨0, by omega⟩
  have he : Tendsto (fun t : ℝ => Pi.single i t : ℝ → Frequency d) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun t : ℝ => (Pi.single i t : Frequency d)) := by
      apply continuous_pi
      intro j
      by_cases h : j = i
      · subst j; simp only [Pi.single_eq_same]; exact continuous_id
      simpa [h] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    simpa using (hh.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < Real.pi ∧
      ‖fourier (denominator S (zc S) f) (Pi.single i t) -
        ((curvature S f * frequencyNorm (Pi.single i t) ^ 2 : ℝ) : ℂ)‖ ≤
          c/2 * ‖frequencyNorm (Pi.single i t) ^ 2‖ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds,
      he.eventually (ht.def (half_pos hc))] with t h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨t, ht0, hπ, hb⟩ := hev.exists
  let k : Frequency d := Pi.single i t
  have hk : k ∈ torusBox d := by
    have ha (j) : |k j| ≤ Real.pi := by
      by_cases hj : j = i
      · simpa [k, hj, abs_of_pos ht0] using hπ.le
      simp [k, hj, Real.pi_pos.le]
    exact ⟨fun j => (abs_le.mp (ha j)).1, fun j => (abs_le.mp (ha j)).2⟩
  have hk0 : k ≠ 0 := by intro h; exact ht0.ne' (by simpa [k] using congrFun h i)
  have hl := le_trans (Complex.re_le_norm _) hb
  rw [Complex.sub_re, Complex.ofReal_re, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hl
  have hpos : 0 < frequencyNorm k ^ 2 := pow_pos (frequency_pos hk0) 2
  apply pos_of_mul_pos_left _ hpos.le
  change 0 < curvature S f * frequencyNorm k ^ 2
  unfold k at *
  linarith [hg _ hk, mul_pos hc hpos]

/-- IR, lines 309–316. Divide outside the null origin and retain the
integrability and the inverse coefficient identity of K04. -/
theorem quotient (hd : 7 ≤ d) (hw : WeakLimit S p U) (ht : Taylor S f)
    (he : (fun k => fourier (denominator S (zc S) f) k * U k) =ᵐ[torusMeasure d]
      fourier (numerator f))
    (hg : ∃ c : ℝ, 0 < c ∧ ∀ k ∈ torusBox d,
      (fourier (denominator S (zc S) f) k).im = 0 ∧
        c * frequencyNorm k ^ 2 ≤ (fourier (denominator S (zc S) f) k).re) :
    infrared (tau S (pc S)) (numerator f) (denominator S (zc S) f) (curvature S f) := by
  obtain ⟨c,hc,hg⟩ := hg
  have hq : U =ᵐ[torusMeasure d] fun k =>
      fourier (numerator f) k / fourier (denominator S (zc S) f) k := by
    filter_upwards [Torus.almost_everywhere_box d (by omega), he] with k hk heq
    have hn : fourier (denominator S (zc S) f) k ≠ 0 := by
      have hp := (mul_pos hc (pow_pos (frequency_pos hk.2) 2)).trans_le (hg k hk.1).2
      intro hz
      rw [hz, Complex.zero_re] at hp
      exact lt_irrefl _ hp
    exact (eq_div_iff hn).mpr ((mul_comm _ _).trans heq)
  refine ⟨curvature_pos hd ht hc (fun k hk => (hg k hk).2), ⟨c,hc,hg⟩, ht,
    hw.integrable.congr hq, fun x => ?_⟩
  rw [← hw.inverse x]
  apply integral_congr_ae
  filter_upwards [hq] with k hk
  exact congrArg (fun a => a * character (-k) x) hk.symm

/-- IR, lines 309–316. Assemble the quotient from the actual critical
equation, the weak-limit data, the spectral bound and the K08 Taylor term. -/
theorem infrared_limit (hd : 7 ≤ d) (hs : Admissible S) (hne : S.Nonempty)
    (ha : Approach S p) (hc : Converges u f) (he : Equation S p u)
    (ht : Marked.SubcriticalSum S) (hw : WeakLimit S p U) (hb : SpectralBound U)
    (htay : Taylor S f) :
    infrared (tau S (pc S)) (numerator f) (denominator S (zc S) f) (curvature S f) := by
  have heq := critical_equation hs hne ha hc he ht hw
  exact quotient hd hw htay heq (global_gap hs hne ha.positive hc.target hb heq)

end C710.Criterion
