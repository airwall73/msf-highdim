module

public import C710.Proofs.PeriodicMask

@[expose] public section


/-! The higher cutoff derivatives on the annulus. -/
noncomputable section
namespace C710.Deconvolution.Wrap

open Real Jet Filter Topology
open scoped ContDiff

variable {d j : ℕ} {k : Frequency d} {L : ℝ}

def profile (k : Frequency d) := ((smooth d).χ 1 k : ℂ)

theorem profile_smooth : ContDiff ℝ ∞ (profile (d := d)) :=
  Complex.ofRealCLM.contDiff.comp (model_smooth 1)

theorem rescale (L : ℝ) (k : Frequency d) :
    profile (L • k) = ((smooth d).χ L k : ℂ) := by
  have he : param 1 (L • k) = param L k := by
    unfold param frequencyNorm
    rw [one_mul,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.mul_sum]
    simp [mul_pow]
  simp [profile,smooth,he]

/-- D08, lines 383–385. Pure derivatives of the cutoff are the
corresponding fixed profile derivatives times L^j on the entire box. -/
theorem rescale_deriv (hL : 1 ≤ L) (hk : k ∈ torusBox d) (i : Fin d) (j : ℕ) :
    iteratedDeriv j (Jet.line i k (mask L)) 0 =
      L ^ j • directional i profile j (L • k) := by
  have h₀ : Tendsto (fun t : ℝ => k + Pi.single i t) (𝓝 0) (𝓝 k) := by
    simpa only [Pi.single_zero,add_zero] using (path_smooth i k).continuous.tendsto 0
  have he : Jet.line i k (mask L) =ᶠ[𝓝 0] fun t =>
      Jet.line i (L • k) profile (L*t) := by
    filter_upwards [(on_box hL hk).comp_tendsto h₀] with t ht
    have h : (Pi.single i (L*t) : Frequency d) = L • (Pi.single i t) := by
      ext l
      by_cases hh : l = i <;> simp [hh]
    unfold Jet.line
    simp only [Function.comp_apply] at ht
    rw [h,← smul_add,rescale,mask_eq hL,ht]
  rw [he.iteratedDeriv_eq,iteratedDeriv_comp_const_smul
    ((line_smooth profile_smooth i (L • k)).of_le (by simp))]
  simp only [mul_zero,at_zero profile_smooth]

theorem outside (hL : 1 ≤ L) (hk : k ∈ torusBox d) (hr : 2 < L * frequencyNorm k) :
    mask L =ᶠ[𝓝 k] (fun _ : Frequency d => (1:ℂ)) := by
  have hc : Continuous fun u : Frequency d => L * frequencyNorm u := by
    unfold frequencyNorm; fun_prop
  filter_upwards [on_box hL hk,hc.continuousAt.eventually (lt_mem_nhds hr)] with u hu ht
  have h : (smooth d).χ L u = 1 := by
    apply smoothTransition.one_of_one_le
    unfold param
    nlinarith
  rw [mask_eq hL,hu,h,Complex.ofReal_one]

/-- D08, lines 383–385. The scale-independent bound on r^j |∂^jχ|. -/
theorem mask_bound (d n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ L ≥ 1, ∀ (i : Fin d) (k : Frequency d), k ∈ torusBox d →
      ∀ j ≤ n, ‖scaled (frequencyNorm k) 1 (Jet.line i k (mask L)) j‖ ≤ A := by
  have hc (i : Fin d) (j : ℕ) := (isCompact_closedBall (0 : Frequency d) 2).exists_bound_of_continuousOn
    (directional_smooth profile_smooth i j).continuous.continuousOn
  choose C hC using hc
  let T (i : Fin d) := ∑ j ∈ Finset.range (n+1), 2^j * |C i j|
  have ht (i) : 0 ≤ T i := Finset.sum_nonneg fun _ _ => by positivity
  let A := max 1 (∑ i, T i)
  have hA : 1 ≤ A := le_max_left ..
  refine ⟨A,hA,?_⟩
  intro L hL i k hk j hj
  have hr : 0 ≤ frequencyNorm k := Real.sqrt_nonneg _
  rw [scaled_norm hr zero_le_one,one_mul]
  rcases le_or_gt (L * frequencyNorm k) 2 with hl|hl
  · have hball : L • k ∈ Metric.closedBall (0 : Frequency d) 2 := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans hL)]
      exact (mul_le_mul_of_nonneg_left (Marked.norm_le k) (by positivity)).trans hl
    rw [rescale_deriv hL hk,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      ← mul_assoc,← mul_pow,mul_comm (frequencyNorm k)]
    have hu : 2^j * |C i j| ≤ T i := Finset.single_le_sum
      (f := fun l => 2^l * |C i l|) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (by omega : j < n+1))
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hl _)
      ((hC i j _ hball).trans (le_abs_self _)) (norm_nonneg _) (by positivity)).trans
      (hu.trans ((Finset.single_le_sum (f := T) (fun i _ => ht i) (Finset.mem_univ i)).trans
        (le_max_right ..)))
  · have he : Jet.line i k (mask L) =ᶠ[𝓝 0] (fun _ => (1:ℂ)) :=
      (outside hL hk hl).comp_tendsto (by
        simpa only [Pi.single_zero,add_zero] using (path_smooth i k).continuous.tendsto 0)
    rw [he.iteratedDeriv_eq]
    cases j with
    | zero => simpa using hA
    | succ j => simp [iteratedDeriv_const,zero_le_one.trans hA]

end C710.Deconvolution.Wrap
