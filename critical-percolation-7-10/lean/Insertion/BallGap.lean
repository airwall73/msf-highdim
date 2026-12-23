module

public import C710.Proofs.BallCount
public import C710.Proofs.Isotropy
public import C710.Proofs.Torus

@[expose] public section


/-! Appendix A.1, lines 866 and 877–878. The quadratic lower bound
retains the coordinate variance and the full cutoff-dependent constant. -/
noncomputable section
namespace C710.BallCount

open Symbol Criterion Geometry Finset

variable {d R : ℕ} {a : ℝ}

theorem cutoff_cos (ha : 0 < a) (hu : a < Real.pi) (x : ℝ) (hx : |x| ≤ a) :
    (1-Real.cos a)/a^2 * x^2 ≤ 1-Real.cos x := by
  have ht : |x|/a ≤ 1 := (div_le_one ha).mpr hx
  have hs : |x|/a * Real.sin (a/2) ≤ Real.sin (|x|/2) := by
    have hh := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show a/2 ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith⟩)
      (sub_nonneg.mpr ht) (show 0 ≤ |x|/a by positivity) (by ring)
    simpa only [smul_eq_mul, mul_zero, Real.sin_zero, zero_add,
      show |x|/a * (a/2) = |x|/2 by field_simp] using hh
  have hn : 0 ≤ Real.sin (a/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have h := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow, div_pow, sq_abs, Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.cos_abs] at h
  convert mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2 by norm_num) using 1 <;> ring

theorem phase_cutoff (hr : 0 < R) (ha : 0 < a)
    {k : Frequency d} (hk : ‖k‖ ≤ a/R) {x : Site d} (hx : x ∈ ballSteps d R) :
    |phase k x| ≤ a := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast hr
  calc
    _ ≤ ∑ i, |k i * (x i : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, a/R * ((x i).natAbs : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      have habs : ((x i).natAbs : ℝ) = |(x i : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [abs_mul,habs]
      exact mul_le_mul_of_nonneg_right
        ((show |k i| ≤ ‖k‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm k i).trans hk)
        (abs_nonneg _)
    _ = a/R * (l1 x : ℝ) := by rw [← mul_sum,l1,Nat.cast_sum]
    _ ≤ a/R * (R:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hx.2) (by positivity)
    _ = a := div_mul_cancel₀ _ hp.ne'

/-- A04, lines 866 and 877–878, with the variance computed in A01. -/
theorem inner_gap (hr : 0 < R) (ha : 0 < a) (hu : a < Real.pi)
    {k : Frequency (d+1)} (hk : ‖k‖ ≤ a/R) :
    variance d R 0 * (1-Real.cos a)/a^2 * frequencyNorm k^2 ≤
      1-stepSymbol (ballSteps (d+1) R) k := by
  let S := ballSteps (d+1) R
  have h := ball_admissible (d+1) R hr
  have hne : S.Nonempty := ⟨Pi.single 0 1, by
    simpa [S, ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs] using (show 1 ≤ R from hr)⟩
  have hoff (x) (hx : x ∉ h.finite.toFinset) : stepKernel S x = 0 := by
    have hn : x ∉ S := mt h.finite.mem_toFinset.mpr hx
    simp [stepKernel, hn]
  have hm : Lace.Moment (stepKernel S) (9/4) 1 :=
    Lace.moment_one.mpr (summable_of_ne_finset_zero (s := h.finite.toFinset)
      fun x hx => by simp only [hoff x hx,abs_zero,mul_zero])
  have hi : Isotropic (stepKernel S) := by
    intro σ ε x
    simp only [stepKernel,Set.indicator,S,ballSteps,Set.mem_ofPred_eq,l1_invariant]
  have ht := phase_moment hm hi k
  rw [← diagonal_trace hm hi 0] at ht
  have he : entry (stepKernel S) 0 0 = variance d R 0 := by
    simp only [entry,variance,sq,S]
  rw [he] at ht
  rw [show variance d R 0 * (1-Real.cos a)/a^2 * frequencyNorm k^2 =
    (1-Real.cos a)/a^2 * (variance d R 0 * frequencyNorm k^2) by ring,
    ← (ht.mul_left ((1-Real.cos a)/a^2)).tsum_eq, ← cosine_loss h.finite hne]
  refine Summable.tsum_le_tsum (fun x => ?_) (ht.mul_left _).summable
    (summable_of_ne_finset_zero (s := h.finite.toFinset) fun x hx => by
      rw [hoff x hx,zero_mul])
  by_cases hx : x ∈ S
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left (cutoff_cos ha hu _ (phase_cutoff hr ha hk hx))
    rw [stepKernel,Set.indicator_of_mem hx]
    positivity
  · have hn : x ∉ ballSteps (d+1) R := hx
    simp [stepKernel, hx, hn]

end C710.BallCount
