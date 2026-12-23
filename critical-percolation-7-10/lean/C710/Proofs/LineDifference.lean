module

public import C710.Proofs.Differences
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section


/-! Uniform second differences away from the singularity in §2.1. -/

noncomputable section
namespace C710.Tails

open Set Symbol

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {k : Frequency d} {C L h : ℝ}

/-- T03, lines 135–142. Translating a frequency by an integral coordinate
period leaves every lattice Fourier series unchanged. -/
theorem period (f : Site d → ℝ) (k : Frequency d) (i : Fin d) (n : ℤ) :
    fourier f (k + Pi.single i ((n : ℝ)*(2*Real.pi))) = fourier f k := by
  unfold fourier
  refine tsum_congr fun x => congrArg ((f x : ℂ) * ·) ?_
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨n*x i, ?_⟩
  have hp (a : ℝ) : phase (k+Pi.single i a) x = phase k x + a*x i := by
    simp [phase, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  change Complex.I * (phase _ x : ℂ) = Complex.I * (phase k x : ℂ) + _
  rw [hp]
  push_cast
  ring

/-- T03, line 142. Wrap at most one coordinate of a point displaced
by t. The distance to the origin falls by at most |t|, even at a seam. -/
theorem wrap (hk : k ∈ torusBox d) (i : Fin d) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ n : ℤ, let v := k + Pi.single i (t + n*(2*Real.pi)); v ∈ torusBox d ∧ ‖k‖ - |t| ≤ ‖v‖ := by
  have h₁ : -Real.pi ≤ k i := hk.1 _
  have h₂ : k i ≤ Real.pi := hk.2 _
  obtain ⟨n,hn,hm⟩ : ∃ n : ℤ, |k i + (t + n*(2*Real.pi))| ≤ Real.pi ∧
      |k i| ≤ |k i + (t + n*(2*Real.pi))| + |t| := by
    have hp := Real.pi_gt_three
    have ht' := abs_le.mp ht
    by_cases h : Real.pi < k i + t
    · refine ⟨-1, ?_, ?_⟩
      · norm_num; rw [abs_le]; constructor <;> linarith
      norm_num
      rw [abs_of_pos (show 0 < k i by linarith), abs_of_neg (show k i + (t + -(2*Real.pi)) < 0 by linarith)]
      linarith [le_abs_self t]
    by_cases g : k i + t < -Real.pi
    · refine ⟨1, ?_, ?_⟩
      · norm_num; rw [abs_le]; constructor <;> linarith
      norm_num
      rw [abs_of_neg (show k i < 0 by linarith), abs_of_pos (show 0 < k i + (t + 2*Real.pi) by linarith)]
      linarith [neg_le_abs t]
    refine ⟨0, ?_, ?_⟩
    · simpa using abs_le.mpr ⟨le_of_not_gt g,le_of_not_gt h⟩
    simpa using abs_sub (k i+t) t
  let v : Frequency d := k + Pi.single i (t + n*(2*Real.pi))
  have hv (j) : |v j| ≤ Real.pi := by
    by_cases hj : j = i
    · simpa [v,hj] using hn
    simpa [v,hj] using (abs_le.mpr ⟨hk.1 j,hk.2 j⟩ : |k j| ≤ Real.pi)
  refine ⟨n,⟨fun j => (abs_le.mp (hv j)).1,fun j => (abs_le.mp (hv j)).2⟩, ?_⟩
  apply sub_le_iff_le_add.mpr
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖v‖ + |t|)).mpr
  intro j
  have hh := norm_le_pi_norm v j
  by_cases hj : j = i
  · subst j
    rw [Real.norm_eq_abs]
    exact hm.trans (add_le_add (by simpa [v,Real.norm_eq_abs] using hh) le_rfl)
  exact le_trans (by simpa [v,hj] using hh) (le_add_of_nonneg_right (abs_nonneg t))

/-- T03, lines 135–142. Transfer differentiability at the origin of a
translated line back to the evaluation point, for both derivatives. -/
theorem derivatives_at {f g : ℝ → ℂ} {t : ℝ} (he : ∀ r, f (t+r) = g r)
    (hg : DifferentiableAt ℝ g 0) (hg' : DifferentiableAt ℝ (deriv g) 0) :
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      deriv (deriv f) t = deriv (deriv g) 0 := by
  have hh : f = fun r => g (-t+r) := by funext r; simp [← he]
  rw [hh]
  simp_rw [show (deriv (fun r => g (-t+r))) = fun r => deriv g (-t+r) from
    funext (deriv_comp_const_add g (-t)), deriv_comp_const_add, neg_add_cancel]
  exact ⟨(HasDerivAt.comp_const_add (-t) t
    (show HasDerivAt g (deriv g 0) (-t+t) by simpa using hg.hasDerivAt)).differentiableAt,
    (HasDerivAt.comp_const_add (-t) t
    (show HasDerivAt (deriv g) (deriv (deriv g) 0) (-t+t) by simpa using hg'.hasDerivAt)).differentiableAt,
    trivial⟩

/-- T03, lines 135–142. Shift the origin of the line by t, reducing
the base frequency by the selected period before differentiating. -/
theorem line_period (f : Site d → ℝ) (i : Fin d) (t : ℝ) (n : ℤ) (r : ℝ) :
    fourier f (k + Pi.single i (t+r)) =
      fourier f (k + Pi.single i (t + n*(2*Real.pi)) + Pi.single i r) := by
  have he : k + Pi.single i (t + n*(2*Real.pi)) + Pi.single i r =
      k + Pi.single i (t+r) + Pi.single i (n*(2*Real.pi)) := by
    rw [Pi.single_add, Pi.single_add]
    abel
  have hz := period f (k + Pi.single i (t+r)) i n
  rw [he, hz]

/-- T03, line 142. Extract the second derivative from the IF line at zero. -/
theorem line_derivative (hf : fourierBound S p C) (i : Fin d)
    (hk : k ∈ torusBox d) (hn : k ≠ 0) :
    let f := fun r => fourier (tau S p) (k+Pi.single i r)
    DifferentiableAt ℝ f 0 ∧ DifferentiableAt ℝ (deriv f) 0 ∧
      ‖deriv (deriv f) 0‖ ≤ C / frequencyNorm k ^ 4 := by
  obtain ⟨hg,hg',hb⟩ := hf k hk hn i
  have hh := hb 2 le_rfl
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero] at hh
  exact ⟨hg,hg',hh⟩

/-- T03, lines 135–142. IF bounds the second derivative on the whole
short interval, including shifts that leave the centered box. -/
theorem shifted_bound (hC : 0 < C) (hf : fourierBound S p C) (hk : k ∈ torusBox d)
    (i : Fin d) {t : ℝ} (ht : |t| ≤ 1) (hn : 0 < ‖k‖) (ht' : |t| ≤ ‖k‖/2) :
    let f := fun r => fourier (tau S p) (k+Pi.single i r)
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      ‖deriv (deriv f) t‖ ≤ C / (‖k‖/2)^4 := by
  obtain ⟨n,hv,hh⟩ := wrap hk i ht
  let v : Frequency d := k + Pi.single i (t + n*(2*Real.pi))
  have hv' : ‖k‖/2 ≤ ‖v‖ := (by linarith : ‖k‖/2 ≤ ‖k‖ - |t|).trans hh
  have hn' : v ≠ 0 := norm_pos_iff.mp ((half_pos hn).trans_le hv')
  obtain ⟨hg,hg',hb⟩ := line_derivative hf i hv hn'
  let f := fun r => fourier (tau S p) (k+Pi.single i r)
  let g := fun r => fourier (tau S p) (v+Pi.single i r)
  have hd := derivatives_at (f := f) (g := g) (t := t) (line_period _ _ _ _) hg hg'
  have hu : C / frequencyNorm v ^ 4 ≤ C / (‖k‖/2)^4 :=
    div_le_div_of_nonneg_left hC.le (pow_pos (half_pos hn) 4)
      (pow_le_pow_left₀ (half_pos hn).le (hv'.trans (Marked.norm_le v)) 4)
  exact ⟨hd.1,hd.2.1,(congrArg norm hd.2.2).le.trans (hb.trans hu)⟩

/-- T03, lines 135–142. Two applications of the mean value inequality
give the h² gain before squaring. -/
theorem second_difference {f : ℝ → ℂ} (hh : 0 ≤ h)
    (hf : ∀ t ∈ Icc (-h) h, DifferentiableAt ℝ f t ∧
      DifferentiableAt ℝ (deriv f) t ∧ ‖deriv (deriv f) t‖ ≤ C) :
    ‖f h - 2*f 0 + f (-h)‖ ≤ C*h*h := by
  let g := fun t => f t - f (t + -h)
  have hg (t) (ht : t ∈ Icc 0 h) :
      HasDerivAt g (deriv f t - deriv f (t + -h)) t := by
    obtain ⟨ha,hb⟩ := ht
    exact (hf t ⟨by linarith,hb⟩).1.hasDerivAt.sub
      (HasDerivAt.comp_add_const t (-h) (hf _ ⟨by linarith,by linarith⟩).1.hasDerivAt)
  have hb (t) (ht : t ∈ Icc 0 h) : ‖deriv f t - deriv f (t + -h)‖ ≤ C*h := by
    obtain ⟨ha,hb⟩ := ht
    have he := (convex_Icc (-h) h).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hf t ht).2.1) (fun t ht => (hf t ht).2.2)
      (show t + -h ∈ Icc (-h) h from ⟨by linarith,by linarith⟩) ⟨by linarith,hb⟩
    simpa [Real.norm_eq_abs,abs_of_nonneg hh] using he
  have he := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hg t ht).hasDerivWithinAt) hb (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh)
  simp only [g, add_neg_cancel, zero_add, sub_zero, Real.norm_eq_abs, abs_of_nonneg hh] at he
  rwa [show f h - 2*f 0 + f (-h) = f h - f 0 - (f 0 - f (-h)) by ring]

end C710.Tails
