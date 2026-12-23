module

public import C710.Proofs.FourierCharge
public import C710.Proofs.PartsMode

@[expose] public section


/-! Coordinate derivative chains for smooth periodic symbols. -/
noncomputable section
namespace C710.Deconvolution.Jet

open Real
open scoped ContDiff

variable {d : ℕ} {f : Frequency d → ℂ}

def directional (i : Fin d) (f : Frequency d → ℂ) : ℕ → Frequency d → ℂ
  | 0 => f
  | j+1 => fun k => fderiv ℝ (directional i f j) k (Pi.single i 1)

theorem axis (i : Fin d) (t : ℝ) : (Pi.single i t : Frequency d) = t • Pi.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [h]

theorem path_smooth (i : Fin d) (k : Frequency d) :
    ContDiff ℝ ∞ (fun t : ℝ => k + Pi.single i t) := by
  have he : (fun t : ℝ => k + Pi.single i t) = fun t : ℝ => k + t • Pi.single i 1 :=
    funext fun t => congrArg (k + ·) (axis i t)
  rw [he]
  fun_prop

theorem line_smooth (hf : ContDiff ℝ ∞ f) (i : Fin d) (k : Frequency d) :
    ContDiff ℝ ∞ (line i k f) :=
  hf.comp (path_smooth i k)

theorem directional_smooth (hf : ContDiff ℝ ∞ f) (i : Fin d) (j : ℕ) :
    ContDiff ℝ ∞ (directional i f j) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem directional_step (hf : ContDiff ℝ ∞ f) (i : Fin d) (j : ℕ)
    (k : Frequency d) (t : ℝ) :
    HasDerivAt (line i k (directional i f j))
      (directional i f (j+1) (k + Pi.single i t)) t := by
  have hh : HasDerivAt (fun u : ℝ => k + Pi.single i u) (Pi.single i 1) t := by
    have he : (fun u : ℝ => k + Pi.single i u) = fun u : ℝ => k + u • Pi.single i 1 :=
      funext fun u => congrArg (k + ·) (axis i u)
    rw [he]
    simpa using ((hasDerivAt_id' t).smul_const (Pi.single i 1 : Frequency d)).const_add k
  exact (((directional_smooth hf i j).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hh

theorem along_line (hf : ContDiff ℝ ∞ f) (i : Fin d) (j : ℕ) (k : Frequency d) :
    iteratedDeriv j (line i k f) = line i k (directional i f j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun t => (directional_step hf i j k t).deriv

theorem at_zero (hf : ContDiff ℝ ∞ f) (i : Fin d) (j : ℕ) (k : Frequency d) :
    iteratedDeriv j (line i k f) 0 = directional i f j k := by
  rw [along_line hf]
  simp [line]

/-- D06 and D10, lines 357–364 and 379–381. Every directional derivative
inherits the face identity from the original periodic multiplier. -/
theorem periodic_chain (hf : ContDiff ℝ ∞ f) (i : Fin d)
    (hp : ∀ k : Frequency d, f (k + Pi.single i π) = f (k + Pi.single i (-π))) (j : ℕ) :
    PeriodicStep i (directional i f j) (directional i f (j+1)) := by
  refine ⟨(directional_smooth hf i j).continuous,(directional_smooth hf i _).continuous,
    ?_,directional_step hf i j⟩
  intro k
  have he : line i (k + Pi.single i π) f = line i (k + Pi.single i (-π)) f := by
    funext t
    unfold line
    rw [add_right_comm,add_right_comm k (Pi.single i (-π)),hp]
  rw [← at_zero hf,← at_zero hf,he]

end C710.Deconvolution.Jet
