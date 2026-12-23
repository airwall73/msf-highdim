module

public import C710.Proofs.TorusParts

@[expose] public section


/-! The periodic integration by parts identity on individual Fourier modes. -/

noncomputable section
namespace C710.Deconvolution

open MeasureTheory Real Finset

variable {d : ℕ} {i : Fin d} {F G : Frequency d → ℂ}

def mode (x : Site d) (k : Frequency d) := character (-k) x

/-- D10, lines 379–381. Reflecting the frequency is equivalent to
negating the lattice coordinate. -/
theorem mode_eq (x : Site d) (k : Frequency d) : mode x k = character k (-x) := by
  simp [mode,character]

theorem mode_norm (x : Site d) (k : Frequency d) : ‖mode x k‖ = 1 := by
  simp [mode,character,Complex.norm_exp]

theorem mode_continuous (x : Site d) : Continuous (mode x) := by
  unfold mode character
  fun_prop

/-- D10, lines 379–381. A character has matching opposite faces
because the lattice coordinate is integral. -/
theorem mode_faces (i : Fin d) (x : Site d) (k : Frequency d) :
    mode x (k + Pi.single i π) = mode x (k + Pi.single i (-π)) := by
  rw [mode_eq,mode_eq,character,character,Complex.exp_eq_exp_iff_exists_int]
  refine ⟨(-x) i,?_⟩
  simp [add_mul,sum_add_distrib,Pi.single_apply]
  ring

/-- D10, lines 379–381. Apply the product rule to a multiplier times
the inverse character. -/
theorem PeriodicStep.test (h : PeriodicStep i F G) (x : Site d) :
    PeriodicStep i (fun k => F k * mode x k)
      (fun k => G k * mode x k - F k * mode x k * (Complex.I * (x i : ℂ))) := by
  refine ⟨h.continuous.mul (mode_continuous x),?_,?_,?_⟩
  · exact (h.next.mul (mode_continuous x)).sub
      ((h.continuous.mul (mode_continuous x)).mul continuous_const)
  · intro k
    rw [h.faces k,mode_faces]
  intro k t
  simp_rw [mode_eq]
  convert (h.deriv k t).mul (character_derivative i k (-x) t) using 1
  simp only [Pi.neg_apply,Int.cast_neg]
  ring

/-- D10, lines 379–381. A single integration by parts on the normalized
torus introduces the factor i xᵢ with no boundary term. -/
theorem PeriodicStep.coeff (h : PeriodicStep i F G) (x : Site d) :
    inverseCoeff G x = (Complex.I * (x i : ℂ)) * inverseCoeff F x := by
  have ht := (h.test x).mean
  rw [integral_sub (f := fun k => G k * mode x k)
      (g := fun k => F k * mode x k * (Complex.I * (x i : ℂ)))
      (Torus.integrable_continuous (h.next.mul (mode_continuous x)))
      (Torus.integrable_continuous
        ((h.continuous.mul (mode_continuous x)).mul continuous_const)),
    integral_mul_const,sub_eq_zero,mul_comm _ (Complex.I * (x i : ℂ))] at ht
  exact ht

/-- D10, lines 379–381. Iteration along a coordinate, including zero frequency. -/
theorem iterate_parts (U : ℕ → Frequency d → ℂ) {m : ℕ}
    (h : ∀ j < m, PeriodicStep i (U j) (U (j+1))) (x : Site d) :
    inverseCoeff (U m) x = (Complex.I * (x i : ℂ))^m * inverseCoeff (U 0) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [(h m (by omega)).coeff,ih (fun j hj => h j (by omega)),pow_succ']
    exact (mul_assoc _ _ _).symm

end C710.Deconvolution
