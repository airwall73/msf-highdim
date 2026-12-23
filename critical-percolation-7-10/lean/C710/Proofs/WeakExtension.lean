module

public import C710.Proofs.ShellLimit

@[expose] public section


/-! Extension of weak coordinate identities across the origin. -/

noncomputable section
namespace C710.Deconvolution

open MeasureTheory Filter Real
open scoped Topology

variable {d : ℕ} {F G : Frequency d → ℂ} {m : ℕ} {i : Fin d}

/-- D12, lines 399–401. Outstanding punctured weak quotient rule,
tested only against a real cutoff times the inverse character. The cutoff
must vanish near zero. No identity for an uncut mode is assumed. -/
def Punctured (i : Fin d) (F G : Frequency d → ℂ) : Prop :=
  ∀ φ ψ : Frequency d → ℝ, Continuous φ → Continuous ψ →
    (∀ k : Frequency d, k i = 0 → φ (k + Pi.single i π) = φ (k + Pi.single i (-π))) →
    (∀ k, HasDerivAt (fun t : ℝ => φ (k + Pi.single i t)) (ψ k) 0) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ torusBox d, frequencyNorm k ≤ ε → φ k = 0) →
    ∀ x : Site d, inverseCoeff (weight φ G) x =
      (Complex.I * (x i : ℂ)) * inverseCoeff (weight φ F) x - inverseCoeff (weight ψ F) x

/-- WEAK, lines 401–405. The squared radius gives the same cutoff on
opposite faces of the frequency box. -/
theorem smooth_faces (i : Fin d) (L : ℝ) (k : Frequency d) (hk : k i = 0) :
    (smooth d).χ L (k + Pi.single i π) = (smooth d).χ L (k + Pi.single i (-π)) := by
  have he : frequencyNorm (k + Pi.single i π) = frequencyNorm (k + Pi.single i (-π)) := by
    unfold frequencyNorm
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i <;> simp [h,hk]
  simp only [smooth,param,he]

/-- WEAK, lines 401–405. Test away from zero and pass to the limit in
both integrals. The third term disappears by the annulus estimate. -/
theorem extend_mode (hd : 7 ≤ d) (hF : Integrable F (torusMeasure d))
    (hG : Integrable G (torusMeasure d)) (hp : Punctured i F G)
    (hm : 1 ≤ m) (ha : Annular F m) (x : Site d) :
    inverseCoeff G x = (Complex.I * (x i : ℂ)) * inverseCoeff F x := by
  have h₁ := remove_cutoff hd (smooth d) hG x
  have h₂ := ((remove_cutoff hd (smooth d) hF x).const_mul (Complex.I * (x i : ℂ))).sub
    (error_limit hF hm ha i x)
  rw [sub_zero] at h₂
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  exact (hp _ _ ((smooth d).cont L) (slope_continuous i L) (smooth_faces i L)
    (slope_deriv i L) ⟨1/L,by positivity,(smooth d).inner L hL⟩ x).symm

/-- D12 and D13, lines 391–404. A common family of derivative
representatives is essential for successive tests. -/
structure ShellData (F : Frequency d → ℂ) where
  U : Fin d → ℕ → Frequency d → ℂ
  base : ∀ i, U i 0 = F
  integrable : ∀ i j, j ≤ d-2 → Integrable (U i j) (torusMeasure d)
  punctured : ∀ i j, j < d-2 → Punctured i (U i j) (U i (j+1))
  annular : ∀ i j, j < d-2 → Annular (U i j) (d-2-j)

/-- WEAK, lines 401–405. Successive first-order identities suffice for
the order d−2 tests, without taking higher derivatives of a cutoff. -/
theorem ShellData.tests (hd : 7 ≤ d) (h : ShellData F) (i : Fin d)
    (j : ℕ) (hj : j ≤ d-2) (x : Site d) :
    inverseCoeff (h.U i j) x = (Complex.I * (x i : ℂ))^j * inverseCoeff F x := by
  induction j with
  | zero => simp [h.base]
  | succ j ih =>
    rw [extend_mode hd (h.integrable i j (by omega)) (h.integrable i _ hj)
      (h.punctured i j hj) (by omega) (h.annular i j hj),ih (by omega),pow_succ']
    exact (mul_assoc _ _ _).symm

end C710.Deconvolution
