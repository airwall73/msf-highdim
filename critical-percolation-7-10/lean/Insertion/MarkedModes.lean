module

public import Insertion.MarkedTransform

@[expose] public section


/-! N24, lines 707–726. Apply radial weighting before orbit averaging. -/
noncomputable section
namespace C710.Continuation.Derivative
open Orbit Numeric Spectral Criterion Lace Deconvolution Deconvolution.Endpt Symbol MeasureTheory Inversion

open Diagrams Torus
open scoped ENNReal
attribute [local irreducible] Orbit.sites
variable {p : unitInterval}

theorem weighted_line (hp : p < pc nnSteps) : Summable (weighted (line p)) := by
  have he (x) := line_pos p x
  refine (Summable.mul_left 10 (line_finite hp)).of_nonneg_of_le
    (fun x => mul_nonneg (sq_nonneg _) (he _)) (fun x => ?_)
  rw [← mul_assoc,abs_of_nonneg (he _)]
  exact mul_le_mul_of_nonneg_right (Bootstrap.square_le x) (he _)

theorem line_move (hp : p < pc nnSteps) : Isotropic (weighted (line p)) := by
  intro σ ε x
  have h : inserted p = Prefixes.V p 2 1 := by rw [Prefixes.V,Spread.pow_one]; rfl
  have hin := (Prefixes.invariant p 2 1 (x := x) (y := signedPerm σ ε x)
    ((mem_sites _ _).mpr ⟨σ,ε,rfl⟩)).2
  rw [← h,inserted_eq hp] at hin
  have hh := (ENNReal.ofReal_eq_ofReal_iff (line_pos p _) (line_pos p _)).mp hin
  have he : euclidean (signedPerm σ ε x) = euclidean x := by
    unfold euclidean
    congr 1
    refine (Finset.sum_congr rfl (g := fun i => (x (σ i):ℝ)^2) ?_).trans
      (Equiv.sum_comp σ (fun i => (x i:ℝ)^2))
    intro i _
    cases h : ε i <;> simp [signedPerm,h]
  rw [weighted,hh,he,weighted]

theorem marked_modes (hp : p < pc nnSteps) (n l : ℕ) (x : Point) :
    markedRate p n l x = ENNReal.ofReal (∫ k, (fourier (weighted (line p)) k).re *
      modeProduct p n l k * Orbit.mode x k ∂torusMeasure 10) := by
  let f := fun x => ENNReal.ofReal (weighted (line p) x)
  have he : markedRate p n l = conv f (Prefixes.V p n l) := by
    unfold markedRate Prefixes.V radial
    rw [conv_assoc,conv_comm (convPow (positiveTau nnSteps p) n),inserted_eq hp]
    simp only [f,weighted,ENNReal.ofReal_mul (sq_nonneg _)]
  have ht := (v_modes hp n l).convolve (weighted_line hp)
    (fun x => mul_nonneg (sq_nonneg _) (line_pos p x))
  rw [he]
  refine average_mode ?_ x ?_
  · simp only [Complex.ofReal_mul,real_fourier (line_move hp).even]
    exact ht
  intro y hy
  obtain ⟨σ,ε,h⟩ := (mem_sites _ _).mp hy
  subst y
  refine Rotations.conv_invariant (Prefixes.move σ ε) ?_ ?_ x
  · intro u
    exact congrArg ENNReal.ofReal (line_move hp σ ε u)
  intro u
  exact (Prefixes.invariant p n l (x := u) (y := signedPerm σ ε u)
    ((mem_sites _ _).mpr ⟨σ,ε,rfl⟩)).2

end C710.Continuation.Derivative
