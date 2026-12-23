module

public import Insertion.Minkowski
public import C710.Proofs.Exit

@[expose] public section


/-! N22, lines 691–705. Invert the actual convolution and average
over its orbit before taking an absolute value. -/
noncomputable section
namespace C710.Continuation
open MeasureTheory Filter Torus Numeric Inversion Orbit Diagrams Symbol Finset
open scoped ENNReal
attribute [local irreducible] Orbit.sites

variable {p : unitInterval}

abbrev realTau (p : unitInterval) (k : Wave) := (fourier (tau nnSteps p) k).re

def modeProduct (p : unitInterval) (n l : ℕ) (k : Wave) :=
  realTau p k ^ n * stepSymbol nnSteps k ^ l

theorem v_modes (hp : p < pc nnSteps) (n l : ℕ) :
    Represents (Prefixes.V p n l) (fun k => (modeProduct p n l k:ℂ)) := by
  have hs := Bootstrap.nn_sum hp
  have h (i : ℕ) : Represents (Prefixes.V p i l)
      (fun k => fourier (tau nnSteps p) k ^ i * (stepSymbol nnSteps k:ℂ) ^ l) := by
    induction i with
    | zero =>
      simp only [Prefixes.V,show convPow (positiveTau nnSteps p) 0 = Spread.atom 10 from rfl,Spread.conv_atom_right,pow_zero,one_mul]
      exact Walk.power_representation nn _
    | succ i ih =>
      have he : Prefixes.V p (i+1) l = conv (positiveTau nnSteps p) (Prefixes.V p i l) := by
        rw [Prefixes.V,convPow,← conv_assoc,conv_comm]
        rfl
      rw [he]
      simp only [pow_succ',mul_assoc]
      exact ih.convolve hs fun _ => measureReal_nonneg
  simpa only [modeProduct,realTau,Complex.ofReal_mul,Complex.ofReal_pow,real_tau nn p]
    using h n

theorem average_mode {A : PositiveKernel 10} {f : Wave → ℝ}
    (ha : Represents A (fun k => (f k:ℂ))) (x : Point)
    (hin : ∀ y ∈ sites x, A y = A x) :
    A x = ENNReal.ofReal (∫ k, f k * mode x k ∂torusMeasure 10) := by
  have hc : Continuous f := by
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.comp ha.continuous
  have he (y : Point) : (inverseCoeff (fun k => (f k:ℂ)) y).re =
      ∫ k, f k * Real.cos (phase k y) ∂torusMeasure 10 := by
    have hh := integral_re (integrable_continuous
      (by unfold character; fun_prop : Continuous fun k => (f k:ℂ)*character (-k) y))
    change (∫ k, ((f k:ℂ)*character (-k) y).re ∂torusMeasure 10) =
      (inverseCoeff (fun k => (f k:ℂ)) y).re at hh
    rw [← hh]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp [character,Complex.exp_re,phase]
  have hx (y : Point) : A y = ENNReal.ofReal (∫ k, f k * Real.cos (phase k y) ∂torusMeasure 10) :=
    (ha.coeff y).trans (congrArg _ (he y))
  have hy (y : Point) : 0 ≤ ∫ k, f k * Real.cos (phase k y) ∂torusMeasure 10 :=
    (ha.nonneg y).trans_eq (he y)
  have hi (y : Point) : Integrable (fun k => f k * Real.cos (phase k y)) (torusMeasure 10) :=
    integrable_continuous (by unfold phase; fun_prop)
  have h0 : A x ≠ ⊤ := by rw [hx]; exact ENNReal.ofReal_ne_top
  conv => lhs; rw [← ENNReal.ofReal_toReal h0]
  congr 1
  simp only [mode,← mul_div_assoc,mul_sum]
  rw [integral_div,integral_finsetSum _ (fun y _ => hi y)]
  have ht (y) (ey : y ∈ sites x) :
      (∫ k, f k * Real.cos (phase k y) ∂torusMeasure 10) = (A x).toReal := by
    rw [← hin y ey,hx,ENNReal.toReal_ofReal (hy _)]
  rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (positive_card x).ne']

def traceLine (p : unitInterval) (x : Point) := euclidean x^2 * tau nnSteps p x

theorem trace_sum (hp : p < pc nnSteps) : Summable (traceLine p) := by
  refine ((Bootstrap.weighted_sum hp 2).mul_left 10).of_nonneg_of_le
    (fun x => mul_nonneg (sq_nonneg _) measureReal_nonneg) (fun x => ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Bootstrap.square_le x) measureReal_nonneg

theorem trace_move (p : unitInterval) (σ : Equiv.Perm Axis) (ε : Axis → Bool) (x : Point) :
    traceLine p (signedPerm σ ε x) = traceLine p x := by
  have hr := Rotations.tau_invariant nn p (Prefixes.move σ ε) (nn.invariant σ ε) x
  have hh : tau nnSteps p (signedPerm σ ε x) = tau nnSteps p x :=
    (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg measureReal_nonneg).mp hr
  rw [traceLine,hh,traceLine]
  have he : euclidean (signedPerm σ ε x) = euclidean x := by
    unfold euclidean
    congr 1
    refine (sum_congr rfl (g := fun i => (x (σ i):ℝ)^2) ?_).trans (Equiv.sum_comp σ (fun i => (x i:ℝ)^2))
    intro i _
    cases h : ε i <;> simp [signedPerm,h]
  rw [he]

theorem w_modes (hp : p < pc nnSteps) (n l : ℕ) (x : Point) :
    W p n l x = ENNReal.ofReal (∫ k, (fourier (traceLine p) k).re * modeProduct p n l k *
      mode x k ∂torusMeasure 10) := by
  let f := fun x => ENNReal.ofReal (traceLine p x)
  have he : W p n l = conv f (Prefixes.V p n l) := by
    unfold W Prefixes.V
    rw [conv_assoc,conv_comm (convPow (positiveTau nnSteps p) n)]
    simp only [f,traceLine,ENNReal.ofReal_mul (sq_nonneg _),positiveTau]
  have ht := (v_modes hp n l).convolve (trace_sum hp)
    (fun _ => mul_nonneg (sq_nonneg _) measureReal_nonneg)
  rw [he]
  refine average_mode ?_ x ?_
  · simp only [Complex.ofReal_mul,real_fourier (Criterion.Isotropic.even (trace_move p))]
    exact ht
  intro y hy
  obtain ⟨σ,ε,h⟩ := (mem_sites _ _).mp hy
  subst y
  refine Rotations.conv_invariant (Prefixes.move σ ε) ?_ ?_ x
  · intro u
    exact congrArg ENNReal.ofReal (trace_move p σ ε u)
  intro u
  exact (Prefixes.invariant p n l (x := u) (y := signedPerm σ ε u)
    ((mem_sites _ _).mpr ⟨σ,ε,rfl⟩)).2

end C710.Continuation
