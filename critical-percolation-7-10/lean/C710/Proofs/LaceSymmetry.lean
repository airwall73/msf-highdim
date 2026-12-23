module

public import C710.Proofs.LaceSeries

@[expose] public section


/-! Signed-coordinate symmetries from the subcritical equation, §2.3. -/

noncomputable section
namespace C710.Lace

open MeasureTheory Filter Topology Finset

variable {d : ℕ} {S : Set (Site d)} {p : ℕ → unitInterval}
  {u : ℕ → Site d → ℝ} {f : Site d → ℝ}

/-- K02, lines 309–312. Inversion for arbitrary real summable kernels.
The same identity recovers every coefficient in K04. -/
theorem invert (hf : Summable f) (x : Site d) :
    inverseCoeff (fourier f) x = (f x : ℂ) := by
  let A (y : Site d) (k : Frequency d) := (f y : ℂ) * character k (y-x)
  have hi (y) : Integrable (A y) (torusMeasure d) :=
    Torus.integrable_continuous (by unfold A character; fun_prop)
  have hs : Summable fun y => ∫ k, ‖A y k‖ ∂torusMeasure d := by
    simpa [A, character, Complex.norm_exp, integral_const, probReal_univ] using hf.norm
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have he (k : Frequency d) : ∑' y, A y k = fourier f k * character (-k) x := by
    rw [fourier, ← tsum_mul_right]
    refine tsum_congr fun y => ?_
    unfold A
    rw [mul_assoc, character, character, character, ← Complex.exp_add]
    simp only [Pi.neg_apply, Pi.sub_apply, Int.cast_sub, neg_mul, mul_sub, sum_neg_distrib,
      sum_sub_distrib, Complex.ofReal_neg, Complex.ofReal_sub]
    congr 2
    ring
  simp only [he] at h
  rw [inverseCoeff, ← h.tsum_eq, tsum_eq_single x]
  · simp [A, character, integral_const, probReal_univ]
  intro y hy
  unfold A
  rw [integral_const_mul, Torus.integral_character (sub_ne_zero.mpr hy), mul_zero]

/-- K02, lines 108 and 309. The signed permutation on sites. -/
def move (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) : Site d ≃+ Site d where
  toFun := signedPerm σ ε
  invFun := signedPerm σ.symm (fun i => ε (σ.symm i))
  left_inv x := by
    ext i
    cases ha : ε (σ.symm i) <;> simp [signedPerm, ha]
  right_inv x := by
    ext i
    cases ha : ε i <;> simp [signedPerm, ha]
  map_add' x y := by
    ext i
    cases ha : ε i <;> simp [signedPerm, ha, add_comm]

/-- K02, lines 309–312. The same signed permutation on frequencies. -/
def rotate (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (k : Frequency d) : Frequency d :=
  fun i => if ε i then -k (σ i) else k (σ i)

/-- K02, lines 309–312. Simultaneous signed reindexing preserves the pairing. -/
theorem rotate_fourier (f : Site d → ℝ) (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (k : Frequency d) :
    fourier f (rotate σ ε k) = fourier (f ∘ move σ ε) k := by
  rw [fourier, ← (move σ ε).toEquiv.tsum_eq, fourier]
  refine tsum_congr fun x => congrArg ((f (move σ ε x) : ℂ) * ·) ?_
  unfold character
  congr 3
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun i => k i * (x i : ℝ)))
  apply sum_congr rfl
  intro i _
  change rotate σ ε k i * (signedPerm σ ε x i : ℝ) = _
  cases ha : ε i <;> simp [rotate, signedPerm, ha]

/-- K02, lines 108 and 310. Symmetry of the subcritical two-point function. -/
theorem tau_move (h : Admissible S) (q : unitInterval)
    (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) :
    tau S q ∘ move σ ε = tau S q := by
  funext x
  exact (ENNReal.ofReal_eq_ofReal_iff (show 0 ≤ tau S q (move σ ε x) from measureReal_nonneg)
    (show 0 ≤ tau S q x from measureReal_nonneg)).mp
      (Rotations.tau_invariant h q (move σ ε) (h.invariant σ ε) x)

/-- K02, lines 108 and 309. Signed reindexing preserves the step kernel. -/
theorem step_move (h : Admissible S) (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) :
    stepKernel S ∘ move σ ε = stepKernel S := by
  funext x
  change stepKernel S (signedPerm σ ε x) = _
  by_cases hx : x ∈ S <;> simp [stepKernel, Set.indicator, h.invariant σ ε x, hx]

/-- K02, lines 195–199 and 309. The multiplier equation determines the
numerator uniquely, even at a potential zero of the transform of T. -/
theorem unique_numerator {N M T D z : ℂ} (h : (1 - z * (D*N)) * T = N)
    (h' : (1 - z * (D*M)) * T = M) : N = M := by
  have hN : N * (1 + z*D*T) = T := by linear_combination -h
  have hM : M * (1 + z*D*T) = T := by linear_combination -h'
  have hn : 1 + z*D*T ≠ 0 := by
    intro he
    rw [he, mul_zero] at hN
    simp [← hN] at he
  exact mul_right_cancel₀ hn (hN.trans hM.symm)

/-- K02, lines 309–312. The signed subcritical coefficients inherit every
lattice symmetry by uniqueness and inversion of the Fourier multiplier. -/
theorem subcritical_symmetry (h : Admissible S) (he : Equation S p u) (n : ℕ)
    (hs : Summable (u n)) (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (x : Site d) :
    u n (signedPerm σ ε x) = u n x := by
  have hh : fourier (u n ∘ move σ ε) = fourier (u n) := by
    funext k
    have ha := he n (rotate σ ε k)
    have hb := he n k
    rw [denominator_eq h.finite hs, rotate_fourier (stepKernel S), step_move h,
      rotate_fourier (tau S _), tau_move h] at ha
    rw [denominator_eq h.finite hs] at hb
    have hu := unique_numerator ha hb
    rw [numerator_eq hs, numerator_eq hs, rotate_fourier] at hu
    exact add_left_cancel hu
  have hs' : Summable (u n ∘ move σ ε) := (move σ ε).toEquiv.summable_iff.mpr hs
  have hi := invert hs' x
  rw [hh, invert hs] at hi
  exact Complex.ofReal_injective hi.symm

/-- K02, lines 309–312. Retain signed-coordinate symmetries at the limit. -/
theorem limit_symmetry (h : Admissible S) (he : Equation S p u) (hc : Converges u f)
    (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (x : Site d) :
    f (signedPerm σ ε x) = f x :=
  tendsto_nhds_unique ((hc.point _).congr (fun n =>
    subcritical_symmetry h he n (hc.source n) σ ε x)) (hc.point x)

/-- K02, lines 309–312. Adding the point mass and taking D*N preserve
the signed symmetries, hence the critical denominator is isotropic. -/
theorem denominator_symmetry (h : Admissible S) (he : Equation S p u) (hc : Converges u f)
    (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (x : Site d) :
    denominator S (zc S) f (signedPerm σ ε x) = denominator S (zc S) f x := by
  have hN (y) : numerator f (move σ ε y) = numerator f y := by
    unfold numerator
    simp only [show f (move σ ε y) = f y from limit_symmetry h he hc σ ε y, map_eq_zero_iff _ (move σ ε).injective]
  change denominator S (zc S) f (move σ ε x) = _
  simp only [denominator, map_eq_zero_iff _ (move σ ε).injective]
  congr 2
  rw [average, ← (move σ ε).toEquiv.tsum_eq, average]
  apply tsum_congr
  intro y
  change stepKernel S (move σ ε y) * numerator f (move σ ε x - move σ ε y) = _
  rw [← map_sub, hN, show stepKernel S (move σ ε y) = _ from
    congrFun (step_move h σ ε) y]

end C710.Lace
