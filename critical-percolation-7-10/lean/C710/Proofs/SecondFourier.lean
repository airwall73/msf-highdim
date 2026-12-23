module

public import C710.Proofs.LowLimit
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section


/-! The untruncated Fourier estimates common to sections 3 and 4.5. -/
noncomputable section
namespace C710.Spectral

open Filter Topology Finset Lace Criterion Deconvolution Deconvolution.Endpt

variable {d j : ℕ} {S : Set (Site d)} {f N F T : Site d → ℝ} {B c : ℝ}
  {k : Frequency d} {i : Fin d} {p : unitInterval}

def Finite (f : Site d → ℝ) : Prop := Summable (fun x => bracket x ^ 2 * |f x|)
def mass (f : Site d → ℝ) := ∑' x, bracket x ^ 2 * |f x|

structure Controlled (f : Site d → ℝ) (B : ℝ) : Prop where
  finite : Finite f
  even : ∀ x, f (-x) = f x
  le : mass f ≤ B

theorem coeff (hj : j ≤ 2) (f : Site d → ℝ) (k : Frequency d) (i : Fin d) (x : Site d) :
    ‖multiplier i j f x * character k x‖ ≤ bracket x ^ 2 * |f x| := by
  rw [norm_mul,HY.unit_mode,mul_one,mult_norm]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _)
    (coordinate_bound x i) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj)) (abs_nonneg _)

theorem Finite.series (hf : Finite f) (hj : j ≤ 2) (k : Frequency d) (i : Fin d) :
    Summable (fun x => multiplier i j f x * character k x) :=
  Summable.of_norm_bounded hf (coeff hj f k i)

theorem Controlled.bound (hf : Controlled f B) (hj : j ≤ 2) (k : Frequency d) (i : Fin d) :
    ‖raw f i k j‖ ≤ B :=
  (norm_tsum_le_tsum_norm (hf.finite.series hj k i).norm).trans
    (((hf.finite.series hj k i).norm.tsum_le_tsum (coeff hj f k i) hf.finite).trans hf.le)

/-- SF and NF, lines 511 and 812. Evenness makes the first derivative
at zero vanish. Estimating the difference costs exactly two moments. -/
theorem Controlled.first (hf : Controlled f B) (k : Frequency d) (i : Fin d) :
    ‖raw f i k 1‖ ≤ (d:ℝ)*frequencyNorm k*B := by
  have hz : HasSum (multiplier i 1 f) 0 := by
    have hs : Summable (multiplier i 1 f) := by
      simpa [character] using hf.finite.series (by decide : 1 ≤ 2) 0 i
    have hs' := hs.hasSum.comp (box_limit d)
    have he : ∑' x, multiplier i 1 f x = 0 :=
      tendsto_nhds_unique hs' (by
        change Tendsto (fun L => ∑ x ∈ box d L, multiplier i 1 f x) atTop (𝓝 0)
        simp [first_zero hf.even i])
    exact he ▸ hs.hasSum
  have hs := (hf.finite.series (by decide : 1 ≤ 2) k i).hasSum.sub hz
  rw [sub_zero] at hs
  have hk : 0 ≤ frequencyNorm k := Real.sqrt_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left hf.le (show 0 ≤ (d:ℝ)*frequencyNorm k by positivity))
  unfold mass raw
  rw [← hs.tsum_eq,← tsum_mul_left]
  apply (norm_tsum_le_tsum_norm hs.summable.norm).trans
  refine hs.summable.norm.tsum_le_tsum ?_ (Summable.mul_left _ hf.finite)
  intro x
  have hc : ‖character k x - 1‖ ≤ d * (frequencyNorm k * bracket x) :=
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := Symbol.phase k x)).trans
      ((Real.norm_eq_abs _).le.trans (phase_bound k x))
  rw [← mul_sub_one,norm_mul,mult_norm,pow_one]
  have ht := mul_le_mul_of_nonneg_right (coordinate_bound x i) (abs_nonneg (f x))
  exact (mul_le_mul ht hc (norm_nonneg _)
    (mul_nonneg (bracket_pos x).le (abs_nonneg _))).trans_eq (by ring)

theorem term_series {X : Type} {g g' : X → ℝ → ℂ} {u : X → ℝ}
    (hs : Summable u) (h0 : Summable fun x => g x 0)
    (hh : ∀ x t, HasDerivAt (g x) (g' x t) t)
    (hu : ∀ x t, ‖g' x t‖ ≤ u x) (t : ℝ) :
    HasDerivAt (fun s => ∑' x, g x s) (∑' x, g' x t) t :=
  hasDerivAt_tsum hs hh hu h0 t

def part (f : Site d → ℝ) (i : Fin d) (k : Frequency d)
    (j : ℕ) (x : Site d) (t : ℝ) := multiplier i j f x * character (k+Pi.single i t) x

theorem part_summable (hf : Finite f) (hj : j+1 ≤ 2) (i : Fin d) (k : Frequency d) :
    Summable (fun x => part f i k j x 0) := by
  unfold part
  simp only [Pi.single_zero,add_zero]
  apply hf.series
  omega

theorem part_bound (hj : j+1 ≤ 2) (i : Fin d) (k : Frequency d)
    (x : Site d) (t : ℝ) : ‖part f i k (j+1) x t‖ ≤ bracket x ^ 2 * |f x| := by
  unfold part
  apply coeff
  exact hj

theorem part_deriv (f : Site d → ℝ) (i : Fin d) (k : Frequency d)
    (j : ℕ) (x : Site d) (t : ℝ) : HasDerivAt (part f i k j x) (part f i k (j+1) x t) t := by
  have he : part f i k (j+1) x t = multiplier i j f x *
      (character (k+Pi.single i t) x * (Complex.I * (x i : ℂ))) := by
    simp only [part,multiplier,pow_succ]
    ring
  rw [he]
  exact (character_derivative i k x t).const_mul (multiplier i j f x)

/-- SF and NF, lines 511 and 812. Termwise derivatives on the full
periodic extension follow by the uniform summable majorant. -/
theorem Finite.derivative (hf : Finite f) (hj : j+1 ≤ 2) (i : Fin d) (k : Frequency d) (r : ℝ) :
    HasDerivAt (fun t => raw f i (k + Pi.single i t) j)
      (raw f i (k + Pi.single i r) (j+1)) r := by
  exact term_series (g := part f i k j) (g' := part f i k (j+1))
    (u := fun x => bracket x ^ 2 * |f x|) hf (part_summable hf hj i k)
    (part_deriv f i k j) (part_bound hj i k) r

theorem Finite.diff (hf : Finite f) (i : Fin d) (k : Frequency d) :
    let u := fun t : ℝ => fourier f (k + Pi.single i t)
    DifferentiableAt ℝ u 0 ∧ DifferentiableAt ℝ (deriv u) 0 ∧
    ∀ j ≤ 2, iteratedDeriv j u 0 = raw f i k j := by
  let u := fun t : ℝ => fourier f (k + Pi.single i t)
  have h (t : ℝ) : HasDerivAt u (raw f i (k+Pi.single i t) 1) t := by
    simpa only [raw_zero] using hf.derivative (by decide : 0+1 ≤ 2) i k t
  have hh : deriv u = fun t => raw f i (k+Pi.single i t) 1 := funext fun t => (h t).deriv
  have h₂ : HasDerivAt (deriv u) (raw f i k 2) 0 := by
    rw [hh]
    simpa using hf.derivative (by decide : 1+1 ≤ 2) i k 0
  refine ⟨(h 0).differentiableAt,h₂.differentiableAt,?_⟩
  intro j hj
  change iteratedDeriv j u 0 = _
  interval_cases j
  · simp [u,raw_zero]
  · simpa using (h 0).deriv
  · simpa [iteratedDeriv_succ] using h₂.deriv

end C710.Spectral
