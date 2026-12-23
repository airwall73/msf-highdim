module

public import Insertion.OrbitInversion

@[expose] public section


/-! N22, lines 682–705. The V majorant uses the subcritical F₂
bound. For W the only extra input is the N21 trace multiplier
bound. We can take Q at its lower endpoint throughout. -/
noncomputable section
namespace C710.Continuation
open MeasureTheory Filter Torus Numeric Inversion Orbit Diagrams Symbol Finset
open scoped ENNReal
attribute [local irreducible] Orbit.sites

variable {p : unitInterval} {g : ℝ}

def envelopeTerm (n l : ℕ) (x : Point) (k : Wave) :=
  density n k * (|stepSymbol nnSteps k| ^ l * |mode x k|)

theorem envelope_integrable {n : ℕ} (hn : 2*n < 10) (l : ℕ) (x : Point) :
    Integrable (envelopeTerm n l x) (torusMeasure 10) :=
  density_mul hn (((step_continuous nn.finite).abs.pow _).mul (mode_continuous x).abs)

theorem mode_ceiling (hp : p < pc nnSteps) (hf : F2 p ≤ g) (n l : ℕ) (x : Point)
    (k : Wave) (hk : k ∈ torusBox 10) (hk0 : k ≠ 0) :
    |modeProduct p n l k * mode x k| ≤ (alpha*g)^n * envelopeTerm n l x k := by
  have ha : 0 ≤ realTau p k := Lace.positive_fourier nn (Bootstrap.nn_sum hp) k
  have he : realTau p k ≤ (alpha*g)*(1-stepSymbol nnSteps k)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact fourier_of_F2 hf hk hk0
  rw [modeProduct,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha he n) (by positivity)) (by positivity)).trans_eq ?_
  unfold envelopeTerm density
  rw [mul_pow]
  ring

theorem v_price (hp : p < pc nnSteps) (hf : F2 p ≤ g)
    {n : ℕ} (hn : 2*n < 10) (l : ℕ) (x : Point) :
    Prefixes.V p n l x ≤ ENNReal.ofReal ((alpha*g)^n * cost n l x) := by
  rw [average_mode (v_modes hp n l) x (fun _ hy => (Prefixes.invariant _ _ _ hy).2)]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ (alpha*g)^n * ∫ k, envelopeTerm n l x k ∂torusMeasure 10
  rw [← integral_const_mul]
  apply integral_mono_ae _ ((envelope_integrable hn l x).const_mul _)
  · filter_upwards [almost_everywhere_box 10 (by decide)] with k hk
    exact (le_abs_self _).trans (mode_ceiling hp hf n l x k hk.1 hk.2)
  have ht := Complex.continuous_re.comp (continuous_fourier (Bootstrap.nn_sum hp))
  have hj := step_continuous nn.finite
  exact integrable_continuous (((ht.pow n).mul (hj.pow l)).mul (mode_continuous x))

/-- The three N21 coefficients of g, g²|j| and g² (682–689).
The four terms in line 684 contribute to the first and third. -/
structure TraceBound (p : unitInterval) (A B C : ℝ) : Prop where
  upper : ∀ k ∈ torusBox 10, k ≠ 0 →
    |(fourier (traceLine p) k).re| ≤ A*density 1 k +
      B*density 2 k*|stepSymbol nnSteps k| + C*density 2 k

def Uprice (g A B C : ℝ) (n l : ℕ) (x : Point) :=
  (alpha*g)^n * (A*cost (n+1) l x + B*cost (n+2) (l+1) x + C*cost (n+2) l x)

theorem w_price (hp : p < pc nnSteps) (hf : F2 p ≤ g) {A B C : ℝ}
    (ht : TraceBound p A B C) {n : ℕ} (hn : n ≤ 2) (l : ℕ) (x : Point) :
    W p n l x ≤ ENNReal.ofReal (Uprice g A B C n l x) := by
  rw [w_modes hp]
  apply ENNReal.ofReal_le_ofReal
  have h1 := (envelope_integrable (n := n+1) (by omega) l x).const_mul A
  have h2 := (envelope_integrable (n := n+2) (by omega) (l+1) x).const_mul B
  have h3 := (envelope_integrable (n := n+2) (by omega) l x).const_mul C
  have h12 : Integrable (fun k => A*envelopeTerm (n+1) l x k + B*envelopeTerm (n+2) (l+1) x k)
      (torusMeasure 10) := h1.add h2
  have he : Uprice g A B C n l x =
      ∫ k, (alpha*g)^n * (A*envelopeTerm (n+1) l x k + B*envelopeTerm (n+2) (l+1) x k +
        C*envelopeTerm (n+2) l x k) ∂torusMeasure 10 := by
    rw [integral_const_mul,integral_add h12 h3,integral_add h1 h2,
      integral_const_mul,integral_const_mul,integral_const_mul]
    rfl
  rw [he]
  apply integral_mono_ae _ (((h1.add h2).add h3).const_mul _)
  · filter_upwards [almost_everywhere_box 10 (by decide)] with k hk
    have hd := ht.upper k hk.1 hk.2
    have hm := mode_ceiling hp hf n l x k hk.1 hk.2
    refine (le_abs_self _).trans ?_
    rw [mul_assoc,abs_mul]
    apply (mul_le_mul hd hm (abs_nonneg _) ((abs_nonneg _).trans hd)).trans_eq
    unfold envelopeTerm density
    simp only [pow_add,Pi.add_apply]
    ring
  have hh := Complex.continuous_re.comp (continuous_fourier (trace_sum hp))
  have hτ := Complex.continuous_re.comp (continuous_fourier (Bootstrap.nn_sum hp))
  have hj := step_continuous nn.finite
  exact integrable_continuous ((hh.mul ((hτ.pow n).mul (hj.pow l))).mul (mode_continuous x))

end C710.Continuation
