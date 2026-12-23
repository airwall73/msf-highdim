module

public import C710.Proofs.Iteration
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


/-! The reference Green kernel in the endpoint argument of §2.4. -/

noncomputable section
namespace C710.Criterion

open Filter Topology MeasureTheory Asymptotics Finset
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)}

/-- G19, lines 108 and 391–392. Per-coordinate isotropic variance. -/
def variance (S : Set (Site d)) : ℝ :=
  (∑' x, euclidean x ^ 2 * stepKernel S x) / d

/-- G19, lines 108, 391–392 and 502–503. The general generating step set
still needs the gap estimate. This is the integrability and gap part
needed by D15, including the variance used for matching. -/
structure WalkInput (S : Set (Site d)) : Prop where
  positive : 0 < variance S
  nonempty : S.Nonempty
  gap : ∀ᵐ k ∂torusMeasure d, stepSymbol S k < 1
  integrable : Integrable (fun k => (1 - stepSymbol S k)⁻¹) (torusMeasure d)

/-- D15, lines 407–410. Total mass of the ordinary walk at x. -/
def green (S : Set (Site d)) (x : Site d) : ℝ≥0∞ :=
  ∑' n, convPow (positiveStep S) n x

/-- D15, lines 407–410. Halfway between the even truncation and
the next truncation. This also converges at j = −1. -/
def polynomial (j : ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range (2*n), j^i) + j^(2*n)/2

/-- D15, line 407. Convergence of the averaged truncations, including
the periodic case where the ordinary geometric series oscillates. -/
theorem polynomial_limit {j : ℝ} (hj : |j| ≤ 1) (hlt : j < 1) :
    Tendsto (polynomial j) atTop (𝓝 (1-j)⁻¹) := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have he (n : ℕ) : polynomial j n = (j^(2*n)-1)/(j-1) + j^(2*n)/2 := by
    rw [polynomial, geom_sum_eq hlt.ne]
  by_cases hm : j = -1
  · subst j
    simp only [funext he, pow_mul]
    norm_num
  have hp := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (show |j| < 1 from abs_lt.mpr ⟨lt_of_le_of_ne (abs_le.mp hj).1 (Ne.symm hm), hlt⟩)).comp ht
  have h := ((hp.sub_const 1).div_const (j-1)).add (hp.div_const 2)
  rw [show ((0 : ℝ)-1)/(j-1)+0/2 = (1-j)⁻¹ by
    rw [zero_sub, zero_div, add_zero, ← neg_sub 1 j, neg_div_neg_eq, one_div]] at h
  exact h.congr fun n => (he n).symm

/-- D15, line 407. The Green multiplier plus one dominates every truncation. -/
theorem polynomial_le {j : ℝ} (hj : |j| ≤ 1) (hlt : j < 1) (n : ℕ) :
    |polynomial j n| ≤ (1-j)⁻¹ + 1 := by
  apply le_trans (abs_add_le _ _)
  apply add_le_add (Walk.geometric hj hlt n)
  rw [abs_div, abs_pow]
  norm_num
  linarith [pow_le_one₀ (abs_nonneg _) hj (n := 2*n)]

/-- D15, line 407. Fourier inversion at each finite walk length. -/
def coefficient (S : Set (Site d)) (x : Site d) (n : ℕ) : ℝ :=
  (inverseCoeff (fun k => (stepSymbol S k : ℂ)^n) x).re

/-- D15, line 407. Integrating a truncation gives a weighted finite walk sum. -/
theorem finite_green (h : Admissible S) (x : Site d) (n : ℕ) :
    (inverseCoeff (fun k => (polynomial (stepSymbol S k) n : ℂ)) x).re =
      (∑ i ∈ range (2*n), coefficient S x i) + coefficient S x (2*n)/2 := by
  let F := fun (i : ℕ) (k : Frequency d) => (stepSymbol S k : ℂ)^i * character (-k) x
  have hi (i : ℕ) : Integrable (F i) (torusMeasure d) := by
    have hc := Torus.step_continuous h.finite
    apply Torus.integrable_continuous
    unfold F character
    fun_prop
  have he (k : Frequency d) : (polynomial (stepSymbol S k) n : ℂ) * character (-k) x =
      (∑ i ∈ range (2*n), F i k) + F (2*n) k / 2 := by
    unfold polynomial F
    push_cast
    rw [← sum_mul]
    ring
  unfold inverseCoeff
  simp_rw [he]
  rw [integral_add (integrable_finsetSum _ (fun i _ => hi i)) ((hi _).div_const _),
    integral_finsetSum _ (fun i _ => hi i), integral_div, Complex.add_re,
    Complex.re_sum, Complex.div_ofNat_re]
  rfl

/-- D15, lines 407–408. Dominated convergence of the actual normalized
inverse coefficients. -/
theorem integral_limit (h : Admissible S) (w : WalkInput S) (x : Site d) :
    Tendsto (fun n => inverseCoeff (fun k => (polynomial (stepSymbol S k) n : ℂ)) x)
      atTop (𝓝 (inverseCoeff (fun k => (((1-stepSymbol S k)⁻¹ : ℝ) : ℂ)) x)) := by
  unfold inverseCoeff
  apply tendsto_integral_of_dominated_convergence (fun k => (1-stepSymbol S k)⁻¹ + 1)
  · intro n
    have hc := Torus.step_continuous h.finite
    apply Continuous.aestronglyMeasurable
    unfold polynomial character
    fun_prop
  · exact w.integrable.add (integrable_const _)
  · intro n
    filter_upwards [w.gap] with k hk
    have hc : ‖character (-k) x‖ = 1 := by simp [character, Complex.norm_exp]
    rw [norm_mul, hc, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact polynomial_le (Symbol.step_abs_le h.finite w.nonempty k) hk n
  filter_upwards [w.gap] with k hk
  have ht := polynomial_limit (Symbol.step_abs_le h.finite w.nonempty k) hk
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const _

/-- D15, line 407. The inverse of 1−j gives exactly the Green series,
including finiteness at each site. -/
theorem green_eq (h : Admissible S) (w : WalkInput S) (x : Site d) :
    let b := (inverseCoeff (fun k => (((1-stepSymbol S k)⁻¹ : ℝ) : ℂ)) x).re
    green S x ≠ ⊤ ∧ (green S x).toReal = b := by
  let b := (inverseCoeff (fun k => (((1-stepSymbol S k)⁻¹ : ℝ) : ℂ)) x).re
  let R := fun n : ℕ => ∑ i ∈ range n, coefficient S x i
  have hn (i) : 0 ≤ coefficient S x i := (Walk.power_representation h i).nonneg x
  have hp (n) : 0 ≤ R n := sum_nonneg fun i _ => hn i
  have ht : Tendsto (fun n => R (2*n) + coefficient S x (2*n)/2) atTop (𝓝 b) := by
    apply (Complex.continuous_re.continuousAt.tendsto.comp (integral_limit h w x)).congr
    exact fun n => finite_green h x n
  have hb : 0 ≤ b := ge_of_tendsto ht (Eventually.of_forall fun n =>
    add_nonneg (hp _) (div_nonneg (hn _) (by norm_num)))
  have hs : Tendsto (fun n => ENNReal.ofReal (R n)) atTop (𝓝 (green S x)) := by
    apply (ENNReal.tendsto_nat_tsum fun i => convPow (positiveStep S) i x).congr
    intro n
    unfold R
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
    exact sum_congr rfl fun i _ => (Walk.power_representation h i).coeff x
  have he : green S x = ENNReal.ofReal b := by
    apply le_antisymm
    · apply le_of_tendsto_of_tendsto' (hs.comp (show Tendsto (fun n : ℕ => 2*n) atTop atTop from
        tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)) (ENNReal.tendsto_ofReal ht)
      exact fun n => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
        (div_nonneg (hn _) (by norm_num)))
    apply le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal ht)
      (hs.comp (show Tendsto (fun n : ℕ => 2*n+1) atTop atTop from
        tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id))
    intro n
    apply ENNReal.ofReal_le_ofReal
    change R (2*n) + coefficient S x (2*n)/2 ≤ R (2*n+1)
    unfold R
    rw [sum_range_succ]
    linarith [hn (2*n)]
  rw [he]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb⟩

/-- LHARA, lines 407–410. Hara's walk asymptotic, specialized to the
isotropic per-coordinate variance. The multiplicative error is written
as an additive little-o term since the variance is positive. -/
def Hara (S : Set (Site d)) : Prop :=
  IsLittleO (atInfinity d)
    (fun x => (green S x).toReal - Real.Gamma ((d : ℝ)/2 - 1) /
      (2 * Real.pi ^ ((d : ℝ)/2) * variance S) * euclidean x ^ (2 - (d : ℝ)))
    (fun x => euclidean x ^ (2 - (d : ℝ)))

/-- D11, lines 391–392. Inverse coefficient of 1/u₀ with u₀ normalized
by matching its quadratic part to c₀|k|². -/
def reference (S : Set (Site d)) (c₀ : ℝ) (x : Site d) : ℝ :=
  (inverseCoeff (fun k => (((2*c₀ / variance S * (1-stepSymbol S k))⁻¹ : ℝ) : ℂ)) x).re

/-- D15, lines 407–410. Scaling 1−j by 2c₀/variance scales the inverse
coefficients by variance/(2c₀). -/
theorem reference_eq (h : Admissible S) (w : WalkInput S) (c₀ : ℝ) (x : Site d) :
    reference S c₀ x = variance S / (2*c₀) * (green S x).toReal := by
  rw [reference, (green_eq h w x).2]
  simp only [inverseCoeff, mul_inv, inv_div, Complex.ofReal_mul, mul_assoc,
    integral_const_mul, Complex.re_ofReal_mul]

/-- D15, lines 407–410. Cancel the walk variance to get the reference amplitude. -/
theorem reference_asymptotic (h : Admissible S) (w : WalkInput S) (ha : Hara S) (c₀ : ℝ) :
    IsLittleO (atInfinity d)
      (fun x => reference S c₀ x - Real.Gamma ((d : ℝ)/2 - 1) /
        (4 * Real.pi ^ ((d : ℝ)/2) * c₀) * euclidean x ^ (2 - (d : ℝ)))
      (fun x => euclidean x ^ (2 - (d : ℝ))) := by
  apply (ha.const_mul_left (variance S / (2*c₀))).congr_left
  intro x
  rw [reference_eq h w, mul_sub]
  congr 1
  have hv := w.positive.ne'
  by_cases hc : c₀ = 0
  · simp [hc]
  field_simp
  ring

end C710.Criterion
