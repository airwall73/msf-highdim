module

public import Insertion.Gaussian
public import C710.Proofs.CubeStep

@[expose] public section


/-! S07–S08, lines 470–484. Keep the first two returns separate. Use
the four-step Fourier estimate in the improvement and positive partial
sums of the walk at initialization. -/

noncomputable section
namespace C710.BallCount

open Diagrams Spread Inversion Numeric MeasureTheory Filter Walk Torus
open scoped Topology ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

def fourCost (S : Set (Site d)) :=
  ∫ k, stepSymbol S k ^ 4 * (1-stepSymbol S k)⁻¹ ∂torusMeasure d

def thirdReturn (S : Set (Site d)) := ∫ k, stepSymbol S k ^ 3 ∂torusMeasure d

theorem third_origin (h : Admissible S) :
    convPow (positiveStep S) 3 0 = ENNReal.ofReal (thirdReturn S) ∧ 0 ≤ thirdReturn S := by
  have he := (power_representation h 3).coeff 0
  have hn := (power_representation h 3).nonneg 0
  have hr : inverseCoeff (fun k => (stepSymbol S k : ℂ)^3) 0 =
      Complex.ofReal (thirdReturn S) := by
    rw [inverseCoeff,thirdReturn,← integral_complex_ofReal]
    simp [character]
  rw [hr,Complex.ofReal_re] at he hn
  exact ⟨he,hn⟩

theorem four_ae (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S) (hd : 2 < d) :
    (fun k => stepSymbol S k ^ 4 * (1-stepSymbol S k)⁻¹) =ᵐ[torusMeasure d]
      fun k => stepSymbol S k ^ 2 * ((1-stepSymbol S k)⁻¹)^1 -
        stepSymbol S k ^ 2 - stepSymbol S k ^ 3 := by
  filter_upwards [almost_everywhere_box d (by omega)] with k hk
  have hp := Symbol.gap_pos h.finite hu hk.1 hk.2
  field_simp
  ring

theorem four_integrable (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S) (hd : 2 < d) :
    Integrable (fun k => stepSymbol S k ^ 4 * (1-stepSymbol S k)⁻¹) (torusMeasure d) :=
  (((walk_integrable h.finite hu (h := 1) hd).sub
    (integrable_continuous ((step_continuous h.finite).pow 2))).sub
    (integrable_continuous ((step_continuous h.finite).pow 3))).congr (four_ae h hu hd).symm

theorem four_eq (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S) (hd : 2 < d) :
    fourCost S = walkIntegral S 1 - (degree S:ℝ)⁻¹ - thirdReturn S := by
  have h1 := walk_integrable h.finite hu (h := 1) hd
  have h2 : Integrable (fun k => stepSymbol S k ^ 2) (torusMeasure d) :=
    integrable_continuous ((step_continuous h.finite).pow 2)
  have h3 : Integrable (fun k => stepSymbol S k ^ 3) (torusMeasure d) :=
    integrable_continuous ((step_continuous h.finite).pow 3)
  have h12 : Integrable (fun k => stepSymbol S k ^ 2 * ((1-stepSymbol S k)⁻¹)^1 -
      stepSymbol S k ^ 2) (torusMeasure d) := h1.sub h2
  rw [fourCost,integral_congr_ae (four_ae h hu hd),integral_sub h12 h3,
    integral_sub h1 h2,second_moment h ⟨_, hu ⟨0,by omega⟩⟩]
  rfl

theorem four_nonneg (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S) (hd : 2 < d) :
    0 ≤ fourCost S := by
  apply integral_nonneg_of_ae
  filter_upwards [almost_everywhere_box d (by omega)] with k hk
  exact mul_nonneg (by positivity) (inv_nonneg.mpr (Symbol.gap_pos h.finite hu hk.1 hk.2).le)

theorem four_bootstrap (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S) (hd : 2 < d)
    {K : ℝ} (hr : CubeStep.Regular S p K) (x : Site d) :
    conv (convPow (positiveStep S) 4) (positiveTau S p) x ≤ ENNReal.ofReal (K*fourCost S) := by
  have he := (power_representation h 4).convolve hr.summable
    (fun x => show 0 ≤ tau S p x from measureReal_nonneg)
  rw [conv_comm]
  change conv (fun y => ENNReal.ofReal (tau S p y)) (convPow (positiveStep S) 4) x ≤ _
  rw [he.coeff]
  apply ENNReal.ofReal_le_ofReal
  refine (Complex.re_le_norm _).trans ?_
  rw [inverseCoeff,fourCost, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((four_integrable h hu hd).const_mul _)
  filter_upwards [almost_everywhere_box d (by omega)] with k hk
  have hg := Symbol.gap_pos h.finite hu hk.1 hk.2
  have hb := hr.g₂ k hk.1 hk.2
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg,mul_comm] at hb
  have ht := (le_div_iff₀ hg).mpr hb
  have hc : ‖character (-k) x‖ = 1 := by simp [character,Complex.norm_exp]
  rw [norm_mul,hc,mul_one,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    (show Even 4 from ⟨2,rfl⟩).pow_abs]
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ stepSymbol S k ^ 4)).trans_eq
    (by rw [div_eq_mul_inv]; ring)

/-- S08, lines 477–480. The even partial sums start after four steps. -/
theorem partial_four (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S) (hd : 2 < d)
    (n : ℕ) (x : Site d) :
    ∑ i ∈ Finset.range (2 * n), convPow (positiveStep S) (4 + i) x ≤
      ENNReal.ofReal (fourCost S) := by
  let f := fun (i : ℕ) (k : Frequency d) =>
    (stepSymbol S k : ℂ) ^ (4 + i) * character (-k) x
  have hi (i) : Integrable (f i) (torusMeasure d) := by
    apply Torus.integrable_continuous
    have hc := Torus.step_continuous h.finite
    unfold f character
    fun_prop
  have he (i) : convPow (positiveStep S) (4 + i) x =
      ENNReal.ofReal (∫ k, f i k ∂torusMeasure d).re :=
    (power_representation h _).coeff _
  have hn (i) : 0 ≤ (∫ k, f i k ∂torusMeasure d).re :=
    (power_representation h (4 + i)).nonneg x
  simp only [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i), ← Complex.re_sum,
    ← integral_finsetSum _ (fun i _ => hi i)]
  apply ENNReal.ofReal_le_ofReal
  refine (Complex.re_le_norm _).trans ?_
  apply norm_integral_le_of_norm_le (four_integrable h hu hd)
  filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
  have hg := geometric (Symbol.step_abs_le h.finite ⟨_, hu ⟨0, by omega⟩⟩ k)
    (sub_pos.mp (Symbol.gap_pos h.finite hu hk.1 hk.2)) n
  have hc : ‖character (-k) x‖ = 1 := by simp [character, Complex.norm_exp]
  simp only [f, ← Finset.sum_mul, pow_add, ← Finset.mul_sum, ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, hc, mul_one,
    abs_pow, show |stepSymbol S k|^4 = stepSymbol S k ^ 4 from (Even.pow_abs (show Even 4 from ⟨2,rfl⟩) _)]
  exact mul_le_mul_of_nonneg_left hg (Even.pow_nonneg (show Even 4 from ⟨2,rfl⟩) _)

/-- S08, lines 477–480. At z < 1 the even walk sums dominate D²*T in the limit. -/
theorem below_four (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S) (hd : 2 < d)
    (hz : z S p < 1) (x : Site d) :
    conv (convPow (positiveStep S) 4) (positiveTau S p) x ≤ ENNReal.ofReal (fourCost S) := by
  let C := ENNReal.ofReal (fourCost S)
  let Z := ENNReal.ofReal (z S p)
  have hZ : Z < 1 := ENNReal.ofReal_lt_one.mpr hz
  have ht : Tendsto (fun n : ℕ => C + Z ^ (2 * n)) atTop (𝓝 C) := by
    have hsq : Z ^ 2 < 1 := by rw [sq]; exact (mul_le_of_le_one_left' hZ.le).trans_lt hZ
    simpa only [pow_mul, add_zero] using (tendsto_const_nhds (x := C)).add
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hsq)
  exact ge_of_tendsto ht (Eventually.of_forall fun n =>
    (finite_domination h ⟨_, hu ⟨0, by omega⟩⟩ hz.le 4 (2 * n) x).trans
      (add_le_add (partial_four h hu hd n x) le_rfl))

/-- S09, lines 477–480. The left limit of the increasing coupling proves the
initial walk comparison at z = 1 without any Fourier bootstrap assumption. -/
theorem four_at_one (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S) (hd : 2 < d)
    (hz : z S p = 1) (x : Site d) :
    conv (convPow (positiveStep S) 4) (positiveTau S p) x ≤ ENNReal.ofReal (fourCost S) := by
  have hp : (0 : unitInterval) < p := by
    have h0 : 0 < (p : ℝ) := pos_of_mul_pos_right
      (show 0 < (degree S : ℝ) * p by change 0 < z S p; rw [hz]; exact zero_lt_one) (Nat.cast_nonneg _)
    exact h0
  obtain ⟨q, hm, hq, ht⟩ := exists_seq_strictMono_tendsto' hp
  let D := convPow (positiveStep S) 4
  have hs : Tendsto (fun n => conv D (positiveTau S (q n)) x) atTop
      (𝓝 (conv D (positiveTau S p) x)) := by
    apply Coupling.tsum_tendsto (f := fun n y => D y * positiveTau S (q n) (x - y))
      (g := fun y => D y * positiveTau S p (x - y))
    · exact fun _ _ hn y => mul_le_mul' le_rfl (Diagrams.tau_mono (hm.monotone hn) _)
    intro y
    apply ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal (Coupling.tau_tendsto S hm.monotone ht (x - y)))
    right
    rw [show D y = _ from (power_representation h 4).coeff y]
    exact ENNReal.ofReal_ne_top
  apply le_of_tendsto hs
  refine Eventually.of_forall fun n => below_four h hu hd ?_ x
  rw [← hz]
  exact mul_lt_mul_of_pos_left (show (q n : ℝ) < p from (hq n).2)
    (Symbol.card_pos h.finite ⟨_, hu ⟨0, by omega⟩⟩)

end C710.BallCount
