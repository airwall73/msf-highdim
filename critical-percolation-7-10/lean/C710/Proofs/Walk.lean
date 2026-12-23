module

public import C710.Proofs.Inversion

@[expose] public section


/-! Finite walk sums and the starting comparison in §3. -/

noncomputable section
namespace C710.Walk

open Diagrams Spread Inversion Numeric MeasureTheory Filter
open scoped Topology ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

/-- Lines 108 and 485. The step distribution has mass one. -/
theorem step_mass (hf : S.Finite) (hne : S.Nonempty) :
    ∑' y, positiveStep S y = 1 := by
  rw [tsum_eq_sum (s := hf.toFinset)]
  · have he (y) (hy : y ∈ hf.toFinset) : positiveStep S y = ENNReal.ofReal (degree S : ℝ)⁻¹ := by
      rw [positiveStep, stepKernel, Set.indicator_of_mem (hf.mem_toFinset.mp hy)]
    have hd := Symbol.card_pos hf hne
    rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hf, ← show degree S = S.ncard from rfl, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one]
  · intro y hy
    have hn : y ∉ S := fun h => hy (hf.mem_toFinset.mpr h)
    simp [positiveStep, stepKernel, hn]

/-- Lines 477–478. Convolution with additional steps preserves the probability ceiling. -/
theorem averaged_le_one (h : Admissible S) (hne : S.Nonempty) (p : unitInterval)
    (r : ℕ) (x : Site d) : conv (convPow (positiveStep S) r) (positiveTau S p) x ≤ 1 := by
  induction r generalizing x with
  | zero =>
    change conv (atom d) _ x ≤ _
    rw [conv_atom, positiveTau, tau, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact prob_le_one
  | succ r ih =>
    rw [convPow, conv_comm (convPow _ r), conv_assoc, conv]
    refine le_trans (ENNReal.tsum_le_tsum (g := fun y => positiveStep S y * 1)
      (fun y => mul_le_mul' le_rfl (ih (x - y)))) ?_
    simp [step_mass h.finite hne]

/-- Lines 470 and 485. Iterate the first-step inequality after r steps. -/
theorem iterate_once (h : Admissible S) (p : unitInterval) (r : ℕ) (x : Site d) :
    conv (convPow (positiveStep S) r) (positiveTau S p) x ≤
      convPow (positiveStep S) r x + ENNReal.ofReal (z S p) *
        conv (convPow (positiveStep S) (r + 1)) (positiveTau S p) x := by
  have h0 := conv_mono (le_refl (convPow (positiveStep S) r)) (Deletion.first_step h p) x
  unfold smeared at h0
  rw [conv_add, conv_atom_right, Pi.add_apply,
    conv_comm (convPow _ r) (fun x => ENNReal.ofReal (z S p) *
      conv (positiveStep S) (positiveTau S p) x),
    conv_scale, conv_comm (conv (positiveStep S) (positiveTau S p)),
    ← conv_assoc] at h0
  exact h0

/-- S09, lines 477–478 and 485. For z ≤ 1 the discarded tail after N
iterations is at most z^N, uniformly in the endpoint and initial walk length. -/
theorem finite_domination (h : Admissible S) (hne : S.Nonempty) (hz : z S p ≤ 1)
    (r N : ℕ) (x : Site d) : conv (convPow (positiveStep S) r) (positiveTau S p) x ≤
      (∑ i ∈ Finset.range N, convPow (positiveStep S) (r + i) x) +
        ENNReal.ofReal (z S p) ^ N := by
  induction N generalizing r with
  | zero => simpa using averaged_le_one h hne p r x
  | succ N ih =>
    refine (iterate_once h p r x).trans ?_
    have hZ := ENNReal.ofReal_le_one.mpr hz
    refine (add_le_add le_rfl (mul_le_mul' le_rfl (ih (r + 1)))).trans ?_
    rw [mul_add, Finset.sum_range_succ', Nat.add_zero, pow_succ']
    have he (i : ℕ) : r + (i + 1) = r + 1 + i := by omega
    rw [show (∑ i ∈ Finset.range N, convPow (positiveStep S) (r + (i + 1)) x) =
        ∑ i ∈ Finset.range N, convPow (positiveStep S) (r + 1 + i) x from
      Finset.sum_congr rfl fun i _ => by rw [he i]]
    rw [← add_assoc, add_comm (convPow _ r x)]
    exact add_le_add (add_le_add (mul_le_of_le_one_left' hZ) le_rfl) le_rfl

/-- Lines 108 and 485. Symmetry identifies the complex step transform with j. -/
theorem real_step (h : Admissible S) (k : Frequency d) :
    (stepSymbol S k : ℂ) = fourier (stepKernel S) k := by
  apply real_fourier
  intro x
  have hi : -x ∈ S ↔ x ∈ S :=
    ⟨fun hx => by simpa using h.symmetric _ hx, h.symmetric _⟩
  by_cases hx : x ∈ S
  · simp [stepKernel, hx, hi.mpr hx]
  · simp [stepKernel, hx, mt hi.mp hx]

/-- Lines 108, 485 and 1022–1023. The n-step kernel has Fourier multiplier jⁿ. -/
theorem power_representation (h : Admissible S) (n : ℕ) :
    Represents (convPow (positiveStep S) n) (fun k => (stepSymbol S k : ℂ) ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact constant_represents
  | succ n ih =>
    have hd : Summable (stepKernel S) := by
      apply summable_of_ne_finset_zero (s := h.finite.toFinset)
      intro y hy
      exact Set.indicator_of_notMem (fun h' => hy (h.finite.mem_toFinset.mpr h')) _
    have hn (y) : 0 ≤ stepKernel S y := by
      by_cases hy : y ∈ S <;> simp [stepKernel, hy]
    rw [convPow, conv_comm]
    simp only [pow_succ']
    have he := ih.convolve hd hn
    simp only [← real_step h] at he
    exact he

/-- Lines 477–478 and 485. Even truncation makes the geometric multiplier
nonnegative and bounded by the walk Green multiplier even for negative j. -/
theorem geometric {j : ℝ} (hj : |j| ≤ 1) (hlt : j < 1) (n : ℕ) :
    |∑ i ∈ Finset.range (2 * n), j ^ i| ≤ (1 - j)⁻¹ := by
  have hp : 0 ≤ j ^ (2 * n) := by rw [pow_mul]; positivity
  have hu := pow_le_one₀ (abs_nonneg _) hj (n := 2 * n)
  rw [← abs_pow, abs_of_nonneg hp] at hu
  have hs : 0 < 1 - j := sub_pos.mpr hlt
  rw [geom_sum_eq hlt.ne, show (j ^ (2 * n) - 1) / (j - 1) =
    (1 - j ^ (2 * n)) / (1 - j) by rw [← neg_sub, ← neg_sub 1 j, neg_div_neg_eq],
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu) hs.le), ← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ hp) hs.le

/-- S09, line 485. Bound every even truncation of D² times the Green series by e₁. -/
theorem partial_two (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S) (hd : 2 < d)
    (n : ℕ) (x : Site d) :
    ∑ i ∈ Finset.range (2 * n), convPow (positiveStep S) (2 + i) x ≤
      ENNReal.ofReal (walkIntegral S 1) := by
  let f := fun (i : ℕ) (k : Frequency d) =>
    (stepSymbol S k : ℂ) ^ (2 + i) * character (-k) x
  have hi (i) : Integrable (f i) (torusMeasure d) := by
    apply Torus.integrable_continuous
    have hc := Torus.step_continuous h.finite
    unfold f character
    fun_prop
  have he (i) : convPow (positiveStep S) (2 + i) x =
      ENNReal.ofReal (∫ k, f i k ∂torusMeasure d).re :=
    (power_representation h _).coeff _
  have hn (i) : 0 ≤ (∫ k, f i k ∂torusMeasure d).re :=
    (power_representation h (2 + i)).nonneg x
  simp only [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i), ← Complex.re_sum,
    ← integral_finsetSum _ (fun i _ => hi i)]
  apply ENNReal.ofReal_le_ofReal
  refine (Complex.re_le_norm _).trans ?_
  apply norm_integral_le_of_norm_le (Torus.walk_integrable h.finite hu (h := 1) hd)
  filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
  have hg := geometric (Symbol.step_abs_le h.finite ⟨_, hu ⟨0, by omega⟩⟩ k)
    (sub_pos.mp (Symbol.gap_pos h.finite hu hk.1 hk.2)) n
  have hc : ‖character (-k) x‖ = 1 := by simp [character, Complex.norm_exp]
  simp only [f, ← Finset.sum_mul, pow_add, ← Finset.mul_sum, ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, hc, mul_one,
    abs_pow, sq_abs, _root_.pow_one]
  exact mul_le_mul_of_nonneg_left hg (sq_nonneg _)

/-- S09, line 485. At z < 1 the even walk sums dominate D²*T in the limit. -/
theorem below_one (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S) (hd : 2 < d)
    (hz : z S p < 1) (x : Site d) :
    conv (convPow (positiveStep S) 2) (positiveTau S p) x ≤ ENNReal.ofReal (walkIntegral S 1) := by
  let C := ENNReal.ofReal (walkIntegral S 1)
  let Z := ENNReal.ofReal (z S p)
  have hZ : Z < 1 := ENNReal.ofReal_lt_one.mpr hz
  have ht : Tendsto (fun n : ℕ => C + Z ^ (2 * n)) atTop (𝓝 C) := by
    have hsq : Z ^ 2 < 1 := by rw [sq]; exact (mul_le_of_le_one_left' hZ.le).trans_lt hZ
    simpa only [pow_mul, add_zero] using (tendsto_const_nhds (x := C)).add
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hsq)
  exact ge_of_tendsto ht (Eventually.of_forall fun n =>
    (finite_domination h ⟨_, hu ⟨0, by omega⟩⟩ hz.le 2 (2 * n) x).trans
      (add_le_add (partial_two h hu hd n x) le_rfl))

/-- S09, line 485. The left limit of the increasing coupling proves the
initial walk comparison at z = 1 without any Fourier bootstrap assumption. -/
theorem at_one (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S) (hd : 2 < d)
    (hz : z S p = 1) (x : Site d) :
    conv (convPow (positiveStep S) 2) (positiveTau S p) x ≤ ENNReal.ofReal (walkIntegral S 1) := by
  have hp : (0 : unitInterval) < p := by
    have h0 : 0 < (p : ℝ) := pos_of_mul_pos_right
      (show 0 < (degree S : ℝ) * p by change 0 < z S p; rw [hz]; exact zero_lt_one) (Nat.cast_nonneg _)
    exact h0
  obtain ⟨q, hm, hq, ht⟩ := exists_seq_strictMono_tendsto' hp
  let D := convPow (positiveStep S) 2
  have hs : Tendsto (fun n => conv D (positiveTau S (q n)) x) atTop
      (𝓝 (conv D (positiveTau S p) x)) := by
    apply Coupling.tsum_tendsto (f := fun n y => D y * positiveTau S (q n) (x - y))
      (g := fun y => D y * positiveTau S p (x - y))
    · exact fun _ _ hn y => mul_le_mul' le_rfl (Diagrams.tau_mono (hm.monotone hn) _)
    intro y
    apply ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal (Coupling.tau_tendsto S hm.monotone ht (x - y)))
    right
    rw [show D y = _ from (power_representation h 2).coeff y]
    exact ENNReal.ofReal_ne_top
  apply le_of_tendsto hs
  refine Eventually.of_forall fun n => below_one h hu hd ?_ x
  rw [← hz]
  exact mul_lt_mul_of_pos_left (show (q n : ℝ) < p from (hq n).2)
    (Symbol.card_pos h.finite ⟨_, hu ⟨0, by omega⟩⟩)

end C710.Walk
