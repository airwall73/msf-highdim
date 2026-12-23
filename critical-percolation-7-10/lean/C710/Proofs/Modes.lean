module

public import C710.Proofs.Endpoints
public import C710.Proofs.Weights
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section


/-! Inversion bounds in §4.3 using the normalized torus measure. -/

noncomputable section
namespace C710.Orbit

open Finset MeasureTheory Symbol Numeric

attribute [local irreducible] sites

abbrev Wave := Frequency 10

/-- N18, lines 691–700 and 740. The orbit-averaged real character c_x. -/
def mode (x : Point) (k : Wave) : ℝ :=
  (∑ y ∈ sites x, Real.cos (phase k y)) / (sites x).card

/-- N18, lines 691–700 and 740. Green density g^n. -/
def density (n : ℕ) (k : Wave) : ℝ := ((1 - stepSymbol nnSteps k)⁻¹) ^ n

/-- N25, line 740. Real inverse coefficient I_{n,t}(x). -/
def coeff (n t : ℕ) (x : Point) : ℝ :=
  ∫ k, density n k * stepSymbol nnSteps k ^ t * Real.cos (phase k x) ∂torusMeasure 10

/-- N25, line 740. L_n(x) in frequency space. -/
def energy (n : ℕ) (x : Point) : ℝ :=
  ∫ k, density n k * mode x k ^ 2 ∂torusMeasure 10

/-- N18 and N25, lines 691–700 and 740. Integral majorized by Q_x(n,t). -/
def cost (n t : ℕ) (x : Point) : ℝ :=
  ∫ k, density n k * (|stepSymbol nnSteps k| ^ t * |mode x k|) ∂torusMeasure 10

theorem nn : Admissible nnSteps := Geometry.ball_admissible _ _ (by decide)

theorem unit_mem (i : Axis) : Pi.single i 1 ∈ nnSteps := by
  simp [nnSteps, ballSteps, l1, Pi.single_apply, apply_ite Int.natAbs]

theorem positive_card {d : ℕ} (x : Site d) : (0 : ℝ) < (sites x).card := by
  exact_mod_cast card_pos.mpr ⟨_, (cancel_site x).1⟩

theorem mode_continuous (x : Point) : Continuous (mode x) := by
  unfold mode phase
  fun_prop

variable {n : ℕ}

/-- N25, line 740. The integrability condition 2n < 10 covers n = 0,…,4
and is preserved under continuous factors on the box. -/
theorem density_mul (hn : 2*n < 10) {f : Wave → ℝ} (hf : Continuous f) :
    Integrable (fun k => density n k * f k) (torusMeasure 10) := by
  have hc : IsCompact (torusBox 10) := isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hd : Integrable (density n) (torusMeasure 10) :=
    Torus.green_integrable nn.finite unit_mem hn
  apply (hd.norm.mul_const C).mono' (hd.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [Torus.almost_everywhere_box 10 (by decide)] with k hk
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC k hk.1) (norm_nonneg _)

/-- N25, line 740. Weighted Cauchy–Schwarz from nonnegativity of the
integral of g^n (r f + h)^2, including zero quadratic coefficient. -/
theorem cauchy (hn : 2*n < 10) {f g : Wave → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ k, density n k * (f k * g k) ∂torusMeasure 10) ≤
      Real.sqrt ((∫ k, density n k * (f k)^2 ∂torusMeasure 10) *
        ∫ k, density n k * (g k)^2 ∂torusMeasure 10) := by
  let E := fun u : Wave → ℝ => ∫ k, density n k * u k ∂torusMeasure 10
  have hq (r : ℝ) : 0 ≤ E (fun k => f k^2) * (r*r) +
      (2 * E (fun k => f k * g k)) * r + E (fun k => g k^2) := by
    have ha := (density_mul hn (hf.pow 2)).mul_const (r*r)
    have hb := ((density_mul hn (hf.mul hg)).const_mul 2).mul_const r
    have hc := density_mul hn (hg.pow 2)
    simp only [Pi.pow_apply, Pi.mul_apply] at ha hb hc
    have hab : Integrable (fun k => density n k * (f k)^2 * (r*r) +
        2 * (density n k * (f k * g k)) * r) (torusMeasure 10) := ha.add hb
    unfold E
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add ha hb, ← integral_add hab hc]
    apply integral_nonneg
    intro k
    have hj := step_abs_le nn.finite ⟨_, unit_mem 0⟩ k
    have hd : 0 ≤ density n k :=
      pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ((le_abs_self _).trans hj))) _
    dsimp only [Pi.zero_apply]
    linarith only [mul_nonneg hd (sq_nonneg (r * f k + g k))]
  have hh := discrim_le_zero hq
  unfold discrim E at hh
  apply Real.le_sqrt_of_sq_le
  linarith

/-- N25, line 740. The uniform Cauchy–Schwarz bound for the majorized integral. -/
theorem cost_le (hn : 2*n < 10) (t : ℕ) (x : Point) :
    cost n t x ≤ Real.sqrt (coeff n (2*t) 0 * energy n x) := by
  have h := cauchy hn ((Torus.step_continuous nn.finite).abs.pow t) (mode_continuous x).abs
  have he (a : ℝ) : (|a|^t)^2 = a^(2*t) := by
    rw [← pow_mul, mul_comm t 2, pow_mul, sq_abs, pow_mul]
  simpa only [coeff, phase, Pi.zero_apply, Int.cast_zero, mul_zero, sum_const_zero, Real.cos_zero,
    mul_one, energy, cost, Pi.pow_apply, he, sq_abs] using h

/-- N25, line 740. The zero mode is one. -/
theorem mode_zero (k : Wave) : mode 0 k = 1 := by
  have hz : sites (0 : Point) = {0} := by
    ext y
    rw [mem_sites, mem_singleton]
    constructor
    · rintro ⟨σ, ε, rfl⟩
      ext i
      simp [signedPerm]
    rintro rfl
    exact ⟨Equiv.refl _, fun _ => false, rfl⟩
  simp [mode, hz, phase]

/-- N25, line 740. At zero, an even power integrates exactly. -/
theorem even_cost (n t : ℕ) : cost n (2*t) 0 = coeff n (2*t) 0 := by
  simp [cost, coeff, mode_zero, phase, pow_mul, sq_abs]

/-- N25, line 740. At zero, odd powers interpolate between adjacent even powers. -/
theorem odd_cost (hn : 2*n < 10) (t : ℕ) :
    cost n (2*t+1) 0 ≤ Real.sqrt (coeff n (2*t) 0 * coeff n (2*(t+1)) 0) := by
  have hc := (Torus.step_continuous nn.finite).abs
  rw [← even_cost, ← even_cost]
  have he (a : ℝ) (i : ℕ) : (a^i)^2 = a^(2*i) := by rw [mul_comm 2 i, pow_mul]
  simpa only [cost, mode_zero, abs_one, mul_one, Pi.pow_apply, he, ← pow_add,
    show t + (t+1) = 2*t+1 by omega] using cauchy hn (hc.pow t) (hc.pow (t+1))

/-- N25, line 740. The orbit of any neighbour fills the step set. -/
theorem sites_neighbour {x : Point} (hx : x ∈ nnSteps) : sites x = nn.finite.toFinset := by
  have hs : sites x ⊆ nn.finite.toFinset := by
    intro y hy
    obtain ⟨σ, ε, rfl⟩ := (mem_sites _ _).mp hy
    exact nn.finite.mem_toFinset.mpr ((nn.invariant σ ε x).mpr hx)
  apply eq_of_subset_of_card_le hs
  have he : (support x).card = 1 := by
    change x ∈ ballSteps 10 1 at hx
    rw [← Returns.step_image] at hx
    obtain ⟨⟨i, b⟩, _, rfl⟩ := hx
    have he : support (Returns.step (i,b)) = {i} := by
      ext j
      by_cases h : j = i
      · cases b <;> simp [support, Returns.step, h]
      rw [support, mem_filter, mem_singleton]
      simp [Returns.step, h]
    simp [he]
  apply le_trans _ (card_lower x)
  rw [he, ← Set.ncard_eq_toFinset_card _ nn.finite]
  change degree (ballSteps 10 1) ≤ _
  rw [degree_eq_count, radius_one_count]
  decide

/-- N25, line 740. At a neighbour c_x is the step symbol j. -/
theorem mode_neighbour {x : Point} (hx : x ∈ nnSteps) (k : Wave) :
    mode x k = stepSymbol nnSteps k := by
  rw [mode, sites_neighbour hx, step_eq nn.finite, ← Set.ncard_eq_toFinset_card _ nn.finite]
  rfl

/-- N25, line 740. The neighbour integral is the origin integral with one extra step. -/
theorem neighbour_cost (n t : ℕ) {x : Point} (hx : x ∈ nnSteps) :
    cost n t x = cost n (t+1) 0 := by
  simp [cost, mode_neighbour hx, mode_zero, pow_succ]

/-- N26, lines 740–744. Opposite orbit points cancel the imaginary parts. -/
theorem sine_sum (x : Point) (k : Wave) :
    ∑ y ∈ sites x, Real.sin (phase k y) = 0 := by
  have hs := orbit_map x (Equiv.refl _) (fun _ => true) (fun y => Real.sin (phase k y))
  simp only [signedPerm, ite_true, Equiv.refl_apply, phase, Int.cast_neg,
    mul_neg, sum_neg_distrib, Real.sin_neg] at hs
  unfold phase
  linarith

/-- N26, lines 740–743. Multiply the orbit mode by a single character. -/
theorem shift_mode (x y : Point) (k : Wave) :
    ∑ z ∈ sites x, Real.cos (phase k (y+z)) =
      Real.cos (phase k y) * ∑ z ∈ sites x, Real.cos (phase k z) := by
  have hp (z : Point) : phase k (y+z) = phase k y + phase k z := by
    simp [phase, mul_add, sum_add_distrib]
  simp only [hp, Real.cos_add, sum_sub_distrib, ← mul_sum, sine_sum, mul_zero, sub_zero]

/-- N26, lines 740–743. Expand the square into a double orbit sum. -/
theorem mode_square (x : Point) (k : Wave) :
    mode x k ^ 2 = (∑ y ∈ sites x, ∑ z ∈ sites x, Real.cos (phase k (y+z))) /
      ((sites x).card : ℝ)^2 := by
  rw [mode, div_pow]
  simp only [shift_mode, ← sum_mul, pow_two]

/-- N26, lines 740–743. Termwise integration followed by symmetry reduces
the square to the mean of the spatial coefficients. -/
theorem energy_mean (hn : 2*n < 10) (h : Shape (coeff n 0)) (x : Point) :
    energy n x = mean (coeff n 0) x := by
  let F := fun (y z : Point) (k : Wave) => density n k * Real.cos (phase k (y+z))
  have hi (y z : Point) : Integrable (F y z) (torusMeasure 10) :=
    density_mul hn (f := fun k => Real.cos (phase k (y+z))) (by unfold phase; fun_prop)
  have hi' (y : Point) : Integrable (fun k => ∑ z ∈ sites x, F y z k) (torusMeasure 10) :=
    integrable_finsetSum _ fun z _ => hi y z
  have he (y : Point) (hy : y ∈ sites x) :
      (∫ k, ∑ z ∈ sites x, F y z k ∂torusMeasure 10) = ∑ z ∈ sites x, coeff n 0 (x+z) := by
    rw [integral_finsetSum _ (fun z _ => hi y z), ← row_eq h hy]
    simp only [coeff, pow_zero, mul_one, F]
  unfold energy
  simp only [mode_square, ← mul_div_assoc, mul_sum]
  rw [integral_div]
  change (∫ k, ∑ y ∈ sites x, ∑ z ∈ sites x, F y z k ∂torusMeasure 10) / _ = _
  rw [integral_finsetSum _ (fun y _ => hi' y), sum_congr rfl he, sum_const, nsmul_eq_mul, mean]
  have hc := (positive_card x).ne'
  field_simp

/-- N28, line 744. Off the axes the Cauchy–Schwarz factor is bounded
uniformly by the two length-two representatives and one return term. -/
theorem energy_off_axis (hn : 2*n < 10) (h : Shape (coeff n 0))
    (x : Point) (hx : 2 ≤ (support x).card) :
    energy n x ≤ (coeff n 0 0 + 179 * second (coeff n 0)) / 180 := by
  rw [energy_mean hn h]
  exact off_axis h x hx

/-- N26, line 744. In particular the energy on an axis is largest at
displacement two among the integer multiples m ≥ 2 of the axis vector. -/
theorem energy_axis (hn : 2*n < 10) (h : Shape (coeff n 0))
    (x : Point) (m : ℕ) (hm : 2 ≤ m) :
    energy n (m • x) ≤ energy n (2 • x) := by
  rw [energy_mean hn h, energy_mean hn h]
  exact along_axis h x m hm

/-- N28, line 744. Orthogonality identifies I_{0,0} with the delta kernel. -/
theorem shape_zero : Shape (coeff 0 0) := by
  have he : coeff 0 0 = fun x => if x = 0 then 1 else 0 := by
    funext x
    simp only [coeff, density, pow_zero, one_mul]
    by_cases hx : x = 0
    · simp [hx, phase]
    have hc : Continuous fun k => character k x := by unfold character; fun_prop
    have h := integral_re (Torus.integrable_continuous hc)
    change (∫ k, (character k x).re ∂torusMeasure 10) = _ at h
    rw [Torus.integral_character hx] at h
    simpa [character, phase, Complex.exp_re, hx] using h
  rw [he]
  exact delta_shape

/-- NB3, lines 838–840. Every nonzero site dominates some unit vector. -/
theorem nonzero_le {I : Point → ℝ} (h : Shape I) {x : Point} (hx : x ≠ 0) :
    I x ≤ I (Pi.single 0 1) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  rw [← h.invariant (Equiv.swap 0 i) (fun _ => false) x]
  apply h.decreasing
  intro j
  by_cases hj : j = 0
  · simp [hj, signedPerm]
    simp at hi
    omega
  simp [hj]

/-- NB3, line 841. Outside the neighbours, every shifted argument of I is nonzero. -/
theorem average_away {I : Point → ℝ} (h : Shape I) {x : Point} (hx : x ∉ nnSteps) :
    Lace.average nnSteps I x ≤ I (Pi.single 0 1) := by
  rw [Lace.average_sum nn.finite]
  have hd := Symbol.card_pos nn.finite ⟨_,unit_mem 0⟩
  apply (inv_mul_le_iff₀ hd).mpr
  rw [degree, Set.ncard_eq_toFinset_card _ nn.finite, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y hy
  apply nonzero_le h
  exact sub_ne_zero.mpr fun he => hx (he.symm ▸ nn.finite.mem_toFinset.mp hy)

/-- NB3, lines 841–842. Averaging the Green coefficients inserts j into the integral. -/
theorem average_coeff (hn : 2*n < 10) (x : Point) :
    Lace.average nnSteps (coeff n 0) x = coeff n 1 x := by
  let e : Point := Pi.single 0 1
  have he : e ∈ nnSteps := unit_mem 0
  have hr : ∑ z ∈ sites e, coeff n 0 (x-z) = ∑ z ∈ sites e, coeff n 0 (x+z) := by
    have hm := orbit_map e (Equiv.refl _) (fun _ => true) (fun z => coeff n 0 (x+z))
    have ht (z : Point) : signedPerm (Equiv.refl _) (fun _ => true) z = -z := rfl
    simpa only [ht, sub_eq_add_neg] using hm
  rw [Lace.average_sum nn.finite, degree, Set.ncard_eq_toFinset_card _ nn.finite,
    ← sites_neighbour he, hr]
  simp only [coeff, pow_zero, mul_one, pow_one]
  have hi (z : Point) : Integrable (fun k => density n k * Real.cos (phase k (x+z)))
      (torusMeasure 10) := density_mul hn (by unfold phase; fun_prop)
  rw [← integral_finsetSum _ (fun z _ => hi z), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  rw [← mul_sum, shift_mode, ← mode_neighbour he, mode]
  ring

/-- NB3, line 842. At every site, in particular a neighbour, J*I₃ = I₃ − I₂. -/
theorem resolvent (x : Point) :
    Lace.average nnSteps (coeff 3 0) x = coeff 3 0 x - coeff 2 0 x := by
  rw [average_coeff (by decide)]
  simp only [coeff, pow_zero, mul_one, pow_one]
  have hi : Continuous fun k => Real.cos (phase k x) := by unfold phase; fun_prop
  rw [← integral_sub (density_mul (n := 3) (by decide) hi)
    (density_mul (n := 2) (by decide) hi)]
  apply integral_congr_ae
  filter_upwards [Torus.almost_everywhere_box 10 (by decide)] with k hk
  have hp := (gap_pos nn.finite unit_mem hk.1 hk.2).ne'
  unfold density
  field_simp
  ring

/-- AUX2, lines 838–842. The continuous-time product representation still
has to supply monotonicity of I₃ and positivity of I₂ at neighbours. -/
structure GreenInput : Prop where
  shape : Shape (coeff 3 0)
  positive : ∀ x ∈ nnSteps, 0 ≤ coeff 2 0 x

/-- NB3, lines 838–842. Combine the nonzero and averaged comparisons. -/
theorem spatial (h : GreenInput) (x : Point) :
    (x ≠ 0 → coeff 3 0 x ≤ coeff 3 0 (Pi.single 0 1)) ∧
      Lace.average nnSteps (coeff 3 0) x ≤ coeff 3 0 (Pi.single 0 1) := by
  refine ⟨fun hx => nonzero_le h.shape hx, ?_⟩
  by_cases hx : x ∈ nnSteps
  · rw [resolvent]
    have hx0 : x ≠ 0 := fun he => nn.nonzero (he ▸ hx)
    exact le_trans (sub_le_self _ (h.positive x hx)) (nonzero_le h.shape hx0)
  exact average_away h.shape hx

end C710.Orbit
