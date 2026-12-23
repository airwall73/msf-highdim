module

public import C710.Proofs.IntegralRecursion
public import C710.Proofs.StartingPoint
public import C710.Proofs.CubeStep

@[expose] public section


/-! Spatial substitutions and rotations before applying the Fourier bounds in Appendix C. -/

noncomputable section
namespace C710.Prefixes

open Finset Diagrams Spread Orbit Numeric
open scoped ENNReal

attribute [local irreducible] Orbit.sites

/-- C00 and N16, lines 652 and 1049. The spatial diagram V_{n,l}. -/
def V (p : unitInterval) (n l : ℕ) :=
  conv (convPow (positiveStep nnSteps) l) (convPow (positiveTau nnSteps p) n)

/-- C01, lines 1051–1054. Substitute bounds in a nonnegative sum of
products. The allowed set for each endpoint can be a singleton, the
punctured lattice or the entire lattice, including fixed shifts. -/
theorem substitute {α β : Type*} (p : unitInterval) (t : Finset β) (n l : β → ℕ)
    (A : β → Set Point) (x : α → β → Point) (w : α → ℝ≥0∞) (B : β → ℝ≥0∞)
    (hx : ∀ a, w a ≠ 0 → ∀ b ∈ t, x a b ∈ A b)
    (hb : ∀ b ∈ t, ∀ y ∈ A b, V p (n b) (l b) y ≤ B b) :
    (∑' a, w a * ∏ b ∈ t, V p (n b) (l b) (x a b)) ≤
      ∑' a, w a * ∏ b ∈ t, B b := by
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases ha : w a = 0
  · simp [ha]
  exact mul_le_mul_right (prod_le_prod (fun b h => hb b h _ (hx a ha b h))) _

/-- C04–C05, lines 1069–1076. Signed coordinate permutations are additive
automorphisms, so they preserve the actual percolation two-point function. -/
def move (σ : Equiv.Perm Axis) (ε : Axis → Bool) : Point ≃+ Point where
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

/-- C04–C05, lines 1069–1076. Convolution powers retain every signed symmetry. -/
theorem invariant_power (a : Point ≃+ Point) {F : PositiveKernel 10}
    (h : ∀ x, F (a x) = F x) (n : ℕ) : ∀ x, convPow F n (a x) = convPow F n x := by
  induction n with
  | zero => intro x; simp [convPow, map_eq_zero_iff _ a.injective]
  | succ n ih => exact Rotations.conv_invariant a ih h

theorem step_move (σ : Equiv.Perm Axis) (ε : Axis → Bool) (x : Point) :
    positiveStep nnSteps (move σ ε x) = positiveStep nnSteps x := by
  have h : move σ ε x ∈ nnSteps ↔ x ∈ nnSteps := nn.invariant σ ε x
  by_cases hx : x ∈ nnSteps
  · simp [positiveStep, stepKernel, hx, h.mpr hx]
  simp [positiveStep, stepKernel, hx, mt h.mp hx]

/-- C04–C05, lines 1069–1076. Both the step powers and V are constant
on each signed coordinate orbit. -/
theorem invariant (p : unitInterval) (n l : ℕ) {x y : Point} (hy : y ∈ sites x) :
    convPow (positiveStep nnSteps) l y = convPow (positiveStep nnSteps) l x ∧
    V p n l y = V p n l x := by
  obtain ⟨σ, ε, rfl⟩ := (mem_sites _ _).mp hy
  have h := invariant_power (move σ ε) (step_move σ ε) l
  have ht := Rotations.tau_invariant nn p (move σ ε) (nn.invariant σ ε)
  exact ⟨h x, Rotations.conv_invariant _ h (invariant_power _ ht n) x⟩

/-- C04, line 1070. A further step amounts to one more convolution by J. -/
theorem next (p : unitInterval) (n l : ℕ) :
    V p n (l+1) = conv (positiveStep nnSteps) (V p n l) := by
  rw [V, convPow, conv_comm (convPow _ l), conv_assoc]
  rfl

/-- C04, lines 1069–1070. Rotation changes the odd neighbour prefix
into the even return prefix for every parameter. -/
theorem neighbour (p : unitInterval) (n l : ℕ) {x : Point} (hx : x ∈ nnSteps) :
    V p n l x = V p n (l+1) 0 := by
  rw [next, conv]
  have he (y : Point) : positiveStep nnSteps y * V p n l (0-y) =
      positiveStep nnSteps y * V p n l x := by
    by_cases hy : y ∈ nnSteps
    · have hm : -y ∈ sites x := by
        rw [sites_neighbour hx, nn.finite.mem_toFinset]
        exact nn.symmetric _ hy
      rw [zero_sub, (invariant p n l hm).2]
    simp [positiveStep, stepKernel, hy]
  rw [tsum_congr he, ENNReal.tsum_mul_right, Walk.step_mass nn.finite ⟨_, hx⟩, one_mul]

/-- C05, line 1074. The site e₁+e₂ can be reached in both step orders. -/
def pair : Point := Pi.single 0 1 + Pi.single 1 1

/-- C05, lines 1073–1075. Count the two orders of the distinct axis steps. -/
theorem two_orders : (1 : ℝ≥0∞)/200 ≤ convPow (positiveStep nnSteps) 2 pair := by
  let a : Point := Pi.single 0 1
  let b : Point := Pi.single 1 1
  have hab : a ≠ b := by
    intro h
    have := congrFun h 0
    norm_num [a,b] at this
  rw [Spread.pow_two, conv]
  refine le_trans ?_ (ENNReal.sum_le_tsum ({a,b} : Finset Point))
  have he (y : Point) (hy : y ∈ nnSteps) : positiveStep nnSteps y = ENNReal.ofReal (20 : ℝ)⁻¹ := by
    have hd : degree nnSteps = 20 := by rw [nnSteps, degree_eq_count, radius_one_count]
    simp [positiveStep, stepKernel, hy, hd]
  rw [sum_pair hab, show pair-a = b from add_sub_cancel_left _ _,
    show pair-b = a from add_sub_cancel_right _ _, he a (unit_mem 0), he b (unit_mem 1)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_mul]

/-- C05, lines 1073–1075. The 180 orbit points contribute at least 9/10
of the two-step average. This argument works even for divergent diagrams. -/
theorem pair_bound (p : unitInterval) (n l : ℕ) :
    V p n l pair ≤ (10/9 : ℝ≥0∞) * V p n (l+2) 0 := by
  have hsup : 2 ≤ (support pair).card := by
    apply one_lt_card.mpr
    exact ⟨0, mem_filter.mpr ⟨mem_univ _, by simp [pair]⟩,
      1, mem_filter.mpr ⟨mem_univ _, by simp [pair]⟩, by decide⟩
  have hc : (180 : ℝ≥0∞) ≤ (sites pair).card := by exact_mod_cast at_least_180 _ hsup
  have ht : V p n (l+2) 0 = conv (convPow (positiveStep nnSteps) 2) (V p n l) 0 := by
    rw [next, next, Spread.pow_two, conv_assoc]
  have hw : 180 * ((1/200 : ℝ≥0∞) * V p n l pair) ≤ V p n (l+2) 0 := by
    rw [ht, conv]
    refine (mul_le_mul_left hc _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ (ENNReal.sum_le_tsum (sites pair))
    apply sum_le_sum
    intro y hy
    have hny := (invariant p n l (cancel_site y).1).2
    rw [zero_sub, hny, (invariant p n l hy).2, (invariant p n 2 hy).1]
    exact mul_le_mul_left two_orders _
  refine le_trans ?_ (mul_le_mul_right hw (10/9 : ℝ≥0∞))
  rw [← mul_assoc, ← mul_assoc]
  have hb : (1 : ℝ≥0∞) ≤ 10/9*180*(1/200) := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul]
  convert mul_le_mul_left hb (V p n l pair) using 1
  rw [one_mul]

open MeasureTheory Symbol StartingPoint

/-- N09, line 554. The injection still has to give the spatial walk
majorant at p₂. Its constant is ρ = 18/19 in Appendix C. -/
def Initial : Prop :=
  ∀ x, positiveTau nnSteps start x ≤ ENNReal.ofReal alpha * walkGreen x

/-- C04, lines 1069–1073. Convolution of two walk powers adds their lengths. -/
theorem add_steps (J : PositiveKernel 10) (r t : ℕ) :
    conv (convPow J r) (convPow J t) = convPow J (r+t) := by
  induction t with
  | zero => exact conv_atom_right _
  | succ t ih =>
    change conv (convPow J r) (conv (convPow J t) J) = conv (convPow J (r+t)) J
    rw [← conv_assoc, ih]

/-- C04–C05, lines 1069–1076. I_{1,2l}(0) is the nonnegative integral
used for the even prefix at every endpoint. -/
theorem return_integral (l : ℕ) :
    coeff 1 (2*l) 0 = ∫ k, stepSymbol nnSteps k ^ (2*l) *
      (1-stepSymbol nnSteps k)⁻¹ ∂torusMeasure 10 := by
  simp [coeff, phase, density, mul_comm]

theorem return_integrable (l : ℕ) :
    Integrable (fun k => stepSymbol nnSteps k ^ (2*l) *
      (1-stepSymbol nnSteps k)⁻¹) (torusMeasure 10) := by
  simpa [phase, density, mul_comm] using
    coeff_integrable (n := 1) (by decide) (2*l) 0

/-- C04–C05, lines 1069–1076. An even prefix followed by an even
truncation of the walk Green series is bounded by the even return integral. -/
theorem initial_partial (l n : ℕ) (x : Point) :
    ∑ i ∈ range (2*n), convPow (positiveStep nnSteps) (2*l+i) x ≤
      ENNReal.ofReal (coeff 1 (2*l) 0) := by
  let F := fun (i : ℕ) (k : Wave) =>
    (stepSymbol nnSteps k : ℂ) ^ (2*l+i) * character (-k) x
  have hi (i) : Integrable (F i) (torusMeasure 10) := by
    have hc := Torus.step_continuous nn.finite
    apply Torus.integrable_continuous
    unfold F character
    fun_prop
  have he (i) : convPow (positiveStep nnSteps) (2*l+i) x =
      ENNReal.ofReal (∫ k, F i k ∂torusMeasure 10).re := (Walk.power_representation nn _).coeff _
  have hn (i) : 0 ≤ (∫ k, F i k ∂torusMeasure 10).re :=
    (Walk.power_representation nn (2*l+i)).nonneg x
  simp only [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i), ← Complex.re_sum,
    ← integral_finsetSum _ (fun i _ => hi i), return_integral]
  apply ENNReal.ofReal_le_ofReal
  refine (Complex.re_le_norm _).trans ?_
  apply norm_integral_le_of_norm_le (return_integrable l)
  filter_upwards [Torus.almost_everywhere_box 10 (by decide)] with k hk
  have hg := Walk.geometric (step_abs_le nn.finite ⟨_,unit_mem 0⟩ k)
    (sub_pos.mp (gap_pos nn.finite unit_mem hk.1 hk.2)) n
  have hc : ‖character (-k) x‖ = 1 := by simp [character, Complex.norm_exp]
  simp only [F, ← sum_mul, pow_add, ← mul_sum, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, hc, mul_one, abs_pow, pow_mul, sq_abs]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

/-- C04–C05, lines 1069–1076. Apply N09 spatially before taking the
absolute estimate. No Fourier comparison of τ at p₂ is required. -/
theorem initial_even (h : Initial) (l : ℕ) (x : Point) :
    V start 1 (2*l) x ≤ ENNReal.ofReal (alpha * coeff 1 (2*l) 0) := by
  let J := positiveStep nnSteps
  have ht : conv (convPow J (2*l)) walkGreen x =
      ∑' i, convPow J (2*l+i) x := by
    simp only [conv, walkGreen, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun i => congrFun (add_steps J (2*l) i) x
  have hu : conv (convPow J (2*l)) walkGreen x ≤ ENNReal.ofReal (coeff 1 (2*l) 0) := by
    rw [ht]
    have hn : Filter.Tendsto (fun n : ℕ => 2*n) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun n => by dsimp; omega) Filter.tendsto_id
    exact le_of_tendsto ((ENNReal.tendsto_nat_tsum _).comp hn)
      (Filter.Eventually.of_forall fun n => initial_partial l n x)
  rw [V, Spread.pow_one, ENNReal.ofReal_mul (by norm_num [alpha])]
  refine (conv_mono (le_refl (convPow J (2*l))) h x).trans ?_
  rw [conv_comm, conv_scale, conv_comm walkGreen]
  exact mul_le_mul_right hu _

/-- C04–C05, lines 1069–1076. At continuation points the L bound on
|(1−j)τ̂| and subcritical summability give the same even-prefix comparison. -/
theorem later_even {L : ℝ} {p : unitInterval} (h : CubeStep.Regular nnSteps p L)
    (l : ℕ) (x : Point) : V p 1 (2*l) x ≤ ENNReal.ofReal (L * coeff 1 (2*l) 0) := by
  have hr := (Walk.power_representation nn (2*l)).convolve h.summable
    (fun _ => measureReal_nonneg)
  rw [V, Spread.pow_one, conv_comm]
  change conv (fun y => ENNReal.ofReal (tau nnSteps p y)) _ x ≤ _
  rw [hr.coeff, return_integral]
  apply ENNReal.ofReal_le_ofReal
  refine (Complex.re_le_norm _).trans ?_
  unfold inverseCoeff
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((return_integrable l).const_mul _)
  filter_upwards [Torus.almost_everywhere_box 10 (by decide)] with k hk
  have hg := gap_pos nn.finite unit_mem hk.1 hk.2
  have hb := h.g₂ k hk.1 hk.2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg, mul_comm] at hb
  have hτ := (le_div_iff₀ hg).mpr hb
  have hc : ‖character (-k) x‖ = 1 := by simp [character, Complex.norm_exp]
  rw [norm_mul, hc, mul_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    pow_mul, sq_abs, pow_mul]
  refine (mul_le_mul_of_nonneg_right hτ (by positivity)).trans (le_of_eq ?_)
  ring

/-- C04, lines 1069–1073. Both neighbour bounds at the printed length. -/
theorem eleven (h : Initial) {L : ℝ} {p : unitInterval} (hr : CubeStep.Regular nnSteps p L) :
    V start 1 11 (Pi.single 0 1) ≤ ENNReal.ofReal (alpha * coeff 1 12 0) ∧
    V p 1 11 (Pi.single 0 1) ≤ ENNReal.ofReal (L * coeff 1 12 0) := by
  rw [neighbour start 1 11 (unit_mem 0), neighbour p 1 11 (unit_mem 0)]
  exact ⟨initial_even h 6 _, later_even hr 6 _⟩

/-- C05, lines 1073–1076. Both endpoint classes for the even prefix. -/
theorem twelve {L : ℝ} {p : unitInterval} (hr : CubeStep.Regular nnSteps p L) :
    V p 1 12 pair ≤ (10/9 : ℝ≥0∞) * V p 1 14 0 ∧
    V p 1 12 (Pi.single 0 2) ≤ ENNReal.ofReal (L * coeff 1 12 0) :=
  ⟨pair_bound p 1 12, later_even hr 6 _⟩

end C710.Prefixes
