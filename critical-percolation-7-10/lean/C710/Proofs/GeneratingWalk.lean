module

public import C710.Proofs.Taylor

@[expose] public section


/-! The general generating walk in §§2 and 3, including sets without unit steps. -/

noncomputable section
namespace C710.Criterion

open Finset Symbol MeasureTheory Lace

variable {d : ℕ} {S : Set (Site d)}

/-- G19, line 108. A set generating a positive-dimensional lattice contains a step. -/
theorem steps_exist (hd : 0 < d) (h : Admissible S) : S.Nonempty := by
  by_contra he
  have hg := h.generates
  rw [Set.not_nonempty_iff_eq_empty.mp he, AddSubgroup.closure_empty] at hg
  let i : Fin d := ⟨0,hd⟩
  have hz : (Pi.single i 1 : Site d) ∈ (⊥ : AddSubgroup (Site d)) := by rw [hg]; trivial
  have hi : (Pi.single i 1 : Site d) = 0 := hz
  simpa using congrFun hi i

/-- G19, lines 108 and 502. A nonzero step gives strictly positive variance. -/
theorem variance_pos (hd : 0 < d) (h : Admissible S) : 0 < variance S := by
  obtain ⟨x,hx⟩ := steps_exist hd h
  have he : 0 < euclidean x := (norm_pos_iff.mpr (show x ≠ 0 from
    fun hz => h.nonzero (hz ▸ hx))).trans_le (box_le _)
  apply div_pos _ (by exact_mod_cast hd)
  rw [tsum_eq_sum (s := h.finite.toFinset)]
  · apply sum_pos' _ ⟨x,h.finite.mem_toFinset.mpr hx,?_⟩
    · intro y hy
      rw [stepKernel, Set.indicator_of_mem (h.finite.mem_toFinset.mp hy)]
      positivity
    rw [stepKernel, Set.indicator_of_mem hx]
    exact mul_pos (pow_pos he _) (inv_pos.mpr (Symbol.card_pos h.finite ⟨x,hx⟩))
  intro y hy
  rw [stepKernel, Set.indicator_of_notMem (fun hm => hy (h.finite.mem_toFinset.mpr hm)), mul_zero]

/-- G19, lines 108 and 502–503. A cosine loss at a sum is at most
twice the sum of the two losses. -/
theorem loss_add (a b : ℝ) :
    1 - Real.cos (a+b) ≤ 2 * ((1 - Real.cos a) + (1 - Real.cos b)) := by
  rw [Real.cos_add]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b,
    sq_nonneg (Real.cos a + Real.cos b - 2), sq_nonneg (Real.sin a - Real.sin b)]

/-- G19, lines 108 and 502–503. Bound the loss of every lattice character
by the step loss, using only generation as an additive group. -/
theorem generated_loss (h : Admissible S) (x : Site d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 - Real.cos (phase k x) ≤ C * (1 - stepSymbol S k) := by
  have hx : x ∈ AddSubgroup.closure S := h.generates.symm ▸ AddSubgroup.mem_top x
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    have hd := Symbol.card_pos h.finite ⟨_,hy⟩
    refine ⟨_, hd.le, fun k => ?_⟩
    rw [step_eq h.finite, mul_sub, mul_one, mul_div_cancel₀ _ hd.ne']
    have hs := single_le_sum (f := fun z => 1 - Real.cos (phase k z))
      (fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)) (h.finite.mem_toFinset.mpr hy)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
      ← Set.ncard_eq_toFinset_card _ h.finite] at hs
    exact hs
  | zero => exact ⟨0, le_rfl, fun k => by simp [phase]⟩
  | add y z _ _ hy hz =>
    obtain ⟨C,hC,hc⟩ := hy
    obtain ⟨D,hD,hd⟩ := hz
    refine ⟨2*(C+D), by positivity, fun k => ?_⟩
    rw [show phase k (y+z) = phase k y + phase k z by simp [phase, mul_add, sum_add_distrib],
      mul_assoc, add_mul]
    exact (loss_add _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (hc k) (hd k)) (by norm_num))
  | neg y _ hy =>
    obtain ⟨C,hC,hc⟩ := hy
    exact ⟨C,hC,fun k => by simpa [phase, sum_neg_distrib] using hc k⟩

/-- G19, lines 108 and 502–503. Control the full squared Euclidean
frequency, and hence the sup norm, uniformly on the closed box. -/
theorem generated_gap (hd : 0 < d) (h : Admissible S) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ torusBox d,
      frequencyNorm k ^ 2 ≤ C * (1 - stepSymbol S k) := by
  choose K hK hL using fun i : Fin d => generated_loss h (Pi.single i 1)
  have hm : 0 ≤ ∑ i, K i := sum_nonneg fun _ _ => hK _
  refine ⟨Real.pi ^ 2 * (1 + ∑ i, K i), by positivity, fun k hk => ?_⟩
  have hj := sub_nonneg.mpr (le_trans (le_abs_self _) (step_abs_le h.finite (steps_exist hd h) k))
  have hh (i : Fin d) : k i ^ 2 ≤ Real.pi ^ 2 * (K i * (1 - stepSymbol S k)) := by
    have hi := hL i k
    rw [phase_unit] at hi
    have hq := Torus.quadratic_cos (abs_le.mpr ⟨hk.1 i,hk.2 i⟩)
    have he : (|k i| / Real.pi)^2 ≤ K i * (1-stepSymbol S k) := by
      linarith [sq_nonneg (|k i| / Real.pi)]
    rw [div_pow, sq_abs, div_le_iff₀ (by positivity), mul_comm] at he
    exact he
  rw [frequencyNorm, Real.sq_sqrt (by positivity), mul_assoc, add_mul, one_mul]
  refine (sum_le_sum (fun i _ => hh i)).trans ?_
  rw [← mul_sum, ← sum_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hj) (sq_nonneg _)

/-- G19, lines 108 and 391–392. The general reference walk has the
required variance, strict gap and integrable Green multiplier. -/
theorem walk_input (hd : 7 ≤ d) (h : Admissible S) : WalkInput S := by
  have hd' : 0 < d := by omega
  obtain ⟨C,hC,hg⟩ := generated_gap hd' h
  have hb (k) (hk : k ∈ torusBox d) (hn : k ≠ 0) : 0 < 1 - stepSymbol S k :=
    pos_of_mul_pos_right ((pow_pos (frequency_pos hn) 2).trans_le (hg k hk)) hC.le
  refine ⟨variance_pos hd' h, steps_exist hd' h, ?_, ?_⟩
  · exact (Torus.almost_everywhere_box d hd').mono fun k hk => sub_pos.mp (hb k hk.1 hk.2)
  have hm := (Torus.step_continuous h.finite).measurable
  refine ((Torus.inverse_power_integrable (h := 1) (d := d) (by omega)).const_mul C).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [Torus.almost_everywhere_box d hd'] with k hk
  have hp := hb k hk.1 hk.2
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ hp (pow_pos (norm_pos_iff.mpr hk.2) _), one_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (Marked.norm_le k) 2).trans (hg k hk.1)

open Filter Topology Asymptotics

/-- G19, lines 108 and 502–503. For the reference walk the leading
coefficient of 1−j is half the per-coordinate variance. -/
theorem walk_taylor (hd : 0 < d) (h : Admissible S) :
    IsLittleO (𝓝 0) (fun k => 1 - stepSymbol S k - variance S / 2 * frequencyNorm k ^ 2)
      (fun k : Frequency d => frequencyNorm k ^ 2) := by
  let a := fun x => -stepKernel S x
  let F := numerator a
  have hD (y) (hy : y ∉ h.finite.toFinset) : a y = 0 := by
    simp [a,stepKernel, show y ∉ S from fun h' => hy (h.finite.mem_toFinset.mpr h')]
  have hs : Summable a := summable_of_ne_finset_zero (s := h.finite.toFinset) hD
  have hm : Moment F (9/4) 1 := numerator_moment (moment_one.mpr
    (summable_of_ne_finset_zero (s := h.finite.toFinset) fun y hy => by simp [hD y hy]))
  have hi : Isotropic F := by
    intro σ ε x
    change numerator a (move σ ε x) = numerator a x
    have he : stepKernel S (move σ ε x) = stepKernel S x := congrFun (step_move h σ ε) x
    simp only [numerator, a, map_eq_zero_iff _ (move σ ε).injective, he]
  have he (k) : fourier F k = 1 - fourier (stepKernel S) k := by
    rw [numerator_eq hs, sub_eq_add_neg]
    simp [a, fourier, ← tsum_neg]
  have hz : fourier F 0 = 0 := by
    rw [he, ← Walk.real_step h]
    have hp := Symbol.card_pos h.finite (steps_exist hd h)
    simp [step_eq h.finite, phase, degree, ← Set.ncard_eq_toFinset_card _ h.finite,
      show (S.ncard : ℝ) ≠ 0 from hp.ne']
  have ht : (∑' x, F x * euclidean x ^ 2) / d = -variance S := by
    have ha (x : Site d) : F x * euclidean x ^ 2 = -(euclidean x ^ 2 * stepKernel S x) := by
      by_cases hx : x = 0
      · simp [hx, euclidean]
      simp [F, numerator, hx, a, mul_comm]
    simp_rw [ha, tsum_neg, neg_div, variance]
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [(defect_limit hm).eventually (gt_mem_nhds hε)] with k hk
  have hb := (remainder_bound (numerator_sum hs) hm hi hz k).trans
    (mul_le_mul_of_nonneg_right hk.le (sq_nonneg _))
  rw [he, ht, Complex.sub_re, Complex.one_re] at hb
  rw [Real.norm_eq_abs (frequencyNorm k ^ 2), abs_of_nonneg (sq_nonneg _)]
  unfold stepSymbol
  convert hb using 2
  ring

end C710.Criterion
