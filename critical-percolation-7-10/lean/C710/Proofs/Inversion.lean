module

public import C710.Proofs.Rotations
public import C710.Proofs.Torus
public import C710.Proofs.Main

@[expose] public section


/-! Fourier inversion for the positive convolutions of §3. -/

noncomputable section
namespace C710.Inversion

open MeasureTheory Torus Numeric
open scoped ENNReal ComplexConjugate

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

theorem character_norm (k : Frequency d) (x : Site d) : ‖character k x‖ = 1 := by
  simp [character, Complex.norm_exp]

theorem shift (k : Frequency d) (x y : Site d) :
    character (-k) (x - y) = character k y * character (-k) x := by
  unfold character
  rw [← Complex.exp_add]
  simp only [Pi.neg_apply, Pi.sub_apply, Int.cast_sub, neg_mul, mul_sub,
    Finset.sum_neg_distrib, Finset.sum_sub_distrib, Complex.ofReal_neg, Complex.ofReal_sub]
  congr 1
  ring

/-- Line 108. A summable kernel has continuous Fourier transform. -/
theorem continuous_fourier {a : Site d → ℝ} (ha : Summable a) : Continuous (fourier a) := by
  apply continuous_tsum (u := fun x => ‖a x‖) _ ha.norm
  · intro x k
    simp [character_norm]
  · intro x
    unfold character
    fun_prop

/-- Line 108. An even real kernel has real transform. -/
theorem real_fourier {a : Site d → ℝ} (ha : ∀ x, a (-x) = a x) (k : Frequency d) :
    ((fourier a k).re : ℂ) = fourier a k := by
  apply Complex.conj_eq_iff_re.mp
  unfold fourier
  rw [Complex.conj_tsum, ← (Equiv.neg (Site d)).tsum_eq
    (fun x => (a x : ℂ) * character k x)]
  apply tsum_congr
  intro x
  change conj ((a x : ℂ) * character k x) = (a (-x) : ℂ) * character k (-x)
  simp [ha, character, ← Complex.exp_conj, Finset.sum_neg_distrib]

/-- Line 520. Fourier inversion represents the given positive kernel by the
real parts of the inverse coefficients. Their nonnegativity is retained. -/
structure Represents (f : PositiveKernel d) (u : Frequency d → ℂ) : Prop where
  continuous : Continuous u
  nonneg : ∀ x, 0 ≤ (inverseCoeff u x).re
  coeff : ∀ x, f x = ENNReal.ofReal (inverseCoeff u x).re

/-- Lines 108 and 520. The constant multiplier represents the unit mass. -/
theorem constant_represents : Represents (Spread.atom d) (fun _ => 1) := by
  have he (x : Site d) : inverseCoeff (fun _ => 1) x = if x = 0 then 1 else 0 := by
    by_cases hx : x = 0
    · subst x
      simp [inverseCoeff, character, integral_const, probReal_univ]
    have h (k : Frequency d) : character (-k) x = character k (-x) := by
      simp [character]
    simp only [inverseCoeff, one_mul, h, integral_character (neg_ne_zero.mpr hx), ite_eq_right hx]
  exact ⟨continuous_const, fun x => by rw [he]; split <;> simp,
    fun x => by rw [he]; unfold Spread.atom; split <;> simp⟩

theorem coeff_sum {u : Frequency d → ℂ} (hu : Continuous u)
    {a : Site d → ℝ} (ha : Summable a) (x : Site d) :
    HasSum (fun y => a y * (inverseCoeff u (x - y)).re)
      (inverseCoeff (fun k => fourier a k * u k) x).re := by
  let A := fun (y : Site d) (k : Frequency d) =>
    (a y : ℂ) * (u k * character (-k) (x - y))
  have hi (y) : Integrable (A y) (torusMeasure d) :=
    integrable_continuous (by unfold A character; fun_prop)
  have hsum : Summable fun y => ∫ k, ‖A y k‖ ∂torusMeasure d := by
    simp only [A, norm_mul, character_norm, mul_one, Complex.norm_real, integral_const_mul]
    exact ha.norm.mul_right _
  have hs := hasSum_integral_of_summable_integral_norm hi hsum
  have he (k : Frequency d) :
      (∑' y, A y k) = fourier a k * u k * character (-k) x := by
    rw [fourier, ← tsum_mul_right, ← tsum_mul_right]
    exact tsum_congr fun y => by dsimp only [A]; rw [shift]; ring
  simp only [he] at hs
  have hr := Complex.hasSum_re hs
  simpa only [A, integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, inverseCoeff] using hr

/-- S16, line 520. Multiplication by the Fourier series of a nonnegative
summable line implements exactly one extended nonnegative convolution. -/
theorem Represents.convolve {u : Frequency d → ℂ} {f : PositiveKernel d}
    (hr : Represents f u) {a : Site d → ℝ} (ha : Summable a) (hp : ∀ x, 0 ≤ a x) :
    Represents (conv (fun y => ENNReal.ofReal (a y)) f) (fun k => fourier a k * u k) := by
  have hn (x y : Site d) := mul_nonneg (hp y) (hr.nonneg (x - y))
  refine ⟨(continuous_fourier ha).mul hr.continuous, fun x => ?_, fun x => ?_⟩
  · rw [← (coeff_sum hr.continuous ha x).tsum_eq]
    exact tsum_nonneg (hn x)
  · have h := coeff_sum hr.continuous ha x
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (hn x) h.summable]
    exact tsum_congr fun y => by rw [hr.coeff, ENNReal.ofReal_mul (hp y)]

/-- S16, line 520. D²*Tⁿ has multiplier D̂² T̂ⁿ. -/
theorem represents_walk (h : Admissible S) (hs : Summable (tau S p)) (n : ℕ) :
    Represents (conv (conv (positiveStep S) (positiveStep S)) (convPow (positiveTau S p) n))
      (fun k => fourier (stepKernel S) k ^ 2 * fourier (tau S p) k ^ n) := by
  have hi (m : ℕ) : Represents (convPow (positiveTau S p) m)
      (fun k => fourier (tau S p) k ^ m) := by
    induction m with
    | zero => simp only [pow_zero]; exact constant_represents
    | succ m ih =>
      simp only [convPow, pow_succ']
      rw [Diagrams.conv_comm]
      exact ih.convolve hs fun _ => measureReal_nonneg
  have hd : Summable (stepKernel S) := by
    apply summable_of_ne_finset_zero (s := h.finite.toFinset)
    intro y hy
    exact Set.indicator_of_notMem (fun h' => hy (h.finite.mem_toFinset.mpr h')) _
  have hn (y) : 0 ≤ stepKernel S y := by
    by_cases hy : y ∈ S <;> simp [stepKernel, hy]
  rw [Diagrams.conv_assoc]
  simp only [sq, mul_assoc]
  exact ((hi n).convolve hd hn).convolve hd hn

theorem norm_step (h : Admissible S) (k : Frequency d) :
    ‖fourier (stepKernel S) k‖ = |stepSymbol S k| := by
  have he (x) : stepKernel S (-x) = stepKernel S x := by
    have hi : -x ∈ S ↔ x ∈ S :=
      ⟨fun hx => by simpa using h.symmetric _ hx, h.symmetric _⟩
    by_cases hx : x ∈ S
    · simp [stepKernel, hx, hi.mpr hx]
    · simp [stepKernel, hx, mt hi.mp hx]
  unfold stepSymbol
  exact (congrArg norm (real_fourier he k)).symm.trans (Complex.norm_real _)

/-- Lines 108 and 520. Reflection makes the percolation multiplier real. -/
theorem real_tau (h : Admissible S) (p : unitInterval) (k : Frequency d) :
    ((fourier (tau S p) k).re : ℂ) = fourier (tau S p) k := by
  apply real_fourier
  intro x
  have hneg (y : Site d) : -y ∈ S ↔ y ∈ S :=
    ⟨fun hy => by simpa using h.symmetric _ hy, h.symmetric _⟩
  have he : positiveTau S p (-x) = positiveTau S p x :=
    Rotations.tau_invariant h p (AddEquiv.neg _) hneg x
  have hp (y) : 0 ≤ tau S p y := measureReal_nonneg
  simpa only [positiveTau, ENNReal.toReal_ofReal (hp _)] using congrArg ENNReal.toReal he

/-- S13, line 506. Pointwise bootstrap conclusion on the punctured box.
The bootstrap itself and the subcritical summability from LEXP are inputs. -/
def FourierCeiling (S : Set (Site d)) (p : unitInterval) (K : ℝ) : Prop :=
  ∀ k ∈ torusBox d, k ≠ 0 →
    0 ≤ (fourier (tau S p) k).re ∧
      (fourier (tau S p) k).re ≤ K * (1 - stepSymbol S k)⁻¹

/-- S16, lines 513–520. Fourier inversion gives the D²*Tⁿ estimate whenever
2n < d. The integral majorant is exactly Kⁿ e_n. -/
theorem two_step_bound {n : ℕ} (hd : 2 * n < d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (hs : Summable (tau S p))
    {K : ℝ} (hK : FourierCeiling S p K) (x : Site d) :
    conv (conv (positiveStep S) (positiveStep S)) (convPow (positiveTau S p) n) x ≤
      ENNReal.ofReal (K ^ n * walkIntegral S n) := by
  rw [(represents_walk h hs n).coeff]
  apply ENNReal.ofReal_le_ofReal
  refine (Complex.re_le_norm _).trans ?_
  unfold inverseCoeff walkIntegral
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((walk_integrable h.finite hu hd).const_mul _)
  filter_upwards [almost_everywhere_box d (by omega)] with k hk
  obtain ⟨hpos, hle⟩ := hK k hk.1 hk.2
  have ht : ‖fourier (tau S p) k‖ = (fourier (tau S p) k).re := by
    exact (congrArg norm (real_tau h p k)).symm.trans
      ((Complex.norm_real _).trans (abs_of_nonneg hpos))
  rw [norm_mul, character_norm, mul_one, norm_mul, norm_pow, norm_pow, ht,
    norm_step h, sq_abs]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hle n) (sq_nonneg _)).trans
    (le_of_eq (by rw [mul_pow]; ring))

/-- S16, lines 513–520. Together the probabilistic first step and Fourier
inversion supply every comparison used by S17 for d ≥ 7. -/
theorem comparison (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hs : Summable (tau S p)) (hK : FourierCeiling S p (109 / 100)) :
    Spread.Comparison S p :=
  ⟨Deletion.first_step h p, fun _ _ _ => two_step_bound (by omega) h hu hs hK⟩

/-- SB, lines 506–520. Reduce the spread-out inputs to S13 and the subcritical
summability supplied by LEXP. -/
theorem spread_input (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hs : ∀ p, z S p < zc S → Summable (tau S p))
    (hS13 : ∀ p, 1 ≤ z S p → z S p < zc S →
      z S p < 101 / 100 ∧ FourierCeiling S p (109 / 100)) : Main.SpreadInput S := by
  intro p hl hr
  obtain ⟨hz, hK⟩ := hS13 p hl hr
  exact ⟨hz.le, comparison hd h hu (hs p hr) hK⟩

/-- LEXP and S13, lines 502–506. These are the subcritical inputs used in
the block estimate, independent of the integral enclosures. -/
def Subcritical (S : Set (Site d)) : Prop :=
  (∀ p, z S p < zc S → Summable (tau S p)) ∧
  ∀ p, 1 ≤ z S p → z S p < zc S →
    z S p < 101 / 100 ∧ FourierCeiling S p (109 / 100)

/-- SB, lines 513–520. The three balls and all cubes now require only LEXP,
S13 and the walk estimates, with S16 proved for the actual convolution. -/
theorem all_blocks (hw : Comparison.WalkEstimates) (hs : Main.AllSpread Subcritical) :
    Main.AllSpread Main.BlockInput := by
  apply Main.spread_blocks hw
  obtain ⟨h7, h8, h9, hc⟩ := hs
  have ball (d R : ℕ) (hd : 7 ≤ d) (hr : 0 < R) (hb : Subcritical (ballSteps d R)) :
      Main.SpreadInput (ballSteps d R) := by
    refine spread_input hd (Geometry.ball_admissible d R hr) ?_ hb.1 hb.2
    intro i
    simpa [ballSteps, l1, Pi.single_apply, apply_ite Int.natAbs] using (show 1 ≤ R from hr)
  refine ⟨ball _ _ (by decide) (by decide) h7, ball _ _ (by decide) (by decide) h8,
    ball _ _ (by decide) (by decide) h9, ?_⟩
  intro d hd
  refine spread_input hd (Geometry.cube_admissible d) ?_ (hc d hd).1 (hc d hd).2
  intro i
  refine ⟨?_, fun j => ?_⟩
  · exact fun he => by simpa using congrFun he i
  · by_cases hj : j = i <;> simp [hj]

end C710.Inversion
