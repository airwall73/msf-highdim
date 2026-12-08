import MSF10.FourierTheorems
import MSF10.PivotalIdentity

/-! Continuation estimates for the weighted diagrams in §4. -/

noncomputable section

namespace MSF10

set_option maxRecDepth 4096
attribute [local irreducible] signedOrbit

open Filter MeasureTheory Set
open MSF.Highdim (spreadAdj spreadPc)
open WP2 (Site)
open scoped Classical ENNReal Topology

open private character_norm character_continuous
  fourier_summable fourier_of_even stepSymbol_eq stepSymbol_le_one abs_stepSymbol_le_one
  stepSymbol_continuous abs_stepSymbol_ae_lt_one ae_mem_torus_punctured
  J_nonneg J_summable J_neg conv_nonneg summable_conv summable_conv_term conv_comm conv_assoc
  conv_delta_left conv_invariant cpow_invariant cpow_summable cpow_fourier
  conv_mono_nonneg connection_equiv connection_eq_tau deletedTau_diagonal V_two_one_eq
  increment_le_of_hasDerivAt from MSF10.OdeBlock
open private unitSteps mem_unitSteps card_unitSteps unitStep_iff_signed signedStep
  tau_param_mono from MSF10.Subcritical
open private walkSymbol continuous_integrable_box from MSF10.PolygonBudget
open private phase_add_single from MSF10.FourierTheorems
open private summable_geometric_lattice from MSF10.PivotalIdentity
open private greenAbsPower greenOrbitMoment orbitIntegral originOrbitBound
  QuotientMajorants.A QuotientMajorants.B
  rateOrbitBounds fourierRate spatialRate from MSF10.Statements

private abbrev Sites := Site dd

private def IsSymmetric (f : Sites → ℝ) : Prop :=
  ∀ x σ sign, f (signedPermutation x σ sign) = f x

private theorem symmetric_even {f : Sites → ℝ} (hf : IsSymmetric f) (x : Sites) :
    f (-x) = f x := hf x 1 (fun _ => true)

private def signedEquiv (σ : Equiv.Perm (Fin dd)) (sign : Fin dd → Bool) : Sites ≃+ Sites where
  toFun x := signedPermutation x σ sign
  invFun x := signedPermutation x σ.symm (fun i => sign (σ.symm i))
  left_inv x := by
    funext i
    by_cases h : sign (σ.symm i) = true <;> simp [signedPermutation, h]
  right_inv x := by
    funext i
    by_cases h : sign i = true <;> simp [signedPermutation, h]
  map_add' x y := by
    ext i
    cases h : sign i <;> simp [signedPermutation, h, add_comm]

private theorem signedEquiv_apply (σ : Equiv.Perm (Fin dd)) (sign : Fin dd → Bool) (x : Sites) :
    signedEquiv σ sign x = signedPermutation x σ sign := rfl

private theorem signedEquiv_adj (σ : Equiv.Perm (Fin dd)) (sign : Fin dd → Bool) (x y : Sites) :
    spreadAdj 1 (signedEquiv σ sign x) (signedEquiv σ sign y) ↔ spreadAdj 1 x y := by
  have h (i : Fin dd) :
      ((signedEquiv σ sign x) i - (signedEquiv σ sign y) i).natAbs =
        (x (σ i) - y (σ i)).natAbs := by
    cases hs : sign i
    · simp [signedEquiv_apply, signedPermutation, hs]
    · simp only [signedEquiv_apply, signedPermutation, hs, ite_true]
      rw [show -x (σ i) - -y (σ i) = -(x (σ i) - y (σ i)) by ring, Int.natAbs_neg]
  unfold spreadAdj
  simp_rw [h, Equiv.sum_comp σ (fun i => (x i - y i).natAbs)]

private theorem tau_symmetric (p : ℝ) : IsSymmetric (tau p) := by
  intro x σ sign
  have h := connection_equiv (signedEquiv σ sign).toEquiv (signedEquiv_adj σ sign) p 0 x
  change _ = _ at h
  have he (y : Sites) : (signedEquiv σ sign).toEquiv y = signedEquiv σ sign y := rfl
  simpa only [connection_eq_tau, he, map_zero, sub_zero, signedEquiv_apply]
    using h.symm

private theorem J_symmetric : IsSymmetric J := by
  intro x σ sign
  have h := signedEquiv_adj σ sign 0 x
  rw [map_zero, signedEquiv_apply] at h
  simp only [J, h]

private theorem normsq_symmetric (x : Sites) (σ : Equiv.Perm (Fin dd)) (sign : Fin dd → Bool) :
    normsq (signedPermutation x σ sign) = normsq x := by
  unfold normsq
  rw [← Equiv.sum_comp σ (fun i => (x i : ℝ) ^ 2)]
  exact Finset.sum_congr rfl fun i _ => by
    cases hs : sign i <;> simp [signedPermutation, hs]

private theorem conv_symmetric {f g : Sites → ℝ} (hf : IsSymmetric f) (hg : IsSymmetric g) :
    IsSymmetric (conv f g) :=
  fun x σ sign => conv_invariant (signedEquiv σ sign) (fun y => hf y σ sign) (fun y => hg y σ sign) x

private theorem cpow_symmetric {f : Sites → ℝ} (hf : IsSymmetric f) (n : ℕ) :
    IsSymmetric (cpow f n) :=
  fun x σ sign => cpow_invariant (signedEquiv σ sign) (fun y => hf y σ sign) n x

private theorem mem_signedOrbit {x y : Sites} :
    y ∈ signedOrbit x ↔ ∃ σ sign, signedPermutation x σ sign = y := by
  simp [signedOrbit, Finset.mem_image, Prod.exists]

private theorem self_mem_signedOrbit (x : Sites) : x ∈ signedOrbit x := by
  apply (mem_signedOrbit (x := x) (y := x)).mpr
  exact ⟨1, fun _ => false, by funext i; simp [signedPermutation]⟩

private theorem signedOrbit_card_pos (x : Sites) : 0 < (signedOrbit x).card :=
  Finset.card_pos.mpr (show (signedOrbit x).Nonempty from ⟨x, self_mem_signedOrbit x⟩)

private theorem character_re (k : Frequency) (x : Sites) :
    (character k x).re = Real.cos (phase k x) := by
  rw [character, mul_comm, Complex.exp_ofReal_mul_I_re]

private theorem phase_neg_frequency (k : Frequency) (x : Sites) :
    phase (-k) x = -phase k x := by simp [phase, Finset.sum_neg_distrib]

private theorem inverseFourier_real_eq (v : Frequency → ℝ) (hv : Integrable v torusMeasure)
    (x : Sites) :
    (inverseFourier (fun k => (v k : ℂ)) x).re =
      torusIntegral (fun k => v k * Real.cos (phase k x)) := by
  have hi : Integrable (fun k => (v k : ℂ) * character (-k) x) torusMeasure :=
    hv.ofReal.mul_bdd ((character_continuous x).comp continuous_neg).aestronglyMeasurable
      (Eventually.of_forall fun k => (character_norm (-k) x).le)
  calc
    _ = ∫ k, ((v k : ℂ) * character (-k) x).re ∂torusMeasure := by
      simpa only [inverseFourier, torusIntegral, RCLike.re_eq_complex_re] using (integral_re hi).symm
    _ = _ := by simp [character_re, phase_neg_frequency, torusIntegral, Complex.mul_re]

private theorem cosPhase_continuous (x : Sites) : Continuous (fun k => Real.cos (phase k x)) := by
  rw [show (fun k => Real.cos (phase k x)) = fun k => (character k x).re from
    funext fun k => (character_re k x).symm]
  exact Complex.continuous_re.comp (character_continuous x)

private theorem integrable_cos_mul {v : Frequency → ℝ} (hv : Integrable v torusMeasure)
    (x : Sites) : Integrable (fun k => v k * Real.cos (phase k x)) torusMeasure :=
  hv.mul_bdd (cosPhase_continuous x).aestronglyMeasurable
    (Eventually.of_forall fun k => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (phase k x))

/-- [PROVED] The coefficient of an integrable real symbol is its orbit average
when the inverse coefficients are invariant under signed coordinate permutations. -/
theorem continuation_orbit_inversion (v : Frequency → ℝ) (hv : Integrable v torusMeasure)
    (f : Sites → ℝ) (hs : ∀ x σ sign, f (signedPermutation x σ sign) = f x)
    (hinv : ∀ x, (inverseFourier (fun k => (v k : ℂ)) x).re = f x) (x : Sites) :
    f x = torusIntegral (fun k => v k * orbitCos x k) := by
  have h (y : Sites) (hy : y ∈ signedOrbit x) :
      torusIntegral (fun k => v k * Real.cos (phase k y)) = f x := by
    obtain ⟨σ, sign, rfl⟩ := (mem_signedOrbit (x := x) (y := y)).mp hy
    rw [← inverseFourier_real_eq v hv, hinv, hs]
  have hc : (0 : ℝ) < (signedOrbit x).card := by exact_mod_cast signedOrbit_card_pos x
  simp only [orbitCos, ← mul_div_assoc, Finset.mul_sum]
  rw [torusIntegral, integral_div, integral_finsetSum _ (fun y _ => integrable_cos_mul hv y)]
  change f x = (∑ y ∈ signedOrbit x, torusIntegral (fun k => v k * Real.cos (phase k y))) /
    (signedOrbit x).card
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  field_simp

private theorem normsq_nonneg (x : Sites) : 0 ≤ normsq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem coord_sq_le_normsq (x : Sites) (i : Fin dd) : (x i : ℝ) ^ 2 ≤ normsq x :=
  Finset.single_le_sum (f := fun j : Fin dd => (x j : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem normsq_le_latticeL1_sq (x : Sites) : normsq x ≤ (latticeL1 x : ℝ) ^ 2 := by
  calc
    normsq x ≤ ∑ i : Fin dd, |(x i : ℝ)| * (latticeL1 x : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs, pow_two]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast (Finset.single_le_sum (f := fun j : Fin dd => (x j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) : (x i).natAbs ≤ latticeL1 x)
    _ = _ := by
      rw [← Finset.sum_mul, pow_two]
      congr 1
      simp [latticeL1, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

private def HasMoment (f : Sites → ℝ) : Prop :=
  Summable (fun x => |f x|) ∧ Summable (fun x => normsq x * |f x|)

private theorem moment_of_nonneg {f : Sites → ℝ} (h : HasMoment f) (hn : ∀ x, 0 ≤ f x) :
    Summable f ∧ Summable (fun x => normsq x * f x) := by
  simpa only [HasMoment, abs_of_nonneg (hn _)] using h

private theorem weighted_geometric_summable {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Summable (fun x : Sites => normsq x * ρ ^ latticeL1 x) := by
  let r := Real.sqrt ρ
  have hr : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.2 hρ.1, (Real.sqrt_lt' zero_lt_one).2 (by simpa using hρ.2)⟩
  have hseq := summable_pow_mul_geometric_of_norm_lt_one 2
    (r := r) (by rw [Real.norm_of_nonneg hr.1.le]; exact hr.2)
  let C := ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n
  refine ((summable_geometric_lattice hr dd).mul_left C).of_nonneg_of_le
    (fun x => mul_nonneg (normsq_nonneg x) (pow_nonneg hρ.1.le _)) fun x => ?_
  have hb (m : ℕ) : (m : ℝ) ^ 2 * r ^ m ≤ C :=
    hseq.le_tsum m (fun n _ => by positivity)
  calc
    _ ≤ (latticeL1 x : ℝ) ^ 2 * ρ ^ latticeL1 x :=
      mul_le_mul_of_nonneg_right (normsq_le_latticeL1_sq x) (pow_nonneg hρ.1.le _)
    _ = ((latticeL1 x : ℝ) ^ 2 * r ^ latticeL1 x) * r ^ latticeL1 x := by
      rw [mul_assoc, ← pow_two, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hρ.1.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hr.1.le _)

private theorem tau_moment {p : ℝ} (hp : p ∈ Ico (0 : ℝ) pc) : HasMoment (tau p) := by
  let r := (p + pc) / 2
  have hr : r ∈ Ioo (0 : ℝ) pc := ⟨by dsimp [r]; linarith [hp.1, hp.2],
    by dsimp [r]; linarith [hp.2]⟩
  obtain ⟨C, ρ, hC, hρ, hsum, hle⟩ := subcritical_tau_exponential_majorant hr
  have hp' : p ≤ r := by dsimp [r]; linarith [hp.2]
  have ht (x : Sites) : |tau p x| ≤ C * ρ ^ latticeL1 x := by
    rw [abs_of_nonneg (show 0 ≤ tau p x from measureReal_nonneg)]
    exact hle p hp' x
  refine ⟨hsum.of_nonneg_of_le (fun _ => abs_nonneg _) ht, ?_⟩
  apply ((weighted_geometric_summable hρ).mul_left C).of_nonneg_of_le
    (fun x => mul_nonneg (normsq_nonneg x) (abs_nonneg _))
  intro x
  simpa only [mul_left_comm C] using mul_le_mul_of_nonneg_left (ht x) (normsq_nonneg x)

private theorem J_moment : HasMoment J := by
  refine ⟨by simpa only [abs_of_nonneg (J_nonneg _)] using J_summable, ?_⟩
  apply summable_of_ne_finset_zero (s := unitSteps dd)
  intro x hx
  have hn : ¬ spreadAdj 1 (0 : Sites) x := fun h => hx (mem_unitSteps.mpr h)
  simp [J, hn]

private theorem normsq_add_le (x y : Sites) :
    normsq (x + y) ≤ 2 * (normsq x + normsq y) := by
  simp only [normsq, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    push_cast [Pi.add_apply]
    nlinarith [sq_nonneg ((x i : ℝ) - (y i : ℝ))]

private theorem conv_moment {f g : Sites → ℝ} (hf : HasMoment f) (hg : HasMoment g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) : HasMoment (conv f g) := by
  obtain ⟨hf, hf2⟩ := moment_of_nonneg hf hf₀
  obtain ⟨hg, hg2⟩ := moment_of_nonneg hg hg₀
  have hfg₀ := conv_nonneg hf₀ hg₀
  simp only [HasMoment, abs_of_nonneg (hfg₀ _)]
  refine ⟨summable_conv hf hg hf₀ hg₀, ?_⟩
  let e : Sites × Sites ≃ Sites × Sites :=
    ⟨fun z => (z.1 - z.2, z.2), fun z => (z.1 + z.2, z.2),
      fun z => by simp, fun z => by simp⟩
  have h₁ := hf2.mul_of_nonneg hg (fun x => mul_nonneg (normsq_nonneg x) (hf₀ x)) hg₀
  have h₂ := hf.mul_of_nonneg hg2 hf₀ (fun x => mul_nonneg (normsq_nonneg x) (hg₀ x))
  have hsum : Summable (fun z : Sites × Sites => normsq z.1 * (f (z.1 - z.2) * g z.2)) := by
    apply (e.summable_iff.mpr ((h₁.add h₂).mul_left 2)).of_nonneg_of_le
      (fun z => mul_nonneg (normsq_nonneg _) (mul_nonneg (hf₀ _) (hg₀ _)))
    intro z
    change _ ≤ 2 * ((normsq (z.1 - z.2) * f (z.1 - z.2)) * g z.2 +
      f (z.1 - z.2) * (normsq z.2 * g z.2))
    have h := mul_le_mul_of_nonneg_right (normsq_add_le (z.1 - z.2) z.2)
      (mul_nonneg (hf₀ (z.1 - z.2)) (hg₀ z.2))
    rw [sub_add_cancel] at h
    linarith only [h]
  have h := ((summable_prod_of_nonneg (f := fun z : Sites × Sites =>
    normsq z.1 * (f (z.1 - z.2) * g z.2))
    (fun z => mul_nonneg (normsq_nonneg _) (mul_nonneg (hf₀ _) (hg₀ _)))).mp hsum).2
  simpa only [tsum_mul_left, conv] using h

private theorem cpow_moment {f : Sites → ℝ} (hf : HasMoment f) (hf₀ : ∀ x, 0 ≤ f x)
    (n : ℕ) : HasMoment (cpow f n) := by
  induction n with
  | zero =>
    constructor <;> apply summable_of_ne_finset_zero (s := {0}) <;>
      intro x hx <;> simp [cpow, (show x ≠ 0 by simpa using hx)]
  | succ n ih =>
    exact conv_moment ih hf (cpow_summable (moment_of_nonneg hf hf₀).1 hf₀ n).2 hf₀

private theorem Jpow_eq_cpow (l : ℕ) : Jpow l = cpow J l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Jpow, cpow, ih]

private theorem V_nonneg (p : ℝ) (n l : ℕ) (x : Sites) : 0 ≤ V p n l x := by
  have hn : ∀ s, ∀ f : Sites → ℝ, (∀ y, 0 ≤ f y) → ∀ y, 0 ≤ cpow f s y := by
    intro s f hf
    induction s with
    | zero => intro y; simp [cpow]; split <;> norm_num
    | succ s ih => exact conv_nonneg ih hf
  rw [V, Jpow_eq_cpow]
  exact conv_nonneg (hn n _ (fun _ => measureReal_nonneg)) (hn l _ J_nonneg) x

private theorem V_moment {p : ℝ} (hp : p ∈ Ico (0 : ℝ) pc) (n l : ℕ) :
    HasMoment (V p n l) := by
  have hτ (x : Sites) : 0 ≤ tau p x := measureReal_nonneg
  rw [V, Jpow_eq_cpow]
  exact conv_moment (cpow_moment (tau_moment hp) hτ n) (cpow_moment J_moment J_nonneg l)
    (cpow_summable (moment_of_nonneg (tau_moment hp) hτ).1 hτ n).2
    (cpow_summable J_summable J_nonneg l).2

private theorem V_symmetric (p : ℝ) (n l : ℕ) : IsSymmetric (V p n l) := by
  rw [V, Jpow_eq_cpow]
  exact conv_symmetric (cpow_symmetric (tau_symmetric p) n) (cpow_symmetric J_symmetric l)

private theorem w2_nonneg (p : ℝ) (x : Sites) : 0 ≤ w2 p x :=
  mul_nonneg (normsq_nonneg x) measureReal_nonneg

private theorem W_nonneg (p : ℝ) (n l : ℕ) (x : Sites) : 0 ≤ W p n l x :=
  conv_nonneg (V_nonneg p n l) (w2_nonneg p) x

private theorem W_symmetric (p : ℝ) (n l : ℕ) : IsSymmetric (W p n l) :=
  conv_symmetric (V_symmetric p n l) (fun x σ sign => by
    simp only [w2, normsq_symmetric, tau_symmetric p x σ sign])

private theorem V_fourier {p : ℝ} (hp : p ∈ Ico (0 : ℝ) pc) (n l : ℕ) (k : Frequency) :
    fourier (fun x => (V p n l x : ℂ)) k =
      ((fourierReal (tau p) k ^ n * stepSymbol k ^ l : ℝ) : ℂ) := by
  have hτ (x : Sites) : 0 ≤ tau p x := measureReal_nonneg
  have ht := (moment_of_nonneg (tau_moment hp) hτ).1
  rw [V, Jpow_eq_cpow, fourierConvolution _ _ (cpow_moment (tau_moment hp) hτ n).1
    (cpow_moment J_moment J_nonneg l).1, cpow_fourier ht hτ, cpow_fourier J_summable J_nonneg,
    fourier_of_even (tau_even p), fourier_of_even J_neg]
  push_cast [stepSymbol]
  rfl

private theorem inverse_orbit {f : Sites → ℝ} (hf : Summable (fun x => |f x|))
    (hs : IsSymmetric f) (v : Frequency → ℝ)
    (hFourier : ∀ k, fourier (fun x => (f x : ℂ)) k = (v k : ℂ)) (x : Sites) :
    Integrable v torusMeasure ∧ f x = torusIntegral (fun k => v k * orbitCos x k) := by
  obtain ⟨hI, hinv⟩ := fourierInversion (fun x => (f x : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf)
  rw [funext hFourier] at hI hinv
  have hv : Integrable v torusMeasure := by
    simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hI.re
  exact ⟨hv, continuation_orbit_inversion v hv f hs
    (fun y => by simpa only [Complex.ofReal_re] using congrArg Complex.re (hinv y)) x⟩

section FrequencyDerivatives

private def along (k : Frequency) (i : Fin dd) (t : ℝ) : Frequency :=
  k + Pi.single i t

@[simp] private theorem along_zero (k : Frequency) (i : Fin dd) : along k i 0 = k := by
  simp [along]

private def HasAxisDeriv (i : Fin dd) (f f' : Frequency → ℝ) : Prop :=
  ∀ k, HasDerivAt (fun t => f (along k i t)) (f' k) 0

private theorem HasAxisDeriv.eq_coord {i : Fin dd} {f f' : Frequency → ℝ}
    (h : HasAxisDeriv i f f') : coordDeriv i f = f' :=
  funext fun k => (h k).deriv

private theorem HasAxisDeriv.of_coord {i : Fin dd} {f f' : Frequency → ℝ}
    (h : HasAxisDeriv i f f') : HasAxisDeriv i f (coordDeriv i f) := by
  rwa [h.eq_coord]

private theorem HasAxisDeriv.add {i : Fin dd} {f f' g g' : Frequency → ℝ}
    (hf : HasAxisDeriv i f f') (hg : HasAxisDeriv i g g') :
    HasAxisDeriv i (fun k => f k + g k) (fun k => f' k + g' k) :=
  fun k => (hf k).add (hg k)

private theorem HasAxisDeriv.const_mul {i : Fin dd} {f f' : Frequency → ℝ}
    (hf : HasAxisDeriv i f f') (c : ℝ) :
    HasAxisDeriv i (fun k => c * f k) (fun k => c * f' k) :=
  fun k => (hf k).const_mul c

private theorem hasAxisDeriv_const (i : Fin dd) (c : ℝ) :
    HasAxisDeriv i (fun _ => c) (fun _ => 0) := fun _ => hasDerivAt_const _ _

private theorem fourierReal_tsum_cos {f : Sites → ℝ} (hf : Summable (fun x => |f x|))
    (k : Frequency) :
    fourierReal f k = ∑' x, f x * Real.cos (phase k x) := by
  have hs := fourier_summable (f := fun x => (f x : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf) k
  simpa only [fourierReal, fourier, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, character_re] using Complex.reCLM.map_tsum hs.of_norm

private theorem summable_coord_sq {f : Sites → ℝ} (hf : Summable (fun x => normsq x * |f x|))
    (i : Fin dd) : Summable (fun x => (x i : ℝ) ^ 2 * |f x|) :=
  hf.of_nonneg_of_le (fun _ => by positivity) (fun x =>
    mul_le_mul_of_nonneg_right (coord_sq_le_normsq x i) (abs_nonneg _))

private theorem summable_coord_abs {f : Sites → ℝ} (hf : HasMoment f) (i : Fin dd) :
    Summable (fun x => |(x i : ℝ)| * |f x|) := by
  apply (hf.1.add (summable_coord_sq hf.2 i)).of_nonneg_of_le (fun _ => by positivity)
  intro x
  have h : |(x i : ℝ)| ≤ 1 + (x i : ℝ) ^ 2 := by
    nlinarith only [sq_nonneg (|(x i : ℝ)| - 1), sq_abs (x i : ℝ)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg (f x))

private def cosDerivTerm (f : Sites → ℝ) (i : Fin dd) (k : Frequency) (x : Sites) : ℝ :=
  -((x i : ℝ) * f x * Real.sin (phase k x))

private theorem summable_cosDerivTerm {f : Sites → ℝ} (hf : HasMoment f) (i : Fin dd)
    (k : Frequency) : Summable (fun x => ‖cosDerivTerm f i k x‖) :=
  (summable_coord_abs hf i).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => by
    simp only [cosDerivTerm, Real.norm_eq_abs, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private theorem fourier_axis_deriv {f : Sites → ℝ} (hf : HasMoment f) (i : Fin dd) :
    HasAxisDeriv i (fourierReal f) (fun k => ∑' x, cosDerivTerm f i k x) := by
  intro k
  simp_rw [fourierReal_tsum_cos hf.1]
  have ht (x : Sites) (t : ℝ) :
      HasDerivAt (fun s => f x * Real.cos (phase (along k i s) x))
        (cosDerivTerm f i (along k i t) x) t := by
    simp_rw [along, phase_add_single]
    convert ((((hasDerivAt_id t).mul_const (x i : ℝ)).const_add (phase k x)).cos.const_mul
      (f x)) using 1
    · simp
    · simp [cosDerivTerm, phase_add_single, mul_comm]
      ring
  have h0 : Summable (fun x => f x * Real.cos (phase (along k i 0) x)) := by
    apply Summable.of_norm
    apply hf.1.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  simpa only [along_zero] using hasDerivAt_tsum (summable_coord_abs hf i) ht
    (fun x t => by
      simp only [cosDerivTerm, Real.norm_eq_abs, abs_neg, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)) h0 0

private theorem fourier_axis_second {f : Sites → ℝ} (hf : HasMoment f) (i : Fin dd) :
    HasAxisDeriv i (coordDeriv i (fourierReal f))
      (fun k => ∑' x, -((x i : ℝ) ^ 2 * f x * Real.cos (phase k x))) := by
  rw [(fourier_axis_deriv hf i).eq_coord]
  intro k
  have ht (x : Sites) (t : ℝ) :
      HasDerivAt (fun s => cosDerivTerm f i (along k i s) x)
        (-((x i : ℝ) ^ 2 * f x * Real.cos (phase (along k i t) x))) t := by
    simp_rw [cosDerivTerm, along, phase_add_single]
    convert ((((hasDerivAt_id t).mul_const (x i : ℝ)).const_add (phase k x)).sin.const_mul
      ((x i : ℝ) * f x)).neg using 1
    · funext s
      simp [Pi.neg_apply, mul_comm]
    · simp [mul_comm]
      ring
  simpa only [along_zero] using hasDerivAt_tsum (summable_coord_sq hf.2 i) ht
    (fun x t => by
      simp only [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (x i : ℝ))]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    (summable_cosDerivTerm hf i (along k i 0)).of_norm 0

private theorem hasMoment_of_weighted {f : Sites → ℝ}
    (hf : Summable (fun x => normsq x * |f x|)) : HasMoment f := by
  have hδ : Summable (fun x : Sites => if x = 0 then |f x| else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun x hx => by
      simp [(show x ≠ 0 by simpa using hx)]
  refine ⟨(hδ.add hf).of_nonneg_of_le (fun _ => abs_nonneg _) ?_, hf⟩
  intro x
  by_cases hx : x = 0
  · simp [hx, normsq]
  · simp only [hx, ite_false, zero_add]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    have h₁ : (1 : ℝ) ≤ |(x i : ℝ)| := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast Int.natAbs_pos.mpr hi
    have h₂ : (1 : ℝ) ≤ (x i : ℝ) ^ 2 := by
      nlinarith only [h₁, sq_abs (x i : ℝ), sq_nonneg (|(x i : ℝ)| - 1)]
    exact le_mul_of_one_le_left (abs_nonneg _) (h₂.trans (coord_sq_le_normsq x i))

private theorem sin_int_mul_bound (m : ℤ) (t : ℝ) :
    |Real.sin (t * (m : ℝ))| ≤ |(m : ℝ)| * |Real.sin t| := by
  have hn (n : ℕ) : |Real.sin (t * (n : ℝ))| ≤ n * |Real.sin t| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_mul, one_mul]
      exact (Real.abs_sin_add_le _ _).trans (add_le_add ih le_rfl)
  cases m with
  | ofNat n =>
    change |Real.sin (t * ((n : ℤ) : ℝ))| ≤ |((n : ℤ) : ℝ)| * |Real.sin t|
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using hn n
  | negSucc n =>
    rw [show (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) by simp [Int.cast_negSucc]]
    simpa only [mul_neg, Real.sin_neg, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))] using hn (n + 1)

private theorem coordinate_moment_le {f : Sites → ℝ} (hf : IsSymmetric f)
    (hm : Summable (fun x => normsq x * |f x|)) {r : ℝ}
    (hr : (∑' x : Sites, normsq x * |f x|) ≤ r) (i : Fin dd) :
    (∑' x : Sites, (x i : ℝ) ^ 2 * |f x|) ≤ r / 10 := by
  let m (j : Fin dd) := ∑' x : Sites, (x j : ℝ) ^ 2 * |f x|
  have h (j : Fin dd) : m j = m i := by
    let e := signedEquiv (Equiv.swap j i) (fun _ => false)
    have he := e.toEquiv.tsum_eq (fun x => (x j : ℝ) ^ 2 * |f x|)
    change (∑' x : Sites, (signedPermutation x (Equiv.swap j i) (fun _ => false) j : ℝ) ^ 2 *
      |f (signedPermutation x (Equiv.swap j i) (fun _ => false))|) = m j at he
    have hf' (x : Sites) : f (signedPermutation x (Equiv.swap j i) (fun _ => false)) = f x :=
      hf x _ _
    simpa only [m, hf', signedPermutation, Bool.false_eq_true, ite_false, Equiv.swap_apply_left]
      using he.symm
  have hsum : ∑ j, m j = ∑' x : Sites, normsq x * |f x| := by
    unfold m
    rw [← Summable.tsum_finsetSum (fun j _ => summable_coord_sq hm j)]
    simp only [normsq, Finset.sum_mul]
  rw [← hsum, Finset.sum_congr rfl (fun j _ => h j), Finset.sum_const, nsmul_eq_mul] at hr
  norm_num [dd] at hr
  exact (le_div_iff₀ (by norm_num)).2 (by linarith only [hr])

private theorem remainder_deriv_bound {f : Sites → ℝ} {r : ℝ}
    (hf : symmetricMomentBound f r) (i : Fin dd) (k : Frequency) :
    |coordDeriv i (fourierReal f) k| ≤ (r / 10) * |Real.sin (k i)| := by
  obtain ⟨hs, hm, hr⟩ := hf
  have hfm := hasMoment_of_weighted hm
  let sign (j : Fin dd) := decide (j = i)
  let e := signedEquiv (1 : Equiv.Perm (Fin dd)) sign
  let t (x : Sites) := cosDerivTerm f i k x
  let z (x : Sites) := ∑ j ∈ Finset.univ.erase i, k j * (x j : ℝ)
  have hphase (x : Sites) : phase k x = z x + k i * (x i : ℝ) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hei (x : Sites) : e x i = -x i := by simp [e, sign, signedEquiv_apply, signedPermutation]
  have heo (x : Sites) (j : Fin dd) (hji : j ≠ i) : e x j = x j := by
    simp [e, sign, signedEquiv_apply, signedPermutation, hji]
  have hz (x : Sites) : z (e x) = z x :=
    Finset.sum_congr rfl fun j hj => by rw [heo x j (Finset.mem_erase.mp hj).1]
  have hs' (x : Sites) : f (e x) = f x := hs x 1 sign
  have havg (x : Sites) : (t x + t (e x)) / 2 =
      -((x i : ℝ) * f x * Real.cos (z x) * Real.sin (k i * (x i : ℝ))) := by
    simp only [t, cosDerivTerm, hs', hphase, hei, hz, Int.cast_neg, mul_neg,
      Real.sin_add, Real.sin_neg, Real.cos_neg]
    ring
  have ht : Summable t := (summable_cosDerivTerm hfm i k).of_norm
  have hte : Summable (fun x => t (e x)) := e.toEquiv.summable_iff.mpr ht
  have hsum : (∑' x, (t x + t (e x)) / 2) = ∑' x, t x := by
    have he : (∑' x, t (e x)) = ∑' x, t x := e.toEquiv.tsum_eq t
    rw [tsum_div_const, ht.tsum_add hte, he]
    ring
  have hb (x : Sites) : ‖(t x + t (e x)) / 2‖ ≤
      ((x i : ℝ) ^ 2 * |f x|) * |Real.sin (k i)| := by
    simp only [havg, Real.norm_eq_abs, abs_neg, abs_mul]
    calc
      _ ≤ (|(x i : ℝ)| * |f x|) * |Real.sin (k i * (x i : ℝ))| :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
          (Real.abs_cos_le_one _)) (abs_nonneg _)
      _ ≤ (|(x i : ℝ)| * |f x|) * (|(x i : ℝ)| * |Real.sin (k i)|) :=
        mul_le_mul_of_nonneg_left (sin_int_mul_bound (x i) (k i)) (by positivity)
      _ = _ := by rw [← sq_abs]; ring
  have hbn := (summable_coord_sq hm i).mul_right |Real.sin (k i)|
  have hnorm := hbn.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  rw [(fourier_axis_deriv hfm i).eq_coord]
  change |∑' x, t x| ≤ _
  rw [← hsum, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' x, ‖(t x + t (e x)) / 2‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' x, ((x i : ℝ) ^ 2 * |f x|) * |Real.sin (k i)| :=
      hnorm.tsum_le_tsum hb hbn
    _ ≤ _ := by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (coordinate_moment_le hs hm hr i) (abs_nonneg _)

private theorem remainder_lap_bound {f : Sites → ℝ} {r : ℝ}
    (hf : symmetricMomentBound f r) (k : Frequency) :
    |laplacian (fourierReal f) k| ≤ r := by
  have hm := hasMoment_of_weighted hf.2.1
  rw [← abs_neg, ← fourierWeightedLaplacian f hm.1 hm.2, fourierReal_tsum_cos]
  · have hb (x : Sites) : ‖normsq x * f x * Real.cos (phase k x)‖ ≤ normsq x * |f x| := by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (normsq_nonneg x)]
      exact mul_le_of_le_one_right (mul_nonneg (normsq_nonneg x) (abs_nonneg _))
        (Real.abs_cos_le_one _)
    have hs := hm.2.of_nonneg_of_le (fun _ => norm_nonneg _) hb
    exact (by simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb hm.2).trans hf.2.2))
  · simpa only [abs_mul, abs_of_nonneg (normsq_nonneg _)] using hm.2

private theorem stepSymbol_cos (k : Frequency) : stepSymbol k = (∑ i, Real.cos (k i)) / 10 := by
  simp only [stepSymbol_eq, walkSymbol, ← Finset.mul_sum]
  ring

private theorem step_along (k : Frequency) (i : Fin dd) (t : ℝ) :
    stepSymbol (along k i t) =
      stepSymbol k + (Real.cos (k i + t) - Real.cos (k i)) / 10 := by
  simp only [stepSymbol_cos]
  rw [← Finset.sum_erase_add _ (fun j => Real.cos (along k i t j)) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => Real.cos (k j)) (Finset.mem_univ i)]
  have h : (∑ j ∈ Finset.univ.erase i, Real.cos (along k i t j)) =
      ∑ j ∈ Finset.univ.erase i, Real.cos (k j) :=
    Finset.sum_congr rfl fun j hj => by simp [along, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  rw [h]
  simp only [along, Pi.add_apply, Pi.single_eq_same]
  ring

private theorem step_axis_deriv (i : Fin dd) :
    HasAxisDeriv i stepSymbol (fun k => -Real.sin (k i) / 10) := by
  intro k
  simp_rw [step_along]
  simpa only [id, add_zero, one_mul, mul_one, zero_add] using
    (((((hasDerivAt_id (0 : ℝ)).const_add (k i)).cos.sub_const (Real.cos (k i))).div_const 10
      ).const_add (stepSymbol k))

private theorem step_axis_second (i : Fin dd) :
    HasAxisDeriv i (coordDeriv i stepSymbol) (fun k => -Real.cos (k i) / 10) := by
  rw [(step_axis_deriv i).eq_coord]
  intro k
  simpa [along] using ((((hasDerivAt_id (0 : ℝ)).const_add (k i)).sin.neg).div_const 10)

private theorem laplacian_step (k : Frequency) : laplacian stepSymbol k = -stepSymbol k := by
  simp [laplacian, (step_axis_second _).eq_coord, stepSymbol_cos, ← Finset.sum_div, neg_div]

private theorem step_gradient_bound (k : Frequency) :
    (∑ i, coordDeriv i stepSymbol k ^ 2) ≤ (2 / 10) * (1 - stepSymbol k) := by
  simp_rw [(step_axis_deriv _).eq_coord, stepSymbol_cos]
  have h (i : Fin dd) : (-Real.sin (k i) / 10) ^ 2 ≤ 2 * (1 - Real.cos (k i)) / 100 := by
    nlinarith [Real.sin_sq_add_cos_sq (k i), sq_nonneg (1 - Real.cos (k i))]
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  simp [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, dd]
  ring

private theorem fourierReal_periods {f : Sites → ℝ} (hf : Summable (fun x => |f x|))
    (k : Frequency) (m : Fin dd → ℤ) :
    fourierReal f (k + fun i => (m i : ℝ) * (2 * Real.pi)) = fourierReal f k := by
  simp only [fourierReal_tsum_cos hf]
  apply tsum_congr
  intro x
  congr 1
  have h : phase (k + fun i => (m i : ℝ) * (2 * Real.pi)) x =
      phase k x + ((∑ i, m i * x i : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast [phase, Pi.add_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, Real.cos_add_int_mul_two_pi]

private theorem quotient_eq_everywhere {p : ℝ} {data : QuotientData} {q : QuotientMajorants}
    (hp : p ∈ Ico (0 : ℝ) pc) (h : data.ValidAt q p) :
    fourierReal (tau p) = fun k => data.Φ k / (1 - data.F k) := by
  obtain ⟨_, _, hF, hΦ, hsplit, heq, _⟩ := h
  funext k
  have hπ : 0 < 2 * Real.pi := by positivity
  let l i := toIcoMod hπ (-Real.pi) (k i)
  let m i := toIcoDiv hπ (-Real.pi) (k i)
  have hl : l ∈ torusBox := by
    constructor <;> intro i
    · exact (toIcoMod_mem_Ico hπ (-Real.pi) (k i)).1
    · have hlt := (toIcoMod_mem_Ico hπ (-Real.pi) (k i)).2
      change l i ≤ Real.pi
      linarith only [hlt]
  have hk : l + (fun i => (m i : ℝ) * (2 * Real.pi)) = k := by
    funext i
    simpa only [Pi.add_apply, l, m, zsmul_eq_mul] using
      toIcoMod_add_toIcoDiv_zsmul hπ (-Real.pi) (k i)
  have hshift (f : Sites → ℝ) (hf : Summable (fun x => |f x|)) :
      fourierReal f k = fourierReal f l := by
    conv_lhs => rw [← hk]
    exact fourierReal_periods hf l m
  have hj : stepSymbol k = stepSymbol l := hshift J J_moment.1
  have hFk : data.F k = data.F l := by
    rw [(hsplit k).1, (hsplit l).1, hj, hshift _ (hasMoment_of_weighted hF.2.1).1]
  have hΦk : data.Φ k = data.Φ l := by
    rw [(hsplit k).2, (hsplit l).2, hj, hshift _ (hasMoment_of_weighted hΦ.2.1).1]
  rw [hshift _ (tau_moment hp).1, hFk, hΦk]
  exact (heq l hl).1

private theorem affine_step_first {F : Frequency → ℝ} {R : Sites → ℝ} {c a : ℝ}
    (hF : F = fun k => c + a * stepSymbol k + fourierReal R k) (hR : HasMoment R)
    (i : Fin dd) : HasAxisDeriv i F
      (fun k => a * coordDeriv i stepSymbol k + coordDeriv i (fourierReal R) k) := by
  rw [hF]
  simpa only [zero_add] using
    (((hasAxisDeriv_const i c).add ((step_axis_deriv i).of_coord.const_mul a)).add
      (fourier_axis_deriv hR i).of_coord)

private theorem affine_step_second {F : Frequency → ℝ} {R : Sites → ℝ} {c a : ℝ}
    (hF : F = fun k => c + a * stepSymbol k + fourierReal R k) (hR : HasMoment R)
    (i : Fin dd) : HasAxisDeriv i (coordDeriv i F)
      (fun k => a * coordDeriv i (coordDeriv i stepSymbol) k +
        coordDeriv i (coordDeriv i (fourierReal R)) k) := by
  rw [(affine_step_first hF hR i).eq_coord]
  exact ((step_axis_second i).of_coord.const_mul a).add (fourier_axis_second hR i).of_coord

private theorem affine_deriv_bound {F : Frequency → ℝ} {R : Sites → ℝ} {c a A r : ℝ}
    (hF : F = fun k => c + a * stepSymbol k + fourierReal R k)
    (ha : |a| ≤ A) (hR : symmetricMomentBound R r) (i : Fin dd) (k : Frequency) :
    |coordDeriv i F k| ≤ (A + r) * |coordDeriv i stepSymbol k| := by
  rw [(affine_step_first hF (hasMoment_of_weighted hR.2.1) i).eq_coord]
  change |a * coordDeriv i stepSymbol k + coordDeriv i (fourierReal R) k| ≤ _
  have hj : |coordDeriv i stepSymbol k| = |Real.sin (k i)| / 10 := by
    rw [(step_axis_deriv i).eq_coord]
    simp [abs_div]
  calc
    _ ≤ |a| * |coordDeriv i stepSymbol k| + |coordDeriv i (fourierReal R) k| := by
      simpa only [abs_mul] using abs_add_le (a * coordDeriv i stepSymbol k) _
    _ ≤ A * |coordDeriv i stepSymbol k| + (r / 10) * |Real.sin (k i)| :=
      add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (remainder_deriv_bound hR i k)
    _ = _ := by rw [hj]; ring

private theorem affine_lap_bound {F : Frequency → ℝ} {R : Sites → ℝ} {c a A r : ℝ}
    (hF : F = fun k => c + a * stepSymbol k + fourierReal R k)
    (ha : |a| ≤ A) (hR : symmetricMomentBound R r) (k : Frequency) :
    |laplacian F k| ≤ A * |stepSymbol k| + r := by
  have h : laplacian F k = a * laplacian stepSymbol k + laplacian (fourierReal R) k := by
    simp_rw [laplacian, (affine_step_second hF (hasMoment_of_weighted hR.2.1) _).eq_coord]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [h, laplacian_step]
  calc
    _ ≤ |a| * |stepSymbol k| + |laplacian (fourierReal R) k| := by
      simpa only [abs_mul, abs_neg] using abs_add_le (a * -stepSymbol k) _
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (remainder_lap_bound hR k)

private theorem quotient_differentiation (u F Φ : Frequency → ℝ)
    (hQ : u = fun k => Φ k / (1 - F k))
    (h1 : ∀ i, HasAxisDeriv i u (coordDeriv i u) ∧ HasAxisDeriv i F (coordDeriv i F) ∧
      HasAxisDeriv i Φ (coordDeriv i Φ))
    (h2 : ∀ i, HasAxisDeriv i (coordDeriv i u) (coordDeriv i (coordDeriv i u)) ∧
      HasAxisDeriv i (coordDeriv i F) (coordDeriv i (coordDeriv i F)) ∧
      HasAxisDeriv i (coordDeriv i Φ) (coordDeriv i (coordDeriv i Φ))) :
    ∀ k, 1 - F k ≠ 0 →
      (∀ i, coordDeriv i u k = (1 - F k)⁻¹ * (coordDeriv i Φ k + coordDeriv i F k * u k)) ∧
      laplacian u k = (1 - F k)⁻¹ *
        (laplacian Φ k + laplacian F k * u k +
          2 * ∑ i, coordDeriv i F k * coordDeriv i u k) := by
  let d := fun k => 1 - F k
  have hd (i : Fin dd) : HasAxisDeriv i d (fun k => -coordDeriv i F k) :=
    fun k => ((h1 i).2.1 k).const_sub 1
  have hn (k : Frequency) (hk : d k ≠ 0) (i : Fin dd) :
      ∀ᶠ t in 𝓝 (0 : ℝ), d (along k i t) ≠ 0 :=
    (hd i k).continuousAt.eventually_ne (by simpa only [along_zero] using hk)
  have he (k : Frequency) (hk : d k ≠ 0) : d k * u k = Φ k := by
    rw [congrFun hQ k]
    change (1 - F k) * (Φ k / (1 - F k)) = _
    field_simp [show 1 - F k ≠ 0 from hk]
  have hfirst (k : Frequency) (hk : d k ≠ 0) (i : Fin dd) :
      d k * coordDeriv i u k = coordDeriv i Φ k + coordDeriv i F k * u k := by
    have h := (hd i k).mul ((h1 i).1 k)
    have h' := h.congr_of_eventuallyEq
      ((hn k hk i).mono fun t ht => (he (along k i t) ht).symm)
    have hval := h'.unique ((h1 i).2.2 k)
    simp only [along_zero] at hval
    linarith only [hval]
  have hsecond (k : Frequency) (hk : d k ≠ 0) (i : Fin dd) :
      d k * coordDeriv i (coordDeriv i u) k =
        coordDeriv i (coordDeriv i Φ) k + coordDeriv i (coordDeriv i F) k * u k +
          2 * (coordDeriv i F k * coordDeriv i u k) := by
    have hl := (hd i k).mul ((h2 i).1 k)
    have hr := ((h2 i).2.2 k).add (((h2 i).2.1 k).mul ((h1 i).1 k))
    have hl' := hl.congr_of_eventuallyEq
      ((hn k hk i).mono fun t ht => (hfirst (along k i t) ht i).symm)
    have hval := hl'.unique hr
    simp only [along_zero] at hval
    linarith only [hval]
  intro k hk
  have hk' : d k ≠ 0 := hk
  constructor
  · intro i
    change _ = (d k)⁻¹ * _
    rw [← hfirst k hk' i, ← mul_assoc, inv_mul_cancel₀ hk', one_mul]
  · change _ = (d k)⁻¹ * _
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hsecond k hk' i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hs
    change d k * laplacian u k = laplacian Φ k + laplacian F k * u k +
      2 * ∑ i, coordDeriv i F k * coordDeriv i u k at hs
    rw [← hs, ← mul_assoc, inv_mul_cancel₀ hk', one_mul]

private theorem green_nonneg (k : Frequency) : 0 ≤ greenSymbol k :=
  inv_nonneg.mpr (sub_nonneg.mpr (stepSymbol_le_one k))

private theorem majorants_nonneg {p : ℝ} {data : QuotientData} {q : QuotientMajorants}
    (h : data.ValidAt q p) :
    0 ≤ q.a ∧ 0 ≤ q.b ∧ 0 ≤ q.rF ∧ 0 ≤ q.rΦ ∧ 0 ≤ q.M ∧ 0 ≤ q.K ∧ 0 ≤ q.L := by
  obtain ⟨ha, hb, hF, hΦ, _, heq, hdiv⟩ := h
  let k : Frequency := fun _ => 1
  have hk : k ∈ torusBox := by
    constructor
    · intro i
      change -Real.pi ≤ 1
      linarith [Real.pi_gt_three]
    · intro i
      change (1 : ℝ) ≤ Real.pi
      linarith [Real.pi_gt_three]
  have hk0 : k ≠ 0 := fun h => by have h' := congrFun h (0 : Fin dd); norm_num [k] at h'
  obtain ⟨hu₀, hu, hd₀, hd⟩ := hdiv k hk hk0
  have hg : 0 < greenSymbol k := by
    by_contra! hkg
    have hzero : greenSymbol k = 0 := le_antisymm hkg (green_nonneg k)
    rw [hzero, mul_zero] at hd
    exact (not_le_of_gt hd₀) hd
  exact ⟨(abs_nonneg _).trans ha, (abs_nonneg _).trans hb,
    (tsum_nonneg fun x => mul_nonneg (normsq_nonneg x) (abs_nonneg _)).trans hF.2.2,
    (tsum_nonneg fun x => mul_nonneg (normsq_nonneg x) (abs_nonneg _)).trans hΦ.2.2,
    (abs_nonneg _).trans (heq k hk).2,
    nonneg_of_mul_nonneg_left (hd₀.le.trans hd) hg, nonneg_of_mul_nonneg_left (hu₀.trans hu) hg⟩

private theorem quotient_pointwise {p : ℝ} {data : QuotientData} {q : QuotientMajorants}
    (hp : p ∈ Ico (0 : ℝ) pc) (h : data.ValidAt q p) :
    (∀ k ∈ torusBox, (∑ i, coordDeriv i stepSymbol k ^ 2) ≤ (2 / 10) * (1 - stepSymbol k) ∧
      |laplacian data.F k| ≤ q.a * |stepSymbol k| + q.rF ∧
      ∀ i, |coordDeriv i (fourierReal data.remainderF) k| ≤ (q.rF / 10) * |Real.sin (k i)| ∧
        |coordDeriv i (fourierReal data.remainderΦ) k| ≤ (q.rΦ / 10) * |Real.sin (k i)|) ∧
    (∀ k ∈ torusBox, k ≠ 0 →
      let u := fourierReal (tau p)
      let g := greenSymbol k
      (∀ i, |coordDeriv i u k| ≤
        |coordDeriv i stepSymbol k| * ((QuotientMajorants.B q) * q.K * g + q.M * (QuotientMajorants.A q) * q.K ^ 2 * g ^ 2)) ∧
      |laplacian u k| ≤ (QuotientMajorants.B q) * q.K * g + q.M * q.K ^ 2 * g ^ 2 * (q.a * |stepSymbol k| + q.rF) +
        (4 / 10) * ((QuotientMajorants.B q) * (QuotientMajorants.A q) * q.K ^ 2 * g + q.M * (QuotientMajorants.A q) ^ 2 * q.K ^ 3 * g ^ 2)) := by
  obtain ⟨ha₀, hb₀, hrF, hrΦ, hM, hK, _⟩ := majorants_nonneg h
  have hA : 0 ≤ (QuotientMajorants.A q) := add_nonneg ha₀ hrF
  have hB : 0 ≤ (QuotientMajorants.B q) := add_nonneg hb₀ hrΦ
  have hQ := quotient_eq_everywhere hp h
  obtain ⟨ha, hb, hF, hΦ, hsplit, heq, hdiv⟩ := h
  have hf := funext fun k => (hsplit k).1
  have hφ := funext fun k => (hsplit k).2
  have hFm := hasMoment_of_weighted hF.2.1
  have hΦm := hasMoment_of_weighted hΦ.2.1
  have hLF k := affine_lap_bound hf ha hF k
  have hLΦ k : |laplacian data.Φ k| ≤ (QuotientMajorants.B q) := by
    calc
      _ ≤ q.b * |stepSymbol k| + q.rΦ := affine_lap_bound hφ hb hΦ k
      _ ≤ q.b + q.rΦ := add_le_add (mul_le_of_le_one_right hb₀ (abs_stepSymbol_le_one k)) le_rfl
  refine ⟨fun k _ => ⟨step_gradient_bound k, hLF k, fun i =>
    ⟨remainder_deriv_bound hF i k, remainder_deriv_bound hΦ i k⟩⟩, ?_⟩
  intro k hk hk0 u g
  let d := (1 - data.F k)⁻¹
  obtain ⟨_, _, hd, hdK⟩ := hdiv k hk hk0
  have hg : 0 ≤ g := green_nonneg k
  have hg0 : g ≠ 0 := fun hz => by rw [show greenSymbol k = 0 from hz, mul_zero] at hdK; linarith
  have hj1 : 1 - stepSymbol k ≠ 0 := by
    intro hz
    exact hg0 (by simp [g, greenSymbol, hz])
  have hgg : g * (1 - stepSymbol k) = 1 := inv_mul_cancel₀ hj1
  have hD : 0 ≤ d := hd.le
  have hDK : d ≤ q.K * g := hdK
  have hden : 1 - data.F k ≠ 0 := by
    intro hz
    rw [hz, inv_zero] at hd
    exact (lt_irrefl _) hd
  obtain ⟨hd1, hd2⟩ := quotient_differentiation u data.F data.Φ hQ
    (fun i => ⟨(fourier_axis_deriv (tau_moment hp) i).of_coord,
      (affine_step_first hf hFm i).of_coord, (affine_step_first hφ hΦm i).of_coord⟩)
    (fun i => ⟨(fourier_axis_second (tau_moment hp) i).of_coord,
      (affine_step_second hf hFm i).of_coord, (affine_step_second hφ hΦm i).of_coord⟩) k hden
  have hu : |u k| ≤ q.M * d := by
    change |fourierReal (tau p) k| ≤ _
    rw [(heq k hk).1, div_eq_mul_inv, abs_mul, abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_right (heq k hk).2 hD
  have hdu (i : Fin dd) :
      |coordDeriv i u k| ≤ |coordDeriv i stepSymbol k| *
        ((QuotientMajorants.B q) * d + q.M * (QuotientMajorants.A q) * d ^ 2) := by
    rw [hd1 i, abs_mul, abs_of_nonneg hD]
    calc
      _ ≤ d * (|coordDeriv i data.Φ k| + |coordDeriv i data.F k| * |u k|) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [abs_mul] using
            (abs_add_le (coordDeriv i data.Φ k) (coordDeriv i data.F k * u k))) hD
      _ ≤ d * ((QuotientMajorants.B q) * |coordDeriv i stepSymbol k| + (QuotientMajorants.A q) * |coordDeriv i stepSymbol k| * (q.M * d)) := by
        gcongr
        · exact affine_deriv_bound hφ hb hΦ i k
        · exact affine_deriv_bound hf ha hF i k
      _ = _ := by ring
  refine ⟨fun i => (hdu i).trans ?_, ?_⟩
  · calc
      _ ≤ |coordDeriv i stepSymbol k| * ((QuotientMajorants.B q) * (q.K * g) + q.M * (QuotientMajorants.A q) * (q.K * g) ^ 2) := by gcongr
      _ = _ := by ring
  have hcross :
      |∑ i, coordDeriv i data.F k * coordDeriv i u k| ≤
        ((QuotientMajorants.A q) * ((QuotientMajorants.B q) * d + q.M * (QuotientMajorants.A q) * d ^ 2)) * ((2 / 10) * (1 - stepSymbol k)) := by
    calc
      _ ≤ ∑ i, |coordDeriv i data.F k| * |coordDeriv i u k| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
          (fun i => coordDeriv i data.F k * coordDeriv i u k) Finset.univ
      _ ≤ ∑ i, ((QuotientMajorants.A q) * ((QuotientMajorants.B q) * d + q.M * (QuotientMajorants.A q) * d ^ 2)) * coordDeriv i stepSymbol k ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs (coordDeriv i stepSymbol k)]
        calc
          _ ≤ ((QuotientMajorants.A q) * |coordDeriv i stepSymbol k|) *
              (|coordDeriv i stepSymbol k| * ((QuotientMajorants.B q) * d + q.M * (QuotientMajorants.A q) * d ^ 2)) :=
            mul_le_mul (affine_deriv_bound hf ha hF i k) (hdu i) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (step_gradient_bound k) (by positivity)
  rw [hd2, abs_mul, abs_of_nonneg hD]
  calc
    _ ≤ d * (|laplacian data.Φ k| + |laplacian data.F k| * |u k| +
        2 * |∑ i, coordDeriv i data.F k * coordDeriv i u k|) := by
      apply mul_le_mul_of_nonneg_left _ hD
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact add_le_add (by
        simpa only [abs_mul] using (abs_add_le (laplacian data.Φ k) (laplacian data.F k * u k))) le_rfl
    _ ≤ d * ((QuotientMajorants.B q) + (q.a * |stepSymbol k| + q.rF) * (q.M * d) +
        2 * (((QuotientMajorants.A q) * ((QuotientMajorants.B q) * d + q.M * (QuotientMajorants.A q) * d ^ 2)) * ((2 / 10) * (1 - stepSymbol k)))) := by
      gcongr <;> first | exact hLΦ k | exact hLF k
    _ ≤ (q.K * g) * ((QuotientMajorants.B q) + (q.a * |stepSymbol k| + q.rF) * (q.M * (q.K * g)) +
        2 * (((QuotientMajorants.A q) * ((QuotientMajorants.B q) * (q.K * g) + q.M * (QuotientMajorants.A q) * (q.K * g) ^ 2)) *
          ((2 / 10) * (1 - stepSymbol k)))) := by
      have hj₀ := sub_nonneg.mpr (stepSymbol_le_one k)
      gcongr
    _ = _ := by
      have hg' : 1 - stepSymbol k = g⁻¹ := by
        symm; exact inv_eq_of_mul_eq_one_right hgg
      rw [hg']
      field_simp
      ring

end FrequencyDerivatives

private theorem orbitCos_continuous (x : Sites) : Continuous (orbitCos x) :=
  (continuous_finsetSum _ (fun y _ => cosPhase_continuous y)).div_const _

private theorem abs_orbitCos_le_one (x : Sites) (k : Frequency) : |orbitCos x k| ≤ 1 := by
  have hc : (0 : ℝ) < (signedOrbit x).card := by exact_mod_cast signedOrbit_card_pos x
  rw [orbitCos, abs_div, abs_of_pos hc, div_le_one hc]
  calc
    _ ≤ ∑ y ∈ signedOrbit x, |Real.cos (phase k y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ signedOrbit x, (1 : ℝ) := Finset.sum_le_sum fun y _ => Real.abs_cos_le_one _
    _ = _ := by simp

private theorem W_fourier {p : ℝ} (hp : p ∈ Ico (0 : ℝ) pc) (n l : ℕ) (k : Frequency) :
    fourier (fun x => (W p n l x : ℂ)) k =
      ((-laplacian (fourierReal (tau p)) k * (fourierReal (tau p) k ^ n * stepSymbol k ^ l) : ℝ) : ℂ) := by
  have hw : Summable (fun x => |w2 p x|) := by
    simpa only [w2, abs_mul, abs_of_nonneg (normsq_nonneg _)] using (tau_moment hp).2
  rw [W, fourierConvolution _ _ (V_moment hp n l).1 hw, V_fourier hp,
    fourier_of_even (symmetric_even (fun x σ sign => by
      simp only [w2, normsq_symmetric, tau_symmetric p x σ sign])),
    show fourierReal (w2 p) k = -laplacian (fourierReal (tau p)) k from
      fourierWeightedLaplacian _ (tau_moment hp).1 (tau_moment hp).2 k]
  push_cast
  ring

private theorem W_summable {p : ℝ} (hp : p ∈ Ico (0 : ℝ) pc) (n l : ℕ) :
    Summable (fun x => |W p n l x|) := by
  have hv := (moment_of_nonneg (V_moment hp n l) (V_nonneg p n l)).1
  have hw := (moment_of_nonneg (tau_moment hp) (fun _ => measureReal_nonneg)).2
  simp only [abs_of_nonneg (W_nonneg p n l _)]
  exact summable_conv hv hw (V_nonneg p n l) (w2_nonneg p)

private theorem greenSymbol_measurable : Measurable greenSymbol :=
  (measurable_const.sub stepSymbol_continuous.measurable).inv

private theorem orbitIntegrand_measurable (n l : ℕ) (x : Sites) :
    Measurable (fun k => greenAbsPower n l k * |orbitCos x k|) :=
  ((greenSymbol_measurable.pow_const n).mul (stepSymbol_continuous.measurable.abs.pow_const l)).mul
    (orbitCos_continuous x).measurable.abs

private theorem orbitBound_integral {Q : Sites → ℕ → ℕ → ℝ} {x : Sites} {n l : ℕ}
    (h : OrbitBound Q x n l) :
    Integrable (fun k => greenAbsPower n l k * |orbitCos x k|) torusMeasure ∧
      orbitIntegral (greenAbsPower n l) x ≤ Q x n l := by
  have hn (k : Frequency) : 0 ≤ greenAbsPower n l k * |orbitCos x k| :=
    mul_nonneg (mul_nonneg (pow_nonneg (green_nonneg k) _) (pow_nonneg (abs_nonneg _) _))
      (abs_nonneg _)
  have hi : Integrable (fun k => greenAbsPower n l k * |orbitCos x k|) torusMeasure := by
    refine ⟨(orbitIntegrand_measurable n l x).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_of_nonneg (hn _)]
    exact h.2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff h.1).mp ?_⟩
  rw [orbitIntegral, torusIntegral, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  exact h.2

private theorem abs_symbol_power {p : ℝ} {data : QuotientData} {q : QuotientMajorants}
    (h : data.ValidAt q p) (n l : ℕ) {k : Frequency} (hk : k ∈ torusBox) (hk0 : k ≠ 0) :
    |fourierReal (tau p) k ^ n * stepSymbol k ^ l| ≤ q.L ^ n * greenAbsPower n l k := by
  obtain ⟨hu₀, hu, _, _⟩ := h.2.2.2.2.2.2 k hk hk0
  rw [abs_mul, abs_pow, abs_of_nonneg hu₀, abs_pow, greenAbsPower, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu₀ hu _) (by positivity)

private theorem integrable_orbit_mul {v : Frequency → ℝ} (hv : Integrable v torusMeasure)
    (x : Sites) : Integrable (fun k => v k * orbitCos x k) torusMeasure :=
  hv.mul_bdd (orbitCos_continuous x).aestronglyMeasurable
    (Eventually.of_forall fun k => by simpa only [Real.norm_eq_abs] using abs_orbitCos_le_one x k)

private theorem weighted_majorant_integral (q : QuotientMajorants) (n : ℕ)
    (v₁ v₂ v₃ : Frequency → ℝ) (h₁ : Integrable v₁ torusMeasure)
    (h₂ : Integrable v₂ torusMeasure) (h₃ : Integrable v₃ torusMeasure) :
    let c₁ := (QuotientMajorants.B q) * q.K + (4 / 10) * ((QuotientMajorants.B q) * (QuotientMajorants.A q) * q.K ^ 2)
    let c₂ := q.M * q.K ^ 2 * q.rF + (4 / 10) * (q.M * (QuotientMajorants.A q) ^ 2 * q.K ^ 3)
    let c₃ := q.M * q.K ^ 2 * q.a
    Integrable (fun k => q.L ^ n * (c₁ * v₁ k + c₂ * v₂ k + c₃ * v₃ k)) torusMeasure ∧
    torusIntegral (fun k => q.L ^ n * (c₁ * v₁ k + c₂ * v₂ k + c₃ * v₃ k)) =
      q.L ^ n * (c₁ * torusIntegral v₁ + c₂ * torusIntegral v₂ + c₃ * torusIntegral v₃) := by
  intro c₁ c₂ c₃
  have h₁' := h₁.const_mul c₁
  have h₂' := h₂.const_mul c₂
  have h₃' := h₃.const_mul c₃
  have h₁₂ : Integrable (fun k => c₁ * v₁ k + c₂ * v₂ k) torusMeasure := h₁'.add h₂'
  refine ⟨(h₁₂.add h₃').const_mul _, ?_⟩
  rw [torusIntegral, integral_const_mul, integral_add h₁₂ h₃', integral_add h₁' h₂']
  simp only [torusIntegral, integral_const_mul]

private theorem quotient_unweighted {p : ℝ} {data : QuotientData} {q : QuotientMajorants}
    (hp : p ∈ Ico (0 : ℝ) pc) (h : data.ValidAt q p)
    {Q : Sites → ℕ → ℕ → ℝ} {n l : ℕ} {x : Sites} (h₀ : OrbitBound Q x n l) :
    V p n l x ≤ unweightedMajorant q Q n l x := by
  have hL := (majorants_nonneg h).2.2.2.2.2.2
  let v (k : Frequency) := fourierReal (tau p) k ^ n * stepSymbol k ^ l
  obtain ⟨hv, hvx⟩ := inverse_orbit (V_moment hp n l).1 (V_symmetric p n l) v (V_fourier hp n l) x
  obtain ⟨hi₀, hb₀⟩ := orbitBound_integral h₀
  rw [hvx]
  have hV := hi₀.const_mul (q.L ^ n)
  refine (integral_mono_ae (integrable_orbit_mul hv x) hV ?_).trans ?_
  · filter_upwards [ae_mem_torus_punctured] with k hk
    calc
      v k * orbitCos x k ≤ |v k| * |orbitCos x k| := by
        simpa only [abs_mul] using le_abs_self (v k * orbitCos x k)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (abs_symbol_power h n l hk.1 hk.2) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb₀ (pow_nonneg hL _)

private theorem quotient_majorants {p : ℝ} {data : QuotientData} {q : QuotientMajorants}
    (hp : p ∈ Ico (0 : ℝ) pc) (h : data.ValidAt q p)
    (Q : Sites → ℕ → ℕ → ℝ) (n l : ℕ) (x : Sites)
    (h₀ : OrbitBound Q x n l) (h₁ : OrbitBound Q x (n + 1) l)
    (h₂ : OrbitBound Q x (n + 2) l) (h₃ : OrbitBound Q x (n + 2) (l + 1)) :
    W p n l x ≤ weightedMajorant q Q n l x ∧ V p n l x ≤ unweightedMajorant q Q n l x := by
  obtain ⟨ha, hb, hrF, hrΦ, hM, hK, hL⟩ := majorants_nonneg h
  have hA : 0 ≤ (QuotientMajorants.A q) := add_nonneg ha hrF
  have hB : 0 ≤ (QuotientMajorants.B q) := add_nonneg hb hrΦ
  let u := fourierReal (tau p)
  let v (k : Frequency) := u k ^ n * stepSymbol k ^ l
  obtain ⟨hw, hwx⟩ := inverse_orbit (W_summable hp n l) (W_symmetric p n l)
    (fun k => -laplacian u k * v k) (W_fourier hp n l) x
  obtain ⟨hi₁, hb₁⟩ := orbitBound_integral h₁
  obtain ⟨hi₂, hb₂⟩ := orbitBound_integral h₂
  obtain ⟨hi₃, hb₃⟩ := orbitBound_integral h₃
  let c₁ := (QuotientMajorants.B q) * q.K + (4 / 10) * ((QuotientMajorants.B q) * (QuotientMajorants.A q) * q.K ^ 2)
  let c₂ := q.M * q.K ^ 2 * q.rF + (4 / 10) * (q.M * (QuotientMajorants.A q) ^ 2 * q.K ^ 3)
  let c₃ := q.M * q.K ^ 2 * q.a
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  have hc₃ : 0 ≤ c₃ := by dsimp [c₃]; positivity
  obtain ⟨hiW, heW⟩ := weighted_majorant_integral q n _ _ _ hi₁ hi₂ hi₃
  refine ⟨?_, quotient_unweighted hp h h₀⟩
  · rw [hwx]
    refine (integral_mono_ae (integrable_orbit_mul hw x) hiW ?_).trans ?_
    · filter_upwards [ae_mem_torus_punctured] with k hk
      let g := greenSymbol k
      have hg : 0 ≤ g := green_nonneg k
      have hΔ := ((quotient_pointwise hp h).2 k hk.1 hk.2).2
      have hV := abs_symbol_power h n l hk.1 hk.2
      calc
        _ ≤ |laplacian u k| * |v k| * |orbitCos x k| := by
          simpa only [abs_mul, abs_neg] using le_abs_self (-laplacian u k * v k * orbitCos x k)
        _ ≤ ((QuotientMajorants.B q) * q.K * g + q.M * q.K ^ 2 * g ^ 2 * (q.a * |stepSymbol k| + q.rF) +
            (4 / 10) * ((QuotientMajorants.B q) * (QuotientMajorants.A q) * q.K ^ 2 * g + q.M * (QuotientMajorants.A q) ^ 2 * q.K ^ 3 * g ^ 2)) *
            (q.L ^ n * greenAbsPower n l k) * |orbitCos x k| := by gcongr
        _ = _ := by dsimp [c₁, c₂, c₃, greenAbsPower, g]; simp only [pow_succ]; ring
    · rw [← torusIntegral, heW]
      calc
        _ ≤ q.L ^ n * (c₁ * Q x (n + 1) l + c₂ * Q x (n + 2) l + c₃ * Q x (n + 2) (l + 1)) := by
          gcongr <;> first | exact hb₁ | exact hb₂ | exact hb₃
        _ = _ := by unfold weightedMajorant; dsimp [c₁, c₂, c₃]; ring

/-- [PROVED] The quotient differentiation and orbit inversion estimates of §4
under the coefficient and bootstrap hypotheses already stated in the claim. -/
theorem claim12_proved : claim12 := by
  intro p data q hp h
  exact ⟨(quotient_pointwise hp h).1, (quotient_pointwise hp h).2, quotient_majorants hp h⟩

section ParameterDerivatives

open private cpow_one Jpow_one V_two_one_mono from MSF10.OdeBlock

private theorem conv_const_mul_left (c : ℝ) (f g : Sites → ℝ) :
    conv (fun x => c * f x) g = fun x => c * conv f g x := by
  funext x
  simp only [conv, mul_assoc, tsum_mul_left]

private theorem conv_const_mul_right (c : ℝ) (f g : Sites → ℝ) :
    conv f (fun x => c * g x) = fun x => c * conv f g x := by
  rw [conv_comm f _, conv_const_mul_left, conv_comm g f]

private theorem cpow_add {f : Sites → ℝ} (hf : Summable f) (hn : ∀ x, 0 ≤ f x)
    (n m : ℕ) : cpow f (n + m) = conv (cpow f n) (cpow f m) := by
  induction m with
  | zero => rw [Nat.add_zero, conv_comm]; exact (conv_delta_left _).symm
  | succ m ih =>
    rw [Nat.add_succ, cpow, ih, cpow, conv_assoc (cpow_summable hf hn n).1
      (cpow_summable hf hn m).1 hf (cpow_summable hf hn n).2 (cpow_summable hf hn m).2 hn]

private theorem V_zero_left (p : ℝ) (l : ℕ) : V p 0 l = Jpow l :=
  conv_delta_left _

private theorem V_one_zero (p : ℝ) : V p 1 0 = tau p := by
  rw [V, cpow_one, conv_comm, conv_delta_left]

private theorem conv_V {p : ℝ} (hp : p ∈ Ico (0 : ℝ) pc) (n l m t : ℕ) :
    conv (V p n l) (V p m t) = V p (n + m) (l + t) := by
  have hτ (x : Sites) : 0 ≤ tau p x := measureReal_nonneg
  have ht := (moment_of_nonneg (tau_moment hp) hτ).1
  obtain ⟨hn, hn₀⟩ := cpow_summable ht hτ n
  obtain ⟨hm, hm₀⟩ := cpow_summable ht hτ m
  obtain ⟨hl, hl₀⟩ := cpow_summable J_summable J_nonneg l
  obtain ⟨ht', ht₀⟩ := cpow_summable J_summable J_nonneg t
  simp only [V, Jpow_eq_cpow]
  rw [cpow_add ht hτ n m, cpow_add J_summable J_nonneg l t,
    conv_assoc hn hl (summable_conv hm ht' hm₀ ht₀) hn₀ hl₀ (conv_nonneg hm₀ ht₀),
    ← conv_assoc hl hm ht' hl₀ hm₀ ht₀, conv_comm (cpow J l) (cpow (tau p) m),
    conv_assoc hm hl ht' hm₀ hl₀ ht₀,
    ← conv_assoc hn hm (summable_conv hl ht' hl₀ ht₀) hn₀ hm₀ (conv_nonneg hl₀ ht₀)]

private theorem tau_deriv_estimate {p r : ℝ} (hp : p ∈ Ioo (0 : ℝ) r) (hr : r ∈ Ioo (0 : ℝ) pc)
    (x : Sites) :
    DifferentiableAt ℝ (fun s => tau s x) p ∧
      deriv (fun s => tau s x) p ∈ Icc 0 (20 * V p 2 1 x) := by
  have hr₁ : r < 1 := hr.2.trans_le (spreadPc dd 1).property.2
  have hτ := subcritical_tau_summable hr
  have hd := deletedTau_hasDerivAt_russo hp hr₁ hτ 0 0 0 x
  simp only [deletedTau_diagonal, sub_zero] at hd
  have hmono : Monotone (fun s => tau s x) := fun _ _ h => tau_param_mono h x
  refine ⟨hd.differentiableAt, hmono.deriv_nonneg, ?_⟩
  have hdp : DifferentiableAt ℝ (fun s => deletedTau s 0 0 0 x) p := by
    simpa only [deletedTau_diagonal, sub_zero] using hd.differentiableAt
  simpa only [deletedTau_diagonal, sub_zero] using deletedTau_deriv_le
    ⟨hp.1, hp.2.trans hr₁⟩ (subcritical_tau_summable ⟨hp.1, hp.2.trans hr.2⟩) 0 0 0 x hdp

private structure ControlledKernel (r : ℝ) (f : ℝ → Sites → ℝ) where
  mass : Sites → ℝ
  rate : Sites → ℝ
  mass_nonneg : ∀ x, 0 ≤ mass x
  rate_nonneg : ∀ x, 0 ≤ rate x
  mass_summable : Summable mass
  rate_summable : Summable rate
  bounds : ∀ p ∈ Ioo 0 r, ∀ x, f p x ∈ Icc 0 (mass x) ∧
    DifferentiableAt ℝ (fun s => f s x) p ∧ deriv (fun s => f s x) p ∈ Icc 0 (rate x)

private theorem hasDerivAt_conv_controlled {r : ℝ} {f g : ℝ → Sites → ℝ}
    (F : ControlledKernel r f) (G : ControlledKernel r g) {p : ℝ} (hp : p ∈ Ioo 0 r)
    (x : Sites) :
    HasDerivAt (fun s => conv (f s) (g s) x)
      (conv (fun y => deriv (fun s => f s y) p) (g p) x +
        conv (f p) (fun y => deriv (fun s => g s y) p) x) p := by
  let m₁ (y : Sites) := F.rate (x - y) * G.mass y
  let m₂ (y : Sites) := F.mass (x - y) * G.rate y
  have hm₁ : Summable m₁ := summable_conv_term F.rate_summable G.mass_summable F.rate_nonneg G.mass_nonneg x
  have hm₂ : Summable m₂ := summable_conv_term F.mass_summable G.rate_summable F.mass_nonneg G.rate_nonneg x
  let f' (y : Sites) (s : ℝ) := deriv (fun t => f t y) s
  let g' (y : Sites) (s : ℝ) := deriv (fun t => g t y) s
  have hterm₁ (y : Sites) (s : ℝ) (hs : s ∈ Ioo 0 r) : f' (x - y) s * g s y ∈ Icc 0 (m₁ y) := by
    have hf := (F.bounds s hs (x - y)).2.2
    have hg := (G.bounds s hs y).1
    exact ⟨mul_nonneg hf.1 hg.1, mul_le_mul hf.2 hg.2 hg.1 (F.rate_nonneg _)⟩
  have hterm₂ (y : Sites) (s : ℝ) (hs : s ∈ Ioo 0 r) : f s (x - y) * g' y s ∈ Icc 0 (m₂ y) := by
    have hf := (F.bounds s hs (x - y)).1
    have hg := (G.bounds s hs y).2.2
    exact ⟨mul_nonneg hf.1 hg.1, mul_le_mul hf.2 hg.2 hg.1 (F.mass_nonneg _)⟩
  have hterm (y : Sites) (s : ℝ) (hs : s ∈ Ioo 0 r) :
      HasDerivAt (fun t => f t (x - y) * g t y)
        (f' (x - y) s * g s y + f s (x - y) * g' y s) s :=
    ((F.bounds s hs (x - y)).2.1.hasDerivAt).mul ((G.bounds s hs y).2.1.hasDerivAt)
  have hstart : Summable (fun y => f p (x - y) * g p y) := by
    have h := summable_conv_term F.mass_summable G.mass_summable F.mass_nonneg G.mass_nonneg x
    exact h.of_nonneg_of_le (fun y => mul_nonneg (F.bounds p hp _).1.1 (G.bounds p hp y).1.1)
        (fun y => mul_le_mul (F.bounds p hp _).1.2 (G.bounds p hp y).1.2
          (G.bounds p hp y).1.1 (F.mass_nonneg _))
  have hD := hasDerivAt_tsum_of_isPreconnected (hm₁.add hm₂) isOpen_Ioo
    (convex_Ioo (0 : ℝ) r).isPreconnected hterm
    (fun y s hs => by
      have h₁ := hterm₁ y s hs
      have h₂ := hterm₂ y s hs
      rw [Real.norm_of_nonneg (add_nonneg h₁.1 h₂.1)]
      exact add_le_add h₁.2 h₂.2) hp hstart hp
  have hsum₁ := hm₁.of_nonneg_of_le (fun y => (hterm₁ y p hp).1) (fun y => (hterm₁ y p hp).2)
  have hsum₂ := hm₂.of_nonneg_of_le (fun y => (hterm₂ y p hp).1) (fun y => (hterm₂ y p hp).2)
  rw [hsum₁.tsum_add hsum₂] at hD
  exact hD

private def controlled_conv {r : ℝ} {f g : ℝ → Sites → ℝ}
    (F : ControlledKernel r f) (G : ControlledKernel r g) :
    ControlledKernel r (fun p => conv (f p) (g p)) where
  mass := conv F.mass G.mass
  rate := conv F.rate G.mass + conv F.mass G.rate
  mass_nonneg := conv_nonneg F.mass_nonneg G.mass_nonneg
  rate_nonneg x := add_nonneg (conv_nonneg F.rate_nonneg G.mass_nonneg x)
    (conv_nonneg F.mass_nonneg G.rate_nonneg x)
  mass_summable := summable_conv F.mass_summable G.mass_summable F.mass_nonneg G.mass_nonneg
  rate_summable := (summable_conv F.rate_summable G.mass_summable F.rate_nonneg G.mass_nonneg).add
    (summable_conv F.mass_summable G.rate_summable F.mass_nonneg G.rate_nonneg)
  bounds p hp x := by
    have hf := fun y => (F.bounds p hp y).1
    have hg := fun y => (G.bounds p hp y).1
    have hf' := fun y => (F.bounds p hp y).2.2
    have hg' := fun y => (G.bounds p hp y).2.2
    have hd := hasDerivAt_conv_controlled F G hp x
    refine ⟨⟨conv_nonneg (fun y => (hf y).1) (fun y => (hg y).1) x,
      conv_mono_nonneg (fun y => (hf y).1) (fun y => (hg y).1) F.mass_summable G.mass_summable
        (fun y => (hf y).2) (fun y => (hg y).2) x⟩, hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact ⟨add_nonneg (conv_nonneg (fun y => (hf' y).1) (fun y => (hg y).1) x)
      (conv_nonneg (fun y => (hf y).1) (fun y => (hg' y).1) x),
      add_le_add
        (conv_mono_nonneg (fun y => (hf' y).1) (fun y => (hg y).1) F.rate_summable G.mass_summable
          (fun y => (hf' y).2) (fun y => (hg y).2) x)
        (conv_mono_nonneg (fun y => (hf y).1) (fun y => (hg' y).1) F.mass_summable G.rate_summable
          (fun y => (hf y).2) (fun y => (hg' y).2) x)⟩

private def controlled_tau {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) pc) : ControlledKernel r tau where
  mass := tau r
  rate x := 20 * V r 2 1 x
  mass_nonneg _ := measureReal_nonneg
  rate_nonneg x := mul_nonneg (by norm_num) (V_nonneg _ _ _ x)
  mass_summable := subcritical_tau_summable hr
  rate_summable := ((moment_of_nonneg (V_moment ⟨hr.1.le, hr.2⟩ 2 1) (V_nonneg r 2 1)).1).mul_left _
  bounds p hp x := by
    obtain ⟨hd, h⟩ := tau_deriv_estimate hp hr x
    exact ⟨⟨measureReal_nonneg, tau_param_mono hp.2.le x⟩, hd, h.1,
      h.2.trans (mul_le_mul_of_nonneg_left
        (V_two_one_mono hp.2.le (subcritical_tau_summable hr) x) (by norm_num))⟩

private def controlled_w2 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) pc) : ControlledKernel r w2 where
  mass := w2 r
  rate x := 20 * (normsq x * V r 2 1 x)
  mass_nonneg := w2_nonneg r
  rate_nonneg x := mul_nonneg (by norm_num) (mul_nonneg (normsq_nonneg x) (V_nonneg _ _ _ x))
  mass_summable := (moment_of_nonneg (tau_moment ⟨hr.1.le, hr.2⟩) (fun _ => measureReal_nonneg)).2
  rate_summable := ((moment_of_nonneg (V_moment ⟨hr.1.le, hr.2⟩ 2 1) (V_nonneg r 2 1)).2).mul_left _
  bounds p hp x := by
    have h := (controlled_tau hr).bounds p hp x
    have hd := h.2.1.hasDerivAt.const_mul (normsq x)
    refine ⟨⟨w2_nonneg p x, mul_le_mul_of_nonneg_left h.1.2 (normsq_nonneg x)⟩,
      hd.differentiableAt, ?_⟩
    show deriv (fun s => normsq x * tau s x) p ∈ _
    rw [hd.deriv]
    exact ⟨mul_nonneg (normsq_nonneg x) h.2.2.1,
      (mul_le_mul_of_nonneg_left h.2.2.2 (normsq_nonneg x)).trans_eq (by simp [controlled_tau]; ring)⟩

private def controlled_const (r : ℝ) (f : Sites → ℝ) (hs : Summable f) (hn : ∀ x, 0 ≤ f x) :
    ControlledKernel r (fun _ => f) where
  mass := f
  rate := 0
  mass_nonneg := hn
  rate_nonneg _ := le_rfl
  mass_summable := hs
  rate_summable := summable_zero
  bounds _ _ x := ⟨⟨hn x, le_rfl⟩, (hasDerivAt_const _ _).differentiableAt, by simp⟩

private theorem V_succ_left {p : ℝ} (hp : p ∈ Ico (0 : ℝ) pc) (n l : ℕ) :
    V p (n + 1) l = conv (V p n l) (tau p) := by
  rw [← V_one_zero p, conv_V hp]
  rfl

private def controlled_V {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) pc) (n l : ℕ) :
    ControlledKernel r (fun p => V p n l) := by
  have hs : ∀ m, Summable (Jpow m) ∧ ∀ x, 0 ≤ Jpow m x := by
    intro m
    rw [Jpow_eq_cpow]
    exact cpow_summable J_summable J_nonneg m
  let hτ := controlled_tau hr
  have H (m : ℕ) : ControlledKernel r (fun p => cpow (tau p) m) := by
    induction m with
    | zero => exact controlled_const r (Jpow 0) (hs 0).1 (hs 0).2
    | succ m ih => exact controlled_conv ih hτ
  exact controlled_conv (H n) (controlled_const r _ (hs l).1 (hs l).2)

private theorem V_deriv_le {p r : ℝ} (hp : p ∈ Ioo (0 : ℝ) r) (hr : r ∈ Ioo (0 : ℝ) pc)
    (n l : ℕ) (x : Sites) :
    deriv (fun s => V s n l x) p ≤ (20 * n) * V p (n + 1) (l + 1) x := by
  have hp' : p ∈ Ico (0 : ℝ) pc := ⟨hp.1.le, hp.2.trans hr.2⟩
  induction n generalizing x with
  | zero => simp [V_zero_left]
  | succ n ih =>
    have hD := hasDerivAt_conv_controlled (controlled_V hr n l) (controlled_tau hr) hp x
    have he : (fun s => conv (V s n l) (tau s) x) =ᶠ[𝓝 p] fun s => V s (n + 1) l x := by
      filter_upwards [Ioo_mem_nhds hp.1 hp.2] with s hs
      exact (congrFun (V_succ_left ⟨hs.1.le, hs.2.trans hr.2⟩ n l) x).symm
    rw [(hD.congr_of_eventuallyEq he.symm).deriv]
    have hDV (y : Sites) := ((controlled_V hr n l).bounds p hp y).2.2.1
    have hDt (y : Sites) := (tau_deriv_estimate hp hr y).2
    have hs (m t : ℕ) := (moment_of_nonneg (V_moment hp' m t) (V_nonneg p m t)).1
    have hb₁ := conv_mono_nonneg hDV (fun _ => measureReal_nonneg) ((hs (n + 1) (l + 1)).mul_left ((20 : ℝ) * n))
      (subcritical_tau_summable ⟨hp.1, hp'.2⟩) ih (fun _ => le_rfl) x
    have hb₂ := conv_mono_nonneg (V_nonneg p n l) (fun y => (hDt y).1) (hs n l)
      ((hs 2 1).mul_left 20) (fun _ => le_rfl) (fun y => (hDt y).2) x
    rw [conv_const_mul_left, ← V_one_zero p, conv_V hp', Nat.add_zero] at hb₁
    rw [conv_const_mul_right, conv_V hp'] at hb₂
    change conv (fun y => deriv (fun s => V s n l y) p) (tau p) x ≤
      20 * (n : ℝ) * V p (n + 2) (l + 1) x at hb₁
    change conv (V p n l) (fun y => deriv (fun s => tau s y) p) x ≤
      20 * V p (n + 2) (l + 1) x at hb₂
    push_cast
    linarith only [hb₁, hb₂]

/-- [PROVED] The parameter product rule with the pointwise Russo estimate. -/
theorem continuation_spatial_derivative {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc)
    (n l : ℕ) (x : Sites) :
    DifferentiableAt ℝ (fun s => W s n l x) p ∧
    deriv (fun s => W s n l x) p / 20 ≤
      conv (V p n l) (fun y => normsq y * V p 2 1 y) x + n * W p (n + 1) (l + 1) x := by
  obtain ⟨r, hpr, hr⟩ := exists_between hp.2
  have hr' : r ∈ Ioo (0 : ℝ) pc := ⟨hp.1.trans hpr, hr⟩
  have hp' : p ∈ Ioo (0 : ℝ) r := ⟨hp.1, hpr⟩
  have hpi : p ∈ Ico (0 : ℝ) pc := ⟨hp.1.le, hp.2⟩
  let F := controlled_V hr' n l
  let G := controlled_w2 hr'
  have hd := hasDerivAt_conv_controlled F G hp' x
  refine ⟨hd.differentiableAt, ?_⟩
  change deriv (fun s => conv (V s n l) (w2 s) x) p / 20 ≤ _
  rw [hd.deriv]
  have hs (m t : ℕ) := moment_of_nonneg (V_moment hpi m t) (V_nonneg p m t)
  have hw := (moment_of_nonneg (tau_moment hpi) (fun _ => measureReal_nonneg)).2
  have h₁ := conv_mono_nonneg (fun y => (F.bounds p hp' y).2.2.1) (w2_nonneg p)
    ((hs (n + 1) (l + 1)).1.mul_left ((20 : ℝ) * n)) hw
    (V_deriv_le hp' hr' n l) (fun _ => le_rfl) x
  have hW (y : Sites) : deriv (fun s => w2 s y) p ≤ 20 * (normsq y * V p 2 1 y) := by
    obtain ⟨h, hb⟩ := tau_deriv_estimate hp' hr' y
    have hw' := h.hasDerivAt.const_mul (normsq y)
    change deriv (fun s => normsq y * tau s y) p ≤ _
    rw [hw'.deriv]
    simpa only [mul_left_comm (normsq y) 20] using mul_le_mul_of_nonneg_left hb.2 (normsq_nonneg y)
  have h₂ := conv_mono_nonneg (V_nonneg p n l) (fun y => (G.bounds p hp' y).2.2.1)
    (hs n l).1 ((hs 2 1).2.mul_left 20) (fun _ => le_rfl) hW x
  rw [conv_const_mul_left] at h₁
  change conv (fun y => deriv (fun s => V s n l y) p) (w2 p) x ≤
    20 * (n : ℝ) * W p (n + 1) (l + 1) x at h₁
  rw [conv_const_mul_right] at h₂
  change conv (V p n l) (fun y => deriv (fun s => w2 s y) p) x ≤
    20 * conv (V p n l) (fun y => normsq y * V p 2 1 y) x at h₂
  linarith only [add_le_add h₁ h₂]

end ParameterDerivatives

section WeightedFourier

private def russoKernel (p : ℝ) (n l : ℕ) : Sites → ℝ :=
  conv (V p n l) (fun y => normsq y * V p 2 1 y)

private theorem russoKernel_symmetric (p : ℝ) (n l : ℕ) : IsSymmetric (russoKernel p n l) :=
  conv_symmetric (V_symmetric p n l) (fun x σ sign => by
    rw [normsq_symmetric, V_symmetric p 2 1 x σ sign])

private theorem russoKernel_summable {p : ℝ} (hp : p ∈ Ico (0 : ℝ) pc) (n l : ℕ) :
    Summable (fun x => |russoKernel p n l x|) := by
  have h₀ (x : Sites) : 0 ≤ normsq x * V p 2 1 x := mul_nonneg (normsq_nonneg x) (V_nonneg _ _ _ _)
  have hn (x : Sites) : 0 ≤ russoKernel p n l x := conv_nonneg (V_nonneg p n l) h₀ x
  simp only [abs_of_nonneg (hn _)]
  exact summable_conv (moment_of_nonneg (V_moment hp n l) (V_nonneg p n l)).1
    (moment_of_nonneg (V_moment hp 2 1) (V_nonneg p 2 1)).2 (V_nonneg p n l) h₀

private def russoSymbol (u : Frequency → ℝ) (n l : ℕ) (k : Frequency) : ℝ :=
  -laplacian (fun ξ => u ξ ^ 2 * stepSymbol ξ) k * u k ^ n * stepSymbol k ^ l

private theorem russoKernel_fourier {p : ℝ} (hp : p ∈ Ico (0 : ℝ) pc) (n l : ℕ) (k : Frequency) :
    fourier (fun x => (russoKernel p n l x : ℂ)) k =
      (russoSymbol (fourierReal (tau p)) n l k : ℂ) := by
  let w (x : Sites) := normsq x * V p 2 1 x
  have hw : Summable (fun x => |w x|) := by
    simpa only [w, abs_mul, abs_of_nonneg (normsq_nonneg _)] using (V_moment hp 2 1).2
  have he : ∀ x, w (-x) = w x := symmetric_even (fun x σ sign => by
    simp only [w, normsq_symmetric, V_symmetric p 2 1 x σ sign])
  have hv : fourierReal (V p 2 1) = fun k => fourierReal (tau p) k ^ 2 * stepSymbol k := by
    funext ξ
    simpa only [fourierReal, Complex.ofReal_re, pow_one] using congrArg Complex.re (V_fourier hp 2 1 ξ)
  have hd : fourierReal w k = -laplacian (fun k => fourierReal (tau p) k ^ 2 * stepSymbol k) k := by
    rw [← hv]
    exact fourierWeightedLaplacian _ (V_moment hp 2 1).1 (V_moment hp 2 1).2 k
  change fourier (fun x => (conv (V p n l) w x : ℂ)) k = _
  rw [fourierConvolution _ _ (V_moment hp n l).1 hw, V_fourier hp, fourier_of_even he, hd]
  push_cast [russoSymbol]
  ring

/-- [PROVED] The weighted spatial term in Russo's inequality is recovered by
inverse transforming the differentiated product of Fourier symbols. -/
theorem continuation_russo_inversion {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) (n l : ℕ) (x : Sites) :
    conv (V p n l) (fun y => normsq y * V p 2 1 y) x =
      (inverseFourier (fun k => (russoSymbol (fourierReal (tau p)) n l k : ℂ)) x).re := by
  have hpi : p ∈ Ico (0 : ℝ) pc := ⟨hp.1.le, hp.2⟩
  have hi := (fourierInversion (fun x => (russoKernel p n l x : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using russoKernel_summable hpi n l)).2 x
  rw [funext (russoKernel_fourier hpi n l)] at hi
  simpa only [russoKernel, Complex.ofReal_re] using congrArg Complex.re hi.symm

private theorem HasAxisDeriv.mul {i : Fin dd} {f f' g g' : Frequency → ℝ}
    (hf : HasAxisDeriv i f f') (hg : HasAxisDeriv i g g') :
    HasAxisDeriv i (fun k => f k * g k) (fun k => f' k * g k + f k * g' k) := by
  intro k
  change HasDerivAt ((fun t => f (along k i t)) * (fun t => g (along k i t))) _ _
  simpa only [along_zero] using (hf k).mul (hg k)

private theorem HasAxisDeriv.square {i : Fin dd} {f f' : Frequency → ℝ}
    (hf : HasAxisDeriv i f f') :
    HasAxisDeriv i (fun k => f k ^ 2) (fun k => 2 * f k * f' k) := by
  intro k
  convert (hf k).pow 2 using 1
  simp [mul_comm, mul_left_comm]

/-- [PROVED] The Laplacian product rule separates the two leading terms
and the two gradient terms in the continuation integrand. -/
theorem continuation_laplacian_product_rule {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc)
    (k : Frequency) (n l : ℕ) :
    let u := fourierReal (tau p)
    let j := stepSymbol k
    russoSymbol u n l k =
      2 * (-laplacian u k) * u k ^ (n + 1) * j ^ (l + 1) + u k ^ (n + 2) * j ^ (l + 1) -
        2 * u k ^ n * j ^ (l + 1) * (∑ i, coordDeriv i u k ^ 2) -
        4 * u k ^ (n + 1) * j ^ l * (∑ i, coordDeriv i u k * coordDeriv i stepSymbol k) := by
  intro u j
  have hm := tau_moment ⟨hp.1.le, hp.2⟩
  have hfirst (i : Fin dd) : coordDeriv i (fun ξ => u ξ ^ 2 * stepSymbol ξ) =
      fun ξ => 2 * u ξ * coordDeriv i u ξ * stepSymbol ξ +
        u ξ ^ 2 * coordDeriv i stepSymbol ξ :=
    (((fourier_axis_deriv hm i).of_coord.square).mul (step_axis_deriv i).of_coord).eq_coord
  have hsecond (i : Fin dd) : coordDeriv i (coordDeriv i (fun ξ => u ξ ^ 2 * stepSymbol ξ)) k =
      2 * u k * j * coordDeriv i (coordDeriv i u) k + 2 * j * coordDeriv i u k ^ 2 +
        4 * u k * (coordDeriv i u k * coordDeriv i stepSymbol k) +
        u k ^ 2 * coordDeriv i (coordDeriv i stepSymbol) k := by
    have hu : HasAxisDeriv i u (coordDeriv i u) := (fourier_axis_deriv hm i).of_coord
    have hu' := (fourier_axis_second hm i).of_coord
    have hj := (step_axis_deriv i).of_coord
    have hj' := (step_axis_second i).of_coord
    rw [hfirst i, ((((hu.const_mul 2).mul hu').mul hj).add (hu.square.mul hj')).eq_coord]
    dsimp only [j]
    ring
  have hΔ : laplacian (fun ξ => u ξ ^ 2 * stepSymbol ξ) k =
      2 * u k * j * laplacian u k + 2 * j * (∑ i, coordDeriv i u k ^ 2) +
        4 * u k * (∑ i, coordDeriv i u k * coordDeriv i stepSymbol k) - u k ^ 2 * j := by
    simp only [laplacian, hsecond, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h := laplacian_step k
    change (∑ i, coordDeriv i (coordDeriv i stepSymbol) k) = -j at h
    rw [h]
    ring
  rw [russoSymbol, hΔ]
  simp only [j, pow_succ]
  ring

end WeightedFourier

section PathMinkowski

open private Jpow_one from MSF10.OdeBlock

private abbrev PathDisplacements := Sites × Sites × Sites

private def pathMass (f g h v : Sites → ℝ) (x : Sites) (z : PathDisplacements) : ℝ :=
  v (x - (z.1 + z.2.1 + z.2.2)) * (f z.1 * (g z.2.1 * h z.2.2))

private theorem summable_pathMass {f g h v : Sites → ℝ} (hf : Summable f) (hg : Summable g)
    (hh : Summable h) (hv : Summable v) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hh₀ : ∀ x, 0 ≤ h x) (hv₀ : ∀ x, 0 ≤ v x) (x : Sites) :
    Summable (pathMass f g h v x) := by
  have hs := hf.mul_of_nonneg (hg.mul_of_nonneg hh hg₀ hh₀) hf₀
    (fun z => mul_nonneg (hg₀ z.1) (hh₀ z.2))
  apply (hs.mul_left (∑' y, v y)).of_nonneg_of_le
  · intro z
    exact mul_nonneg (hv₀ _) (mul_nonneg (hf₀ _) (mul_nonneg (hg₀ _) (hh₀ _)))
  · intro z
    exact mul_le_mul_of_nonneg_right (hv.le_tsum _ (fun y _ => hv₀ y))
      (mul_nonneg (hf₀ _) (mul_nonneg (hg₀ _) (hh₀ _)))

private theorem pathMass_sum {f g h v : Sites → ℝ} (hf : Summable f) (hg : Summable g)
    (hh : Summable h) (hv : Summable v) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hh₀ : ∀ x, 0 ≤ h x) (hv₀ : ∀ x, 0 ≤ v x) (x : Sites) :
    (∑' z, pathMass f g h v x z) = conv (conv (conv v h) g) f x := by
  have hn (z : PathDisplacements) : 0 ≤ pathMass f g h v x z :=
    mul_nonneg (hv₀ _) (mul_nonneg (hf₀ _) (mul_nonneg (hg₀ _) (hh₀ _)))
  have hs := summable_pathMass hf hg hh hv hf₀ hg₀ hh₀ hv₀ x
  have hrow := ((summable_prod_of_nonneg hn).mp hs).1
  rw [hs.tsum_prod' hrow, conv]
  apply tsum_congr
  intro a
  have hc := ((summable_prod_of_nonneg (fun z : Sites × Sites => hn (a, z))).mp (hrow a)).1
  rw [(hrow a).tsum_prod' hc, conv, ← tsum_mul_right]
  apply tsum_congr
  intro b
  rw [conv, ← tsum_mul_right, ← tsum_mul_right]
  apply tsum_congr
  intro c
  simp only [pathMass, sub_add_eq_sub_sub]
  ring

private theorem normsq_J (x : Sites) : normsq x * J x = J x := by
  by_cases hx : spreadAdj 1 (0 : Sites) x
  · have hnorm : normsq x = 1 := by
      obtain ⟨i, m, (rfl | rfl), rfl⟩ := unitStep_iff_signed.mp hx <;>
        simp [normsq, Pi.single_apply, apply_ite]
    rw [hnorm, one_mul]
  · simp [J, hx]

private theorem weighted_displacement_triangle {ι : Type*} (w : ι → ℝ) (hw : ∀ z, 0 ≤ w z)
    (a b c : ι → Sites) (ha : Summable (fun z => w z * normsq (a z)))
    (hb : Summable (fun z => w z * normsq (b z))) (hc : Summable (fun z => w z * normsq (c z))) :
    Summable (fun z => w z * normsq (a z + b z + c z)) ∧
      (∑' z, w z * normsq (a z + b z + c z)) ≤
        (Real.sqrt (∑' z, w z * normsq (a z)) + Real.sqrt (∑' z, w z * normsq (b z)) +
          Real.sqrt (∑' z, w z * normsq (c z))) ^ 2 := by
  let embed (f : ι → Sites) (z : ι) : EuclideanSpace ℝ (Fin dd) :=
    WithLp.toLp 2 (fun i => Real.sqrt (w z) * (f z i : ℝ))
  have hnorm (f : ι → Sites) (z : ι) : ‖embed f z‖ ^ 2 = w z * normsq (f z) := by
    simp only [EuclideanSpace.real_norm_sq_eq, embed, normsq, mul_pow,
      Real.sq_sqrt (hw z), Finset.mul_sum]
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have htwo' : 0 < (2 : ℝ≥0∞).toReal := by rw [htwo]; norm_num
  have hpow (x : ℝ) : x ^ ((2 : ℝ≥0∞).toReal) = x ^ (2 : ℕ) := by
    rw [htwo, ← Real.rpow_natCast]
    rfl
  have hmem {f : ι → Sites} (hf : Summable (fun z => w z * normsq (f z))) :
      Memℓp (embed f) 2 := by
    apply (memℓp_gen_iff htwo').2
    exact hf.congr fun z => ((hpow (‖embed f z‖)).trans (hnorm f z)).symm
  let A : lp (fun _ : ι => EuclideanSpace ℝ (Fin dd)) 2 := ⟨embed a, hmem ha⟩
  let B : lp (fun _ : ι => EuclideanSpace ℝ (Fin dd)) 2 := ⟨embed b, hmem hb⟩
  let C : lp (fun _ : ι => EuclideanSpace ℝ (Fin dd)) 2 := ⟨embed c, hmem hc⟩
  have hpoint (z : ι) : (A + B + C) z = embed (fun z => a z + b z + c z) z := by
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply]
    apply WithLp.ofLp_injective
    funext i
    change Real.sqrt (w z) * (a z i : ℝ) + Real.sqrt (w z) * (b z i : ℝ) +
      Real.sqrt (w z) * (c z i : ℝ) = Real.sqrt (w z) * ((a z + b z + c z) i : ℝ)
    push_cast [Pi.add_apply]
    ring
  have hsq (F : lp (fun _ : ι => EuclideanSpace ℝ (Fin dd)) 2) :
      ‖F‖ ^ 2 = ∑' z, ‖F z‖ ^ 2 := by
    simpa only [hpow] using lp.norm_rpow_eq_tsum htwo' F
  have hnorm' (f : ι → Sites) (hf : Summable (fun z => w z * normsq (f z))) :
      ‖(⟨embed f, hmem hf⟩ : lp (fun _ : ι => EuclideanSpace ℝ (Fin dd)) 2)‖ =
        Real.sqrt (∑' z, w z * normsq (f z)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    congr 1
    exact tsum_congr (hnorm f)
  have hsum : Summable (fun z => w z * normsq (a z + b z + c z)) := by
    have hs := (lp.memℓp (A + B + C)).summable htwo'
    have he (z : ι) : ‖(A + B + C) z‖ ^ ((2 : ℝ≥0∞).toReal) =
        w z * normsq (a z + b z + c z) := by
      rw [hpoint, hpow]
      exact hnorm (fun z => a z + b z + c z) z
    exact hs.congr he
  refine ⟨hsum, ?_⟩
  have htriangle : ‖A + B + C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hs := pow_le_pow_left₀ (norm_nonneg _) htriangle 2
  have heq : (∑' z, ‖(A + B + C) z‖ ^ 2) = ∑' z, w z * normsq (a z + b z + c z) :=
    tsum_congr fun z => by rw [hpoint]; exact hnorm (fun z => a z + b z + c z) z
  rw [hsq, heq, hnorm' a ha, hnorm' b hb, hnorm' c hc] at hs
  exact hs

private def sumDisplacements : PathDisplacements ≃ PathDisplacements where
  toFun z := (z.1 + z.2.1 + z.2.2, z.1, z.2.1)
  invFun z := (z.2.1, z.2.2, z.1 - z.2.1 - z.2.2)
  left_inv z := Prod.ext rfl (Prod.ext rfl (by change _ + _ + _ - _ - _ = _; abel))
  right_inv z := by ext <;> simp

/-- [PROVED] The three displacements in the weighted Russo term have
path integrals of their squared norms equal to the two weighted diagrams
and the single unweighted diagram. Their sum obeys Minkowski's inequality. -/
theorem continuation_russo_minkowski {p : ℝ} (hp : p ∈ Ico (0 : ℝ) pc) (n l : ℕ) (x : Sites) :
    russoKernel p n l x ≤
      (2 * Real.sqrt (W p (n + 1) (l + 1) x) + Real.sqrt (V p (n + 2) (l + 1) x)) ^ 2 := by
  let v := V p n l
  let f := tau p
  let w := pathMass f J f v x
  have hf₀ (y : Sites) : 0 ≤ f y := measureReal_nonneg
  obtain ⟨hf, hf2⟩ := moment_of_nonneg (tau_moment hp) hf₀
  have hv := (moment_of_nonneg (V_moment hp n l) (V_nonneg p n l)).1
  have hw (z : PathDisplacements) : 0 ≤ w z :=
    mul_nonneg (V_nonneg p n l _) (mul_nonneg (hf₀ _) (mul_nonneg (J_nonneg _) (hf₀ _)))
  have hJ : J = V p 0 1 := by rw [V_zero_left, Jpow_one]
  have ea (z : PathDisplacements) : w z * normsq z.1 = pathMass (w2 p) J f v x z := by
    simp only [w, pathMass, w2, f]
    ring
  have eb (z : PathDisplacements) : w z * normsq z.2.1 = w z := by
    calc
      _ = v (x - (z.1 + z.2.1 + z.2.2)) * (f z.1 * ((normsq z.2.1 * J z.2.1) * f z.2.2)) := by
        dsimp only [w, pathMass]
        ring
      _ = _ := by rw [normsq_J]; rfl
  let swap : PathDisplacements ≃ PathDisplacements :=
    ⟨fun z => (z.2.2, z.2.1, z.1), fun z => (z.2.2, z.2.1, z.1), fun _ => rfl, fun _ => rfl⟩
  have es (z : PathDisplacements) : w (swap z) = w z := by
    have h : z.2.2 + z.2.1 + z.1 = z.1 + z.2.1 + z.2.2 := by abel
    dsimp only [w, pathMass, swap, Equiv.coe_fn_mk]
    rw [h]
    ring
  have ec (z : PathDisplacements) : w z * normsq z.2.2 = pathMass (w2 p) J f v x (swap z) := by
    rw [← ea, es]
    rfl
  have ha := summable_pathMass hf2 J_summable hf hv (w2_nonneg p) J_nonneg hf₀ (V_nonneg p n l) x
  have hb := summable_pathMass hf J_summable hf hv hf₀ J_nonneg hf₀ (V_nonneg p n l) x
  have hc := (swap.summable_iff.mpr ha).congr (fun z => (ec z).symm)
  obtain ⟨hs, hbnd⟩ := weighted_displacement_triangle w hw
    (fun z => z.1) (fun z => z.2.1) (fun z => z.2.2)
    (ha.congr fun z => (ea z).symm) (hb.congr fun z => (eb z).symm) hc
  have hCa : (∑' z, w z * normsq z.1) = W p (n + 1) (l + 1) x := by
    simp only [ea]
    rw [pathMass_sum (f := w2 p) (h := f) (v := v) hf2 J_summable hf hv
      (w2_nonneg p) J_nonneg hf₀ (V_nonneg p n l), show f = V p 1 0 from (V_one_zero p).symm, hJ]
    dsimp only [v]
    rw [conv_V hp, conv_V hp]
    rfl
  have hCb : (∑' z, w z * normsq z.2.1) = V p (n + 2) (l + 1) x := by
    simp only [eb, w]
    rw [pathMass_sum hf J_summable hf hv hf₀ J_nonneg hf₀ (V_nonneg p n l),
      ← V_one_zero p, hJ, conv_V hp, conv_V hp, conv_V hp]
  have hCc : (∑' z, w z * normsq z.2.2) = W p (n + 1) (l + 1) x := by
    rw [tsum_congr ec]
    have he := swap.tsum_eq (pathMass (w2 p) J f v x)
    exact he.trans ((tsum_congr ea).symm.trans hCa)
  have htotal : (∑' z, w z * normsq (z.1 + z.2.1 + z.2.2)) = russoKernel p n l x := by
    let e := sumDisplacements.symm
    let T (z : PathDisplacements) := w z * normsq (z.1 + z.2.1 + z.2.2)
    have heq (z : PathDisplacements) :
        T (e z) = (v (x - z.1) * normsq z.1) * (f z.2.1 * (J z.2.2 * f (z.1 - z.2.1 - z.2.2))) := by
      have h : z.2.1 + z.2.2 + (z.1 - z.2.1 - z.2.2) = z.1 := by abel
      dsimp [T, w, pathMass, e, sumDisplacements]
      rw [h]
      ring
    have hs' : Summable (fun z => T (e z)) := e.summable_iff.mpr hs
    have hn (z : PathDisplacements) : 0 ≤ T (e z) :=
      mul_nonneg (hw _) (normsq_nonneg _)
    have hrow := ((summable_prod_of_nonneg hn).mp hs').1
    change (∑' z, T z) = _
    rw [← e.tsum_eq T, hs'.tsum_prod' hrow]
    unfold russoKernel conv
    apply tsum_congr
    intro y
    have hrow' := ((summable_prod_of_nonneg (fun z : Sites × Sites => hn (y, z))).mp (hrow y)).1
    rw [(hrow y).tsum_prod' hrow']
    change (∑' a : Sites, ∑' b : Sites, T (e (y, a, b))) = _
    simp only [heq, tsum_mul_left]
    have hval : (∑' a : Sites, f a * ∑' b : Sites, J b * f (y - a - b)) = V p 2 1 y := by
      rw [V_two_one_eq, conv_assoc hf hf J_summable hf₀ hf₀ J_nonneg,
        conv_comm f (conv f J), conv]
      apply tsum_congr
      intro a
      rw [conv, mul_comm, tsum_congr (fun b => mul_comm (J b) (f (y - a - b)))]
    rw [hval]
    ring
  rw [htotal, hCa, hCb, hCc] at hbnd
  convert hbnd using 1
  ring

end PathMinkowski

section ContinuationRates

private def gradientIndices (n l : ℕ) : Fin 5 → ℕ × ℕ :=
  ![(n + 1, l + 1), (n + 2, l + 1), (n + 3, l + 1), (n + 1, l), (n + 2, l)]

private def gradientCoefficients (q : QuotientMajorants) (n : ℕ) : Fin 5 → ℝ :=
  let A := QuotientMajorants.A q
  let B := QuotientMajorants.B q
  ![(4 / 10) * q.L ^ n * (B ^ 2 * q.K ^ 2),
    (4 / 10) * q.L ^ n * (2 * B * q.M * A * q.K ^ 3),
    (4 / 10) * q.L ^ n * (q.M ^ 2 * A ^ 2 * q.K ^ 4),
    (8 / 10) * q.L ^ (n + 1) * (B * q.K),
    (8 / 10) * q.L ^ (n + 1) * (q.M * A * q.K ^ 2)]

private theorem fourierRate_expansion (q : QuotientMajorants) (Q : Sites → ℕ → ℕ → ℝ)
    (n l : ℕ) (x : Sites) :
    fourierRate q Q n l x =
      ((n : ℝ) + 2) * weightedMajorant q Q (n + 1) (l + 1) x +
        unweightedMajorant q Q (n + 2) (l + 1) x +
        ∑ i, gradientCoefficients q n i * Q x (gradientIndices n l i).1 (gradientIndices n l i).2 := by
  simp [fourierRate, gradientIndices, gradientCoefficients, Fin.sum_univ_succ]
  ring

private theorem gradient_terms_bound {p : ℝ} {data : QuotientData} {q : QuotientMajorants}
    (hp : p ∈ Ico (0 : ℝ) pc) (h : data.ValidAt q p)
    (n l : ℕ) (k : Frequency) (hk : k ∈ torusBox) (hk0 : k ≠ 0) :
    let u := fourierReal (tau p)
    let j := stepSymbol k
    |-(2 * u k ^ n * j ^ (l + 1) * (∑ i, coordDeriv i u k ^ 2)) -
      4 * u k ^ (n + 1) * j ^ l * (∑ i, coordDeriv i u k * coordDeriv i stepSymbol k)| ≤
      ∑ i, gradientCoefficients q n i * greenAbsPower (gradientIndices n l i).1 (gradientIndices n l i).2 k := by
  intro u j
  let g := greenSymbol k
  let A := QuotientMajorants.A q
  let B := QuotientMajorants.B q
  let T := B * q.K * g + q.M * A * q.K ^ 2 * g ^ 2
  obtain ⟨ha, hb, hrF, hrΦ, hM, hK, hL⟩ := majorants_nonneg h
  have hg : 0 ≤ g := green_nonneg k
  have hA : 0 ≤ A := add_nonneg ha hrF
  have hB : 0 ≤ B := add_nonneg hb hrΦ
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hj : 0 ≤ 1 - j := sub_nonneg.mpr (stepSymbol_le_one k)
  have hg0 : g ≠ 0 := by
    intro hg'
    have hd := h.2.2.2.2.2.2 k hk hk0
    change greenSymbol k = 0 at hg'
    simp only [hg', mul_zero] at hd
    exact (not_le_of_gt hd.2.2.1) hd.2.2.2
  have hjg : 1 - j = g⁻¹ := by simp [g, greenSymbol, j]
  have hdu := ((quotient_pointwise hp h).2 k hk hk0).1
  have h₁ : (∑ i, coordDeriv i u k ^ 2) ≤ T ^ 2 * ((2 / 10) * (1 - j)) := by
    calc
      _ ≤ ∑ i, T ^ 2 * coordDeriv i stepSymbol k ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := pow_le_pow_left₀ (abs_nonneg _) (hdu i) 2
        change |coordDeriv i u k| ^ 2 ≤ (|coordDeriv i stepSymbol k| * T) ^ 2 at hi
        simpa only [mul_pow, sq_abs, mul_comm (T ^ 2)] using hi
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (step_gradient_bound k) (sq_nonneg _)
  have h₂ : |∑ i, coordDeriv i u k * coordDeriv i stepSymbol k| ≤ T * ((2 / 10) * (1 - j)) := by
    calc
      _ ≤ ∑ i, |coordDeriv i u k| * |coordDeriv i stepSymbol k| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
          (fun i => coordDeriv i u k * coordDeriv i stepSymbol k) Finset.univ
      _ ≤ ∑ i, T * coordDeriv i stepSymbol k ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := mul_le_mul_of_nonneg_right (hdu i) (abs_nonneg (coordDeriv i stepSymbol k))
        change |coordDeriv i u k| * |coordDeriv i stepSymbol k| ≤
          |coordDeriv i stepSymbol k| * T * |coordDeriv i stepSymbol k| at hi
        rwa [mul_comm |coordDeriv i stepSymbol k| T, mul_assoc, ← pow_two, sq_abs] at hi
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (step_gradient_bound k) hT
  have hsum : 0 ≤ ∑ i, coordDeriv i u k ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ 2 * |u k ^ n * j ^ (l + 1)| * (∑ i, coordDeriv i u k ^ 2) +
        4 * |u k ^ (n + 1) * j ^ l| * |∑ i, coordDeriv i u k * coordDeriv i stepSymbol k| := by
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans_eq ?_
      simp only [abs_neg, abs_mul, abs_pow, abs_of_nonneg hsum,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      ring
    _ ≤ 2 * (q.L ^ n * greenAbsPower n (l + 1) k) * (T ^ 2 * ((2 / 10) * (1 - j))) +
        4 * (q.L ^ (n + 1) * greenAbsPower (n + 1) l k) * (T * ((2 / 10) * (1 - j))) := by
      have h₃ := abs_symbol_power h n (l + 1) hk hk0
      have h₄ := abs_symbol_power h (n + 1) l hk hk0
      gcongr <;> dsimp only [greenAbsPower] <;> positivity
    _ = _ := by
      rw [hjg]
      simp [gradientCoefficients, gradientIndices, Fin.sum_univ_succ, greenAbsPower, g, T, A, B]
      simp only [pow_succ]
      field_simp [show greenSymbol k ≠ 0 from hg0]
      ring

private theorem russo_fourier_bound {p : ℝ} {data : QuotientData} {q : QuotientMajorants}
    (hp : p ∈ Ioo (0 : ℝ) pc) (h : data.ValidAt q p)
    (Q : Sites → ℕ → ℕ → ℝ) (n l : ℕ) (x : Sites) (hb : rateOrbitBounds Q n l x) :
    russoKernel p n l x ≤ 2 * W p (n + 1) (l + 1) x + V p (n + 2) (l + 1) x +
      ∑ i, gradientCoefficients q n i * Q x (gradientIndices n l i).1 (gradientIndices n l i).2 := by
  have hpi : p ∈ Ico (0 : ℝ) pc := ⟨hp.1.le, hp.2⟩
  let u := fourierReal (tau p)
  let vW (k : Frequency) := -laplacian u k * (u k ^ (n + 1) * stepSymbol k ^ (l + 1))
  let vV (k : Frequency) := u k ^ (n + 2) * stepSymbol k ^ (l + 1)
  let vR := russoSymbol u n l
  let E (k : Frequency) := vR k - 2 * vW k - vV k
  obtain ⟨hR, hRx⟩ := inverse_orbit (russoKernel_summable hpi n l) (russoKernel_symmetric p n l)
    vR (russoKernel_fourier hpi n l) x
  obtain ⟨hW, hWx⟩ := inverse_orbit (W_summable hpi (n + 1) (l + 1))
    (W_symmetric p (n + 1) (l + 1)) vW (W_fourier hpi (n + 1) (l + 1)) x
  obtain ⟨hV, hVx⟩ := inverse_orbit (V_moment hpi (n + 2) (l + 1)).1
    (V_symmetric p (n + 2) (l + 1)) vV (V_fourier hpi (n + 2) (l + 1)) x
  have hEI : Integrable E torusMeasure := (hR.sub (hW.const_mul 2)).sub hV
  let I (i : Fin 5) (k : Frequency) :=
    greenAbsPower (gradientIndices n l i).1 (gradientIndices n l i).2 k * |orbitCos x k|
  have hOrbit (i : Fin 5) : OrbitBound Q x (gradientIndices n l i).1 (gradientIndices n l i).2 := by
    obtain ⟨b₁, b₂, b₃, b₄, b₅, _⟩ := hb
    fin_cases i <;> first | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact b₅
  have hI (i : Fin 5) : Integrable (I i) torusMeasure := (orbitBound_integral (hOrbit i)).1
  have hIB (i : Fin 5) : torusIntegral (I i) ≤
      Q x (gradientIndices n l i).1 (gradientIndices n l i).2 := (orbitBound_integral (hOrbit i)).2
  let C := gradientCoefficients q n
  obtain ⟨ha, hb', hrF, hrΦ, hM, hK, hL⟩ := majorants_nonneg h
  have hA : 0 ≤ QuotientMajorants.A q := add_nonneg ha hrF
  have hB : 0 ≤ QuotientMajorants.B q := add_nonneg hb' hrΦ
  have hC (i : Fin 5) : 0 ≤ C i := by
    fin_cases i <;> simp [C, gradientCoefficients] <;> positivity
  have hE (k : Frequency) : E k =
      -(2 * u k ^ n * stepSymbol k ^ (l + 1) * (∑ i, coordDeriv i u k ^ 2)) -
        4 * u k ^ (n + 1) * stepSymbol k ^ l * (∑ i, coordDeriv i u k * coordDeriv i stepSymbol k) := by
    dsimp only [E, vR, vW, vV]
    rw [continuation_laplacian_product_rule hp k n l]
    ring
  have hbound : torusIntegral (fun k => E k * orbitCos x k) ≤ ∑ i,
      C i * Q x (gradientIndices n l i).1 (gradientIndices n l i).2 := by
    have hsum := integrable_finsetSum (μ := torusMeasure) Finset.univ (fun i _ => (hI i).const_mul (C i))
    refine (integral_mono_ae (integrable_orbit_mul hEI x) hsum ?_).trans ?_
    · filter_upwards [ae_mem_torus_punctured] with k hk
      calc
        _ ≤ |E k| * |orbitCos x k| := by simpa only [abs_mul] using le_abs_self (E k * orbitCos x k)
        _ ≤ (∑ i, C i * greenAbsPower (gradientIndices n l i).1 (gradientIndices n l i).2 k)
              * |orbitCos x k| := by
          rw [hE]
          exact mul_le_mul_of_nonneg_right (gradient_terms_bound hpi h n l k hk.1 hk.2) (abs_nonneg _)
        _ = _ := by simp [I, Finset.sum_mul, mul_assoc]
    · rw [integral_finsetSum _ (fun i _ => (hI i).const_mul (C i))]
      simp only [integral_const_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hIB i) (hC i)
  let w (v : Frequency → ℝ) (k : Frequency) := v k * orbitCos x k
  have hEI' : w E = fun k => (w vR k - 2 * w vW k) - w vV k := by
    funext k
    simp only [w, E]
    ring
  have hRI : Integrable (w vR) torusMeasure := integrable_orbit_mul hR x
  have hWI : Integrable (w vW) torusMeasure := integrable_orbit_mul hW x
  have hVI : Integrable (w vV) torusMeasure := integrable_orbit_mul hV x
  have hRWI : Integrable (fun k => w vR k - 2 * w vW k) torusMeasure := hRI.sub (hWI.const_mul 2)
  change torusIntegral (w E) ≤ _ at hbound
  rw [hEI', torusIntegral, integral_sub hRWI hVI,
    integral_sub hRI (hWI.const_mul 2), integral_const_mul] at hbound
  change torusIntegral (w vR) - 2 * torusIntegral (w vW) - torusIntegral (w vV) ≤ _ at hbound
  rw [← hRx, ← hWx, ← hVx] at hbound
  linarith only [hbound]

private theorem continuation_rates {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc)
    (data : QuotientData) (q : QuotientMajorants) (h : data.ValidAt q p)
    (Q : Sites → ℕ → ℕ → ℝ) (n l : ℕ) (x : Sites) (hb : rateOrbitBounds Q n l x) :
    deriv (fun s => W s n l x) p / 20 ≤ fourierRate q Q n l x ∧
      deriv (fun s => W s n l x) p / 20 ≤ spatialRate q Q n l x := by
  have hpi : p ∈ Ico (0 : ℝ) pc := ⟨hp.1.le, hp.2⟩
  have ⟨_, _, h₁, h₂, h₃, h₄⟩ := hb
  have hU := (quotient_majorants hpi h Q (n + 1) (l + 1) x h₁ h₂ h₃ h₄).1
  have hP := quotient_unweighted hpi h h₂
  have hRusso := (continuation_spatial_derivative hp n l x).2
  change _ ≤ russoKernel p n l x + n * W p (n + 1) (l + 1) x at hRusso
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  constructor
  · rw [fourierRate_expansion]
    have hR := russo_fourier_bound hp h Q n l x hb
    linarith only [hRusso, hR, hP, mul_le_mul_of_nonneg_left hU (show 0 ≤ (n : ℝ) + 2 by positivity)]
  · refine (hRusso.trans (add_le_add (continuation_russo_minkowski hpi n l x)
      (mul_le_mul_of_nonneg_left hU hn))).trans ?_
    unfold spatialRate
    have h₀ : 0 ≤ 2 * Real.sqrt (W p (n + 1) (l + 1) x) + Real.sqrt (V p (n + 2) (l + 1) x) :=
      add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    exact add_le_add (pow_le_pow_left₀ h₀
      (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hU) (by norm_num))
        (Real.sqrt_le_sqrt hP)) _) le_rfl

/-- [PROVED] Both parameter derivative estimates and their integrated minimum
hold with the orbit bounds in the stated continuation hypothesis. -/
theorem claim13_proved : claim13 := by
  refine ⟨fun p hp n l x => continuation_spatial_derivative hp n l x,
    fun p hp n l x => continuation_russo_inversion hp n l x,
    fun p hp k _ n l => continuation_laplacian_product_rule hp k n l,
    fun p hp data q h Q n l x hb => continuation_rates hp data q h Q n l x hb, ?_⟩
  intro a p hap hp q h Q n l x hb
  have hle := increment_le_of_hasDerivAt (f := fun s => W s n l x)
    (C := 20 * min (fourierRate q Q n l x) (spatialRate q Q n l x)) hap (fun s hs => by
      obtain ⟨data, hd⟩ := h s hs
      have hps := hp hs
      have hrate := continuation_rates hps data q hd Q n l x hb
      have hmin := le_min hrate.1 hrate.2
      exact ⟨_, by linarith only [hmin], (continuation_spatial_derivative hps n l x).1.hasDerivAt⟩)
  convert hle using 1
  ring

end ContinuationRates

section OrbitGeometry

open private J_support_sum eOne_adj from MSF10.OdeBlock

private theorem signedPermutation_comp (x : Sites) (σ τ : Equiv.Perm (Fin dd))
    (s t : Fin dd → Bool) :
    signedPermutation (signedPermutation x σ s) τ t =
      signedPermutation x (τ.trans σ) (fun i => xor (s (τ i)) (t i)) := by
  funext i
  cases h₁ : s (τ i) <;> cases h₂ : t i <;> simp [signedPermutation, h₁, h₂]

private theorem signedOrbit_eq_of_mem {x y : Sites} (hy : y ∈ signedOrbit x) :
    signedOrbit y = signedOrbit x := by
  have hsub {a b : Sites} (h : b ∈ signedOrbit a) : signedOrbit b ⊆ signedOrbit a := by
    obtain ⟨σ, s, rfl⟩ := (mem_signedOrbit (x := a) (y := b)).mp h
    intro z hz
    obtain ⟨τ, t, rfl⟩ := mem_signedOrbit.mp hz
    exact mem_signedOrbit.mpr ⟨_, _, (signedPermutation_comp a σ τ s t).symm⟩
  apply Finset.Subset.antisymm (hsub hy) (hsub ?_)
  obtain ⟨σ, s, rfl⟩ := mem_signedOrbit.mp hy
  exact mem_signedOrbit.mpr ⟨σ.symm, fun i => s (σ.symm i), (signedEquiv σ s).left_inv x⟩

private theorem neg_mem_signedOrbit {x y : Sites} (hy : y ∈ signedOrbit x) :
    -y ∈ signedOrbit x := by
  rw [← signedOrbit_eq_of_mem hy]
  exact mem_signedOrbit.mpr ⟨1, fun _ => true, rfl⟩

private theorem latticeL1_signed (x : Sites) (σ : Equiv.Perm (Fin dd)) (s : Fin dd → Bool) :
    latticeL1 (signedPermutation x σ s) = latticeL1 x := by
  unfold latticeL1
  rw [← Equiv.sum_comp σ (fun i => (x i).natAbs)]
  exact Finset.sum_congr rfl fun i _ => by cases hs : s i <;> simp [signedPermutation, hs]

private theorem latticeL1_eq_one_iff_step (x : Sites) : latticeL1 x = 1 ↔ spreadAdj 1 (0 : Sites) x := by
  unfold spreadAdj latticeL1
  simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg]
  omega

private theorem signedOrbit_eOne : signedOrbit eOne = unitSteps dd := by
  ext x
  rw [mem_unitSteps]
  constructor
  · intro hx
    obtain ⟨σ, s, rfl⟩ := mem_signedOrbit.mp hx
    change spreadAdj 1 (0 : Sites) (signedPermutation eOne σ s)
    rw [← latticeL1_eq_one_iff_step, latticeL1_signed, latticeL1_eq_one_iff_step]
    exact eOne_adj
  · intro hx
    obtain ⟨i, m, hm, rfl⟩ := unitStep_iff_signed.mp hx
    have hs (j : Fin dd) : Equiv.swap i 0 j = 0 ↔ j = i := by
      exact ⟨fun h => (Equiv.swap i 0).injective (h.trans (Equiv.swap_apply_left i 0).symm),
        fun h => h ▸ Equiv.swap_apply_left i 0⟩
    apply mem_signedOrbit.mpr
    refine ⟨Equiv.swap i 0, fun _ => decide (m = -1), ?_⟩
    funext j
    rcases hm with rfl | rfl <;>
      by_cases hj : j = i <;> simp [signedPermutation, eOne, basisSite, hs, hj]

/-- [PROVED] The signed orbit cosine at each nearest neighbour is the step symbol. -/
theorem continuation_neighbour_orbit (x : Sites) (hx : latticeL1 x = 1) :
    ∀ k, orbitCos x k = stepSymbol k := by
  intro k
  have hx' : x ∈ signedOrbit eOne := by
    rw [signedOrbit_eOne, mem_unitSteps]
    exact (latticeL1_eq_one_iff_step x).mp hx
  have ho : signedOrbit x = unitSteps dd := (signedOrbit_eq_of_mem hx').trans signedOrbit_eOne
  rw [orbitCos, ho, card_unitSteps, stepSymbol, fourierReal_tsum_cos J_moment.1, J_support_sum]
  norm_num [dd]
  ring

private theorem orbitCos_zero (k : Frequency) : orbitCos 0 k = 1 := by
  have h : signedOrbit (0 : Sites) = {0} := by
    ext y
    rw [Finset.mem_singleton, mem_signedOrbit]
    constructor
    · rintro ⟨σ, s, rfl⟩
      exact (signedEquiv σ s).map_zero
    · rintro rfl
      exact ⟨1, fun _ => false, (signedEquiv 1 (fun _ => false)).map_zero⟩
  simp [orbitCos, h, phase]

private def siteSupport (x : Sites) : Finset (Fin dd) :=
  Finset.univ.filter fun i => x i ≠ 0

private theorem mem_siteSupport {x : Sites} {i : Fin dd} : i ∈ siteSupport x ↔ x i ≠ 0 := by
  simp [siteSupport]

private theorem siteSupport_signed (x : Sites) (σ : Equiv.Perm (Fin dd)) (s : Fin dd → Bool)
    (i : Fin dd) :
    i ∈ siteSupport (signedPermutation x σ s) ↔ σ i ∈ siteSupport x := by
  simp only [mem_siteSupport, signedPermutation]
  cases s i <;> simp

private theorem siteSupport_ncard (x : Sites) :
    (siteSupport x).card = ({i : Fin dd | x i ≠ 0} : Set (Fin dd)).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  exact mem_siteSupport

private theorem signedOrbit_card_support (x : Sites) :
    (10 : ℕ).choose (siteSupport x).card * 2 ^ (siteSupport x).card ≤ (signedOrbit x).card := by
  let k := (siteSupport x).card
  let S := (Finset.univ : Finset (Fin dd)).powersetCard k
  let Code := Σ t : S, (t.val → Bool)
  have ht (t : S) : t.val.card = k := (Finset.mem_powersetCard.mp t.property).2
  have hperm (t : S) : ∃ σ : Equiv.Perm (Fin dd), t.val.map σ.toEmbedding = siteSupport x :=
    Equiv.Perm.exists_map_finset_eq _ _ (ht t)
  let σ (t : S) := (hperm t).choose
  have hs (t : S) (i : Fin dd) : σ t i ∈ siteSupport x ↔ i ∈ t.val := by
    have he : t.val.map (σ t).toEmbedding = siteSupport x := (hperm t).choose_spec
    rw [← he, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  let signs (t : S) (b : t.val → Bool) (i : Fin dd) := if hi : i ∈ t.val then b ⟨i, hi⟩ else false
  let f (z : Code) := signedPermutation x (σ z.1) (signs z.1 z.2)
  have hsupp (z : Code) : siteSupport (f z) = z.1.val := by
    ext i
    exact (siteSupport_signed _ _ _ _).trans (hs _ _)
  let F (z : Code) : signedOrbit x := ⟨f z, mem_signedOrbit.mpr ⟨_, _, rfl⟩⟩
  have hinj : Function.Injective F := by
    intro a b hab
    have hf : f a = f b := congrArg Subtype.val hab
    obtain ⟨t, s⟩ := a
    obtain ⟨u, r⟩ := b
    have he : t = u := Subtype.ext ((hsupp ⟨t, s⟩).symm.trans
      ((congrArg siteSupport hf).trans (hsupp ⟨u, r⟩)))
    subst u
    have hsr : s = r := by
      funext i
      have hi := congrFun hf i.val
      have hn := mem_siteSupport.mp ((hs t i.val).mpr i.property)
      simp only [f, signedPermutation, signs, i.property, dite_true, Subtype.coe_eta] at hi
      cases hsi : s i <;> cases hri : r i <;> simp [hsi, hri] at hi ⊢ <;> omega
    subst r
    rfl
  have hc : Fintype.card Code = (10 : ℕ).choose k * 2 ^ k := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, ht]
    simp [S, Finset.card_powersetCard, dd, Nat.mul_comm]
  change (10 : ℕ).choose k * 2 ^ k ≤ _
  rw [← hc, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective F hinj

/-- [PROVED] With at least two occupied coordinates, the signed orbit has at least 180 sites. -/
theorem continuation_orbit_card {x : Sites}
    (hx : 2 ≤ ({i : Fin dd | x i ≠ 0} : Set (Fin dd)).ncard) :
    180 ≤ (signedOrbit x).card := by
  let k := (siteSupport x).card
  have hlo : 2 ≤ k := by rwa [← siteSupport_ncard] at hx
  have hhi : k ≤ 10 := (siteSupport x).card_le_univ
  have hnum (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 10) : 180 ≤ (10 : ℕ).choose j * 2 ^ j := by
    interval_cases j <;> decide
  exact (hnum k hlo hhi).trans (signedOrbit_card_support x)

end OrbitGeometry

section GreenIntegrals

private theorem integrable_green_power {n : ℕ} (hn : n ≤ 4) :
    Integrable (fun k => greenSymbol k ^ n) torusMeasure := by
  have hI := (integrable_const (16 : ℝ) (μ := torusMeasure)).add (return_integrable_proved.const_mul 4)
  refine hI.mono' (greenSymbol_measurable.pow_const n).aestronglyMeasurable ?_
  filter_upwards [abs_stepSymbol_ae_lt_one] with k hk
  let g := greenSymbol k
  let j := stepSymbol k
  have hg : 0 ≤ g := green_nonneg k
  have hj : 0 < 1 - j := sub_pos.mpr ((le_abs_self j).trans_lt hk)
  change ‖g ^ n‖ ≤ 16 + 4 * (j ^ 2 * g ^ 4)
  rw [Real.norm_of_nonneg (pow_nonneg hg _)]
  by_cases h : j ≤ 1 / 2
  · have hg₂ : g ≤ 2 := (inv_le_iff_one_le_mul₀ hj).2 (by linarith)
    calc
      g ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ hg hg₂ _
      _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hn
      _ ≤ _ := by norm_num; positivity
  · have hg₂ : 2 ≤ g := (le_inv_comm₀ (by norm_num) hj).2 (by norm_num; linarith)
    have hJ : 1 ≤ 4 * j ^ 2 := by
      have h' : (1 / 2 : ℝ) ≤ j := le_of_lt (not_le.mp h)
      nlinarith only [h', sq_nonneg (j - 1 / 2)]
    calc
      g ^ n ≤ g ^ 4 := pow_le_pow_right₀ (by linarith) hn
      _ ≤ (4 * j ^ 2) * g ^ 4 := le_mul_of_one_le_left (pow_nonneg hg _) hJ
      _ ≤ _ := by linarith

private theorem mul_green_power_integrable {n : ℕ} (hn : n ≤ 4) {f : Frequency → ℝ}
    (hf : Measurable f) (hb : ∀ k, |f k| ≤ 1) :
    Integrable (fun k => greenSymbol k ^ n * f k) torusMeasure :=
  (integrable_green_power hn).mul_bdd hf.aestronglyMeasurable
    (Eventually.of_forall fun k => by simpa only [Real.norm_eq_abs] using hb k)

private theorem greenIntegral_cos {n : ℕ} (hn : n ≤ 4) (t : ℕ) (x : Sites) :
    greenIntegral n t x =
      torusIntegral (fun k => greenSymbol k ^ n * stepSymbol k ^ t * Real.cos (phase k x)) := by
  exact inverseFourier_real_eq _ (mul_green_power_integrable hn
    (stepSymbol_continuous.measurable.pow_const t) (fun k => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_stepSymbol_le_one k))) x

private theorem greenIntegral_origin {n : ℕ} (hn : n ≤ 4) (t : ℕ) :
    greenIntegral n t 0 = torusIntegral (fun k => greenSymbol k ^ n * stepSymbol k ^ t) := by
  rw [greenIntegral_cos hn]
  simp [phase]

private theorem integrate_green_product {n : ℕ} (hn : n ≤ 4)
    {f g : Frequency → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ k, 0 ≤ f k) (hg₀ : ∀ k, 0 ≤ g k)
    (hf₁ : ∀ k, f k ≤ 1) (hg₁ : ∀ k, g k ≤ 1) :
    torusIntegral (fun k => greenSymbol k ^ n * (f k * g k)) ≤
      Real.sqrt ((torusIntegral fun k => greenSymbol k ^ n * f k ^ 2) *
        (torusIntegral fun k => greenSymbol k ^ n * g k ^ 2)) := by
  let w (k : Frequency) := Real.sqrt (greenSymbol k ^ n)
  let F (k : Frequency) := w k * f k
  let G (k : Frequency) := w k * g k
  have hw : Measurable w := (greenSymbol_measurable.pow_const n).sqrt
  have hF (k : Frequency) : F k ^ 2 = greenSymbol k ^ n * f k ^ 2 := by
    rw [show F k = w k * f k from rfl, mul_pow, Real.sq_sqrt (pow_nonneg (green_nonneg k) _)]
  have hG (k : Frequency) : G k ^ 2 = greenSymbol k ^ n * g k ^ 2 := by
    rw [show G k = w k * g k from rfl, mul_pow, Real.sq_sqrt (pow_nonneg (green_nonneg k) _)]
  have hFM : MemLp F 2 torusMeasure := by
    apply (memLp_two_iff_integrable_sq (hw.mul hf).aestronglyMeasurable).2
    change Integrable (fun k => F k ^ 2) torusMeasure
    simp only [hF]
    exact mul_green_power_integrable hn (hf.pow_const 2) (fun k => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hf₀ k) (hf₁ k))
  have hGM : MemLp G 2 torusMeasure := by
    apply (memLp_two_iff_integrable_sq (hw.mul hg).aestronglyMeasurable).2
    change Integrable (fun k => G k ^ 2) torusMeasure
    simp only [hG]
    exact mul_green_power_integrable hn (hg.pow_const 2) (fun k => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hg₀ k) (hg₁ k))
  have h₂ : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hCS : (∫ k, F k * G k ∂torusMeasure) ≤
      (∫ k, F k ^ (2 : ℝ) ∂torusMeasure) ^ (1 / (2 : ℝ)) *
        (∫ k, G k ^ (2 : ℝ) ∂torusMeasure) ^ (1 / (2 : ℝ)) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg h₂
    (Eventually.of_forall (fun k => mul_nonneg (Real.sqrt_nonneg _) (hf₀ k)))
    (Eventually.of_forall (fun k => mul_nonneg (Real.sqrt_nonneg _) (hg₀ k)))
    (show MemLp F (ENNReal.ofReal 2) torusMeasure by simpa using hFM)
    (show MemLp G (ENNReal.ofReal 2) torusMeasure by simpa using hGM)
  have hFG (k : Frequency) : F k * G k = greenSymbol k ^ n * (f k * g k) := by
    dsimp only [F, G]
    rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt (pow_nonneg (green_nonneg k) _)]
  have hpow (z : ℝ) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    rfl
  simp only [hFG, hpow, hF, hG, ← Real.sqrt_eq_rpow] at hCS
  unfold torusIntegral
  rw [Real.sqrt_mul (integral_nonneg (fun k => mul_nonneg (pow_nonneg (green_nonneg k) _) (sq_nonneg _)))]
  exact hCS

private theorem abs_step_pow_le_one (k : Frequency) (t : ℕ) : |stepSymbol k| ^ t ≤ 1 :=
  pow_le_one₀ (abs_nonneg _) (abs_stepSymbol_le_one k)

private theorem even_step_power (k : Frequency) (t : ℕ) :
    (|stepSymbol k| ^ t) ^ 2 = stepSymbol k ^ (2 * t) := by
  rw [← pow_mul, Nat.mul_comm t 2, pow_mul, sq_abs, ← pow_mul]

/-- [PROVED] Cauchy–Schwarz bounds the orbit integral by the Green return
coefficient and the squared orbit moment. -/
theorem continuation_green_cauchy_schwarz {n : ℕ} (hn : n ≤ 4) (t : ℕ) (x : Sites) :
    orbitIntegral (greenAbsPower n t) x ≤
      Real.sqrt (greenIntegral n (2 * t) 0 * greenOrbitMoment n x) := by
  have h := integrate_green_product hn (stepSymbol_continuous.measurable.abs.pow_const t)
    (orbitCos_continuous x).measurable.abs (fun _ => pow_nonneg (abs_nonneg _) t)
    (fun _ => abs_nonneg _) (fun k => abs_step_pow_le_one k t) (abs_orbitCos_le_one x)
  simp only [even_step_power, sq_abs] at h
  rw [greenIntegral_origin hn]
  simpa only [orbitIntegral, greenAbsPower, greenOrbitMoment, mul_assoc] using h

/-- [PROVED] The return integral uses the even power directly and bounds each
odd power by Cauchy–Schwarz between the adjacent even powers. -/
theorem continuation_origin_bound {n : ℕ} (hn : n ≤ 4) (t : ℕ) :
    orbitIntegral (greenAbsPower n t) 0 ≤ originOrbitBound n t := by
  simp only [orbitIntegral, orbitCos_zero, abs_one, mul_one, greenAbsPower, originOrbitBound]
  split
  · rename_i ht
    obtain ⟨m, rfl⟩ := ht
    rw [greenIntegral_origin hn, show m + m = 2 * m by omega]
    have he (k : Frequency) : |stepSymbol k| ^ (2 * m) = stepSymbol k ^ (2 * m) := by
      rw [pow_mul, pow_mul, sq_abs]
    simp only [he, le_refl]
  · rename_i ht
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp ht
    have h := integrate_green_product hn (stepSymbol_continuous.measurable.abs.pow_const m)
      (stepSymbol_continuous.measurable.abs.pow_const (m + 1)) (fun _ => pow_nonneg (abs_nonneg _) m)
      (fun _ => pow_nonneg (abs_nonneg _) (m + 1)) (fun k => abs_step_pow_le_one k m)
      (fun k => abs_step_pow_le_one k (m + 1))
    have h₁ : m + (m + 1) = 2 * m + 1 := by omega
    have h₂ : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    simp only [← pow_add, h₁, even_step_power, h₂] at h
    simpa only [Nat.add_sub_cancel, greenIntegral_origin hn] using h

/-- [PROVED] At a nearest neighbour the orbit cosine supplies one additional
step power in the origin majorant. -/
theorem continuation_neighbour_bound {n : ℕ} (hn : n ≤ 4) (t : ℕ) (x : Sites)
    (hx : latticeL1 x = 1) : orbitIntegral (greenAbsPower n t) x ≤ originOrbitBound n (t + 1) := by
  have h := continuation_origin_bound hn (t + 1)
  simpa only [orbitIntegral, greenAbsPower, continuation_neighbour_orbit x hx, orbitCos_zero,
    abs_one, mul_one, pow_succ, mul_assoc] using h

end GreenIntegrals

section GreenMonotonicity

open private J_support_sum torusMeasure_eq from MSF10.OdeBlock

private def lazyStep (x : Sites) : ℝ := (Jpow 0 x + J x) / 2

private theorem delta_nonneg (x : Sites) : 0 ≤ Jpow 0 x := by simp [Jpow]; split <;> norm_num

private theorem delta_summable : Summable (Jpow 0) := (cpow_summable J_summable J_nonneg 0).1

private theorem lazyStep_nonneg (x : Sites) : 0 ≤ lazyStep x :=
  div_nonneg (add_nonneg (delta_nonneg x) (J_nonneg x)) (by norm_num)

private theorem lazyStep_summable : Summable lazyStep := (delta_summable.add J_summable).div_const _

private theorem lazyStep_symmetric : IsSymmetric lazyStep := by
  intro x σ s
  have hd := cpow_symmetric J_symmetric 0 x σ s
  change Jpow 0 (signedPermutation x σ s) = Jpow 0 x at hd
  simp only [lazyStep, hd, J_symmetric x σ s]

private def lazySymbol (k : Frequency) : ℝ := (1 + stepSymbol k) / 2

private theorem lazyStep_fourier (k : Frequency) :
    fourier (fun x => (lazyStep x : ℂ)) k = (lazySymbol k : ℂ) := by
  have hδ : fourier (fun x => (Jpow 0 x : ℂ)) k = 1 := by
    rw [fourier, tsum_eq_single 0]
    · simp [Jpow, character, phase]
    · intro x hx
      simp [Jpow, hx]
  have hδsum := (fourier_summable (f := fun x => (Jpow 0 x : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_of_nonneg (delta_nonneg _)] using delta_summable) k).of_norm
  have hJs := (fourier_summable (f := fun x => (J x : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_of_nonneg (J_nonneg _)] using J_summable) k).of_norm
  have he (x : Sites) : (lazyStep x : ℂ) * character k x =
      ((Jpow 0 x : ℂ) * character k x + (J x : ℂ) * character k x) / 2 := by
    push_cast [lazyStep]
    ring
  simp only [fourier, he, tsum_div_const, hδsum.tsum_add hJs]
  change (fourier (fun x => (Jpow 0 x : ℂ)) k + fourier (fun x => (J x : ℂ)) k) / (2 : ℂ) = _
  rw [hδ, fourier_of_even J_neg]
  push_cast [lazySymbol, stepSymbol]
  rfl

private theorem conv_lazyStep (f : Sites → ℝ) (x : Sites) :
    conv f lazyStep x = f x / 2 +
      (∑ i : Fin dd, (f (x - basisSite i) + f (x + basisSite i))) / 40 := by
  have hδ : Summable (fun y => f (x - y) * Jpow 0 y) :=
    summable_of_ne_finset_zero (s := {0}) (fun y hy => by
      simp [Jpow, (show y ≠ 0 by simpa using hy)])
  have hj : Summable (fun y => f (x - y) * J y) :=
    summable_of_ne_finset_zero (s := unitSteps dd) fun y hy => by
      have h : ¬ spreadAdj 1 (0 : Sites) y := fun h => hy (mem_unitSteps.mpr h)
      simp [J, h]
  simp only [conv, lazyStep, ← mul_div_assoc, mul_add, tsum_div_const, hδ.tsum_add hj]
  have hzero : (∑' y, f (x - y) * Jpow 0 y) = f x := by
    change conv f (Jpow 0) x = f x
    rw [conv_comm, conv_delta_left]
  rw [hzero]
  have hterm (y : Sites) : f (x - y) * J y = J y * f (x - y) := mul_comm _ _
  simp only [hterm]
  rw [J_support_sum]
  have hh (f : Bool → ℝ) : (∑ b, f b) = f true + f false := by
    rw [show (Finset.univ : Finset Bool) = {true, false} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [unitSteps, Finset.sum_map, ← Finset.univ_product_univ, Finset.sum_product,
    Function.Embedding.coeFn_mk, signedStep, hh, Bool.false_eq_true, ite_false, ite_true]
  have he (i : Fin dd) : x - Pi.single i (-1 : ℤ) = x + basisSite i := by
    rw [sub_eq_add_neg, ← Pi.single_neg, neg_neg, basisSite]
  simp only [he, basisSite]
  ring

private def CoordinateDecreasing (f : Sites → ℝ) : Prop :=
  ∀ i x, 0 ≤ x i → f (x + basisSite i) ≤ f x

private theorem lazyStep_preserves_decreasing {f : Sites → ℝ} (hf : CoordinateDecreasing f)
    (hs : IsSymmetric f) : CoordinateDecreasing (conv f lazyStep) := by
  intro i x hx
  let e := basisSite i
  have hE : e i = 1 := by simp [e, basisSite]
  have h₁ := hf i x hx
  have h₂ : f ((x + e) + e) ≤ f (x + e) := hf i (x + e) (by simp only [Pi.add_apply, hE]; omega)
  have h₃ : f x - f (x - e) ≤ f x - f (x + e) := by
    by_cases hz : x i = 0
    · have he : signedPermutation (x - e) 1 (fun j => decide (j = i)) = x + e := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [signedPermutation, e, basisSite, hz]
        · simp [signedPermutation, hj, e, basisSite]
      rw [← he, hs (x - e) 1 (fun j => decide (j = i))]
    · have hh := hf i (x - e) (by simp only [Pi.sub_apply, hE]; omega)
      rw [sub_add_cancel] at hh
      linarith
  have hrest :
      (∑ j ∈ Finset.univ.erase i, (f ((x + e) - basisSite j) + f ((x + e) + basisSite j))) ≤
        ∑ j ∈ Finset.univ.erase i, (f (x - basisSite j) + f (x + basisSite j)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    have hzero : basisSite j i = 0 := by simp [basisSite, Pi.single_eq_of_ne hji.symm]
    have hminus := hf i (x - basisSite j) (by simpa only [Pi.sub_apply, hzero, sub_zero] using hx)
    have hplus := hf i (x + basisSite j) (by simpa only [Pi.add_apply, hzero, add_zero] using hx)
    rw [show (x - basisSite j) + e = (x + e) - basisSite j by abel] at hminus
    rw [show (x + basisSite j) + e = (x + e) + basisSite j by abel] at hplus
    exact add_le_add hminus hplus
  rw [conv_lazyStep, conv_lazyStep,
    ← Finset.sum_erase_add _ (fun j => f ((x + e) - basisSite j) + f ((x + e) + basisSite j))
      (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => f (x - basisSite j) + f (x + basisSite j)) (Finset.mem_univ i)]
  change _ ≤ f x / 2 + (_ + (f (x - e) + f (x + e))) / 40
  rw [show (x + e) - basisSite i = x from add_sub_cancel_right x e]
  linarith only [h₁, h₂, h₃, hrest]

private theorem lazy_powers_decreasing (m : ℕ) : CoordinateDecreasing (cpow lazyStep m) := by
  induction m with
  | zero =>
    intro i x hx
    have hx' : x + basisSite i ≠ 0 := by
      intro he
      have h := congrFun he i
      simp [basisSite] at h
      omega
    simp [cpow, hx']
    split <;> norm_num
  | succ m ih => exact lazyStep_preserves_decreasing ih (cpow_symmetric lazyStep_symmetric m)

private theorem nsmul_site_apply (m : ℕ) (x : Sites) (i : Fin dd) :
    (m • x) i = (m : ℤ) * x i := by
  change m • x i = _
  rw [nsmul_eq_mul]

private theorem abs_coordinate_monotone {f : Sites → ℝ} (hs : IsSymmetric f)
    (hd : CoordinateDecreasing f) {x y : Sites} (h : ∀ i, (x i).natAbs ≤ (y i).natAbs) :
    f y ≤ f x := by
  let pos (z : Sites) (i : Fin dd) : ℤ := (z i).natAbs
  have hpos (z : Sites) : f (pos z) = f z := by
    have he : pos z = signedPermutation z 1 (fun i => decide (z i < 0)) := by
      funext i
      by_cases hi : z i < 0
      · simp [pos, signedPermutation, hi, abs_of_neg hi]
      · simp [pos, signedPermutation, hi, abs_of_nonneg (le_of_not_gt hi)]
    rw [he, hs z 1 (fun i => decide (z i < 0))]
  let d (i : Fin dd) : ℕ := (y i).natAbs - (x i).natAbs
  have hd' (u : Sites) (i : Fin dd) (m : ℕ) (hu : 0 ≤ u i) :
      f (u + m • basisSite i) ≤ f u := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul, ← add_assoc]
      have he : 0 ≤ (u + m • basisSite i) i := by
        simp only [Pi.add_apply, nsmul_site_apply, basisSite, Pi.single_eq_same, mul_one]
        positivity
      exact (hd i (u + m • basisSite i) he).trans ih
  let term (i : Fin dd) := d i • basisSite i
  have hterm (i j : Fin dd) : 0 ≤ term i j := by
    by_cases hji : j = i <;> simp [term, basisSite, hji, Pi.single_eq_of_ne]
  have hsum (S : Finset (Fin dd)) : f (pos x + ∑ i ∈ S, term i) ≤ f (pos x) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, add_comm (term i), ← add_assoc]
      exact (hd' _ i (d i) (by
        simp only [Pi.add_apply, Finset.sum_apply]
        exact add_nonneg (Int.natCast_nonneg _) (Finset.sum_nonneg fun j _ => hterm j i))).trans ih
  have he : pos x + (∑ i, term i) = pos y := by
    funext j
    simp only [pos, Pi.add_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp only [term, d, nsmul_site_apply, basisSite, Pi.single_eq_same, mul_one]
      exact_mod_cast Nat.add_sub_of_le (h j)
    · intro i _ hi
      simp [term, basisSite, Pi.single_eq_of_ne hi.symm]
    · simp
  have H := hsum Finset.univ
  rwa [he, hpos x, hpos y] at H

private def lazySeriesTerm (n m : ℕ) (k : Frequency) : ℝ :=
  ((Nat.choose (m + n) n : ℝ) / 2 ^ (n + 1)) * lazySymbol k ^ m

private theorem lazySymbol_nonneg (k : Frequency) : 0 ≤ lazySymbol k := by
  have h := (abs_le.mp (abs_stepSymbol_le_one k)).1
  unfold lazySymbol
  linarith

private theorem lazyTerm_nonneg (n m : ℕ) (k : Frequency) : 0 ≤ lazySeriesTerm n m k :=
  mul_nonneg (by positivity) (pow_nonneg (lazySymbol_nonneg k) _)

private theorem lazyTerm_continuous (n m : ℕ) : Continuous (lazySeriesTerm n m) :=
  continuous_const.mul (((continuous_const.add stepSymbol_continuous).div_const 2).pow m)

private theorem lazySeries_ae (n : ℕ) :
    ∀ᵐ k ∂torusMeasure, HasSum (fun m => lazySeriesTerm n m k) (greenSymbol k ^ (n + 1)) := by
  filter_upwards [abs_stepSymbol_ae_lt_one] with k hk
  have hr : ‖lazySymbol k‖ < 1 := by
    rw [Real.norm_of_nonneg (lazySymbol_nonneg k)]
    dsimp [lazySymbol]
    linarith [le_abs_self (stepSymbol k)]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one n hr).mul_left ((2 : ℝ) ^ (n + 1))⁻¹
  have he : ((2 : ℝ) ^ (n + 1))⁻¹ * (1 / (1 - lazySymbol k) ^ (n + 1)) =
      greenSymbol k ^ (n + 1) := by
    rw [← inv_pow, one_div, ← inv_pow, ← mul_pow, greenSymbol]
    congr 1
    rw [← mul_inv]
    congr 1
    unfold lazySymbol
    ring
  rw [he] at h
  convert h using 1
  funext m
  simp only [lazySeriesTerm, div_eq_mul_inv]
  ring

private theorem greenIntegral_lazy_series (n : ℕ) (hn : n + 1 ≤ 4) (x : Sites) :
    Summable (fun m => ((Nat.choose (m + n) n : ℝ) / 2 ^ (n + 1)) * cpow lazyStep m x) ∧
      greenIntegral (n + 1) 0 x =
        ∑' m, ((Nat.choose (m + n) n : ℝ) / 2 ^ (n + 1)) * cpow lazyStep m x := by
  have hI : ∀ m, Integrable (lazySeriesTerm n m) torusMeasure :=
    fun m => by
      rw [torusMeasure_eq]
      exact continuous_integrable_box (lazyTerm_continuous n m)
  have hsum : Summable (fun m => torusIntegral (lazySeriesTerm n m)) := by
    apply summable_of_sum_le (fun m => integral_nonneg (lazyTerm_nonneg n m))
      (c := torusIntegral (fun k => greenSymbol k ^ (n + 1)))
    intro s
    simp only [torusIntegral, ← integral_finsetSum s (fun m _ => hI m)]
    apply integral_mono_ae (integrable_finsetSum s (fun m _ => hI m)) (integrable_green_power hn)
    filter_upwards [lazySeries_ae n] with k hk
    exact hk.tsum_eq ▸ hk.summable.sum_le_tsum s (fun m _ => lazyTerm_nonneg n m k)
  let T (m : ℕ) (k : Frequency) := lazySeriesTerm n m k * Real.cos (phase k x)
  have hT (m : ℕ) : Integrable (T m) torusMeasure := integrable_cos_mul (hI m) x
  have hTA : Summable (fun m => ∫ k, ‖T m k‖ ∂torusMeasure) :=
    hsum.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun m =>
      integral_mono (hT m).norm (hI m) fun k => by
        simp only [T, Real.norm_eq_abs, abs_mul, abs_of_nonneg (lazyTerm_nonneg n m k)]
        exact mul_le_of_le_one_right (lazyTerm_nonneg n m k) (Real.abs_cos_le_one _)
  have hcoeff (m : ℕ) : torusIntegral (T m) =
      ((Nat.choose (m + n) n : ℝ) / 2 ^ (n + 1)) * cpow lazyStep m x := by
    obtain ⟨hm, hm₀⟩ := cpow_summable lazyStep_summable lazyStep_nonneg m
    have he (k : Frequency) : fourier (fun x => (cpow lazyStep m x : ℂ)) k =
        ((lazySymbol k ^ m : ℝ) : ℂ) := by
      rw [cpow_fourier lazyStep_summable lazyStep_nonneg, lazyStep_fourier, Complex.ofReal_pow]
    obtain ⟨hi, hcoeff⟩ := fourierInversion (fun x => (cpow lazyStep m x : ℂ))
      (by simpa only [Complex.norm_real, Real.norm_of_nonneg (hm₀ _)] using hm)
    rw [funext he] at hi hcoeff
    have hi' : Integrable (fun k => lazySymbol k ^ m) torusMeasure := by
      simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hi.re
    have hc : torusIntegral (fun k => lazySymbol k ^ m * Real.cos (phase k x)) = cpow lazyStep m x := by
      rw [← inverseFourier_real_eq _ hi', hcoeff, Complex.ofReal_re]
    simp only [T, lazySeriesTerm, mul_assoc, torusIntegral, integral_const_mul]
    exact congrArg (fun z : ℝ => ((Nat.choose (m + n) n : ℝ) / 2 ^ (n + 1)) * z) hc
  have hTs : Summable (fun m => torusIntegral (T m)) :=
    Summable.of_norm_bounded hTA (fun m => norm_integral_le_integral_norm _)
  refine ⟨hTs.congr hcoeff, ?_⟩
  rw [greenIntegral_cos hn, torusIntegral]
  simp only [pow_zero, mul_one]
  calc
    _ = ∫ k, ∑' m, T m k ∂torusMeasure := by
      apply integral_congr_ae
      filter_upwards [lazySeries_ae n] with k hk
      rw [← hk.tsum_eq, tsum_mul_right]
    _ = ∑' m, torusIntegral (T m) := (integral_tsum_of_summable_integral_norm hT hTA).symm
    _ = _ := tsum_congr hcoeff

private theorem greenIntegral_zero_power (x : Sites) :
    greenIntegral 0 0 x = if x = 0 then 1 else 0 := by
  simp only [greenIntegral, pow_zero, mul_one, Complex.ofReal_one, inverseFourier, one_mul]
  rw [show (fun k => character (-k) x) = fun k => character k (-x) from funext
    fun k => by simp [character, phase, neg_mul, mul_neg], MSF10.characterOrthogonality]
  by_cases hx : x = 0 <;> simp [hx]

private theorem greenIntegral_symmetric {n : ℕ} (hn : n ≤ 4) :
    IsSymmetric (greenIntegral n 0) := by
  intro x σ s
  cases n with
  | zero =>
    have hz : signedPermutation x σ s = 0 ↔ x = 0 := by
      change signedEquiv σ s x = 0 ↔ x = 0
      constructor
      · intro h
        exact (signedEquiv σ s).injective (h.trans (map_zero _).symm)
      · rintro rfl
        exact map_zero _
    simp only [greenIntegral_zero_power, hz]
  | succ n =>
    rw [(greenIntegral_lazy_series n hn _).2, (greenIntegral_lazy_series n hn x).2]
    simp only [cpow_symmetric lazyStep_symmetric _ x σ s]

/-- [PROVED] The Green coefficients decrease when any absolute coordinate grows.
The lazy-walk expansion permits comparison of nonnegative convolution coefficients. -/
theorem continuation_green_coordinate_mono {n : ℕ} (hn : n ≤ 4) {x y : Sites}
    (h : ∀ i, (x i).natAbs ≤ (y i).natAbs) : greenIntegral n 0 y ≤ greenIntegral n 0 x := by
  cases n with
  | zero =>
    by_cases hy : y = 0
    · have hx : x = 0 := by
        funext i
        have hi := h i
        simpa [hy, Int.natAbs_eq_zero] using hi
      simp [greenIntegral_zero_power, hx, hy]
    · simp [greenIntegral_zero_power, hy]; split <;> norm_num
  | succ n =>
    obtain ⟨hxs, hx⟩ := greenIntegral_lazy_series n hn x
    obtain ⟨hys, hy⟩ := greenIntegral_lazy_series n hn y
    rw [hx, hy]
    exact hys.tsum_le_tsum
      (fun m => mul_le_mul_of_nonneg_left
        (abs_coordinate_monotone (cpow_symmetric lazyStep_symmetric m) (lazy_powers_decreasing m) h)
        (by positivity)) hxs

end GreenMonotonicity

section UniformOrbitBounds

private theorem signedOrbit_mem_equiv (x y : Sites) (σ : Equiv.Perm (Fin dd)) (s : Fin dd → Bool) :
    y ∈ signedOrbit x ↔ signedEquiv σ s y ∈ signedOrbit x := by
  constructor
  · intro h
    rw [← signedOrbit_eq_of_mem h]
    exact mem_signedOrbit.mpr ⟨σ, s, rfl⟩
  · intro h
    rw [← signedOrbit_eq_of_mem h]
    exact mem_signedOrbit.mpr ⟨σ.symm, fun i => s (σ.symm i), (signedEquiv σ s).left_inv y⟩

private theorem phase_add (k : Frequency) (x y : Sites) :
    phase k (x + y) = phase k x + phase k y := by
  simp [phase, mul_add, Finset.sum_add_distrib]

private theorem orbit_sine_sum_eq_zero (x : Sites) (k : Frequency) :
    ∑ y ∈ signedOrbit x, Real.sin (phase k y) = 0 := by
  have he (y : Sites) : y ∈ signedOrbit x ↔ -y ∈ signedOrbit x :=
    ⟨neg_mem_signedOrbit, fun h => by simpa only [neg_neg] using neg_mem_signedOrbit h⟩
  have hs : (∑ y ∈ signedOrbit x, Real.sin (phase k y)) =
      ∑ y ∈ signedOrbit x, -Real.sin (phase k y) := Finset.sum_equiv (Equiv.neg Sites) he
    (fun y _ => show Real.sin (phase k y) = (-Real.sin (phase k (-y))) by
      simp [phase, Finset.sum_neg_distrib])
  rw [Finset.sum_neg_distrib] at hs
  linarith

private theorem orbitCos_times_cos (x z : Sites) (k : Frequency) :
    orbitCos x k * Real.cos (phase k z) =
      (∑ y ∈ signedOrbit x, Real.cos (phase k (z + y))) / (signedOrbit x).card := by
  simp only [orbitCos, div_mul_eq_mul_div, phase_add, Real.cos_add,
    Finset.sum_sub_distrib, ← Finset.mul_sum, orbit_sine_sum_eq_zero, mul_zero, sub_zero]
  ring

/-- [PROVED] The squared orbit moment is the average of the Green
coefficients at the displacements obtained by adding each orbit member. -/
theorem continuation_orbit_moment_formula {n : ℕ} (hn : n ≤ 4) (x : Sites) :
    greenOrbitMoment n x =
      (∑ y ∈ signedOrbit x, greenIntegral n 0 (x + y)) / (signedOrbit x).card := by
  let v (k : Frequency) := greenSymbol k ^ n * orbitCos x k
  have hv : Integrable v torusMeasure :=
    mul_green_power_integrable hn (orbitCos_continuous x).measurable (abs_orbitCos_le_one x)
  let f (z : Sites) := (∑ y ∈ signedOrbit x, greenIntegral n 0 (z + y)) / (signedOrbit x).card
  have hs : IsSymmetric f := by
    intro z σ s
    let e := signedEquiv σ s
    have hsum : (∑ y ∈ signedOrbit x, greenIntegral n 0 (z + y)) =
        ∑ y ∈ signedOrbit x, greenIntegral n 0 (e z + y) :=
      Finset.sum_equiv e.toEquiv (fun y => signedOrbit_mem_equiv x y σ s) fun y _ => by
        change greenIntegral n 0 (z + y) = greenIntegral n 0 (e z + e y)
        rw [← map_add]
        exact (greenIntegral_symmetric hn (z + y) σ s).symm
    change (∑ y ∈ signedOrbit x, greenIntegral n 0 (e z + y)) / (signedOrbit x).card = _
    rw [← hsum]
  have hf (z : Sites) : (inverseFourier (fun k => (v k : ℂ)) z).re = f z := by
    rw [inverseFourier_real_eq _ hv]
    simp only [v, mul_assoc, orbitCos_times_cos, ← mul_div_assoc, Finset.mul_sum, torusIntegral]
    rw [integral_div, integral_finsetSum _ (fun y _ => integrable_cos_mul (integrable_green_power hn) (z + y))]
    unfold f
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    simp [greenIntegral_cos hn, torusIntegral]
  have h := continuation_orbit_inversion v hv f hs hf x
  simp only [v, mul_assoc, ← pow_two] at h
  exact h.symm

private theorem perm_basis (i : Fin dd) (σ : Equiv.Perm (Fin dd)) :
    signedEquiv σ (fun _ => false) (basisSite i) = basisSite (σ.symm i) := by
  have h (j : Fin dd) : σ j = i ↔ j = σ.symm i :=
    ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  funext j
  simp [signedEquiv_apply, signedPermutation, basisSite, Pi.single_apply, h]

private theorem signedOrbit_nsmul (m : ℕ) (x : Sites) :
    signedOrbit (m • x) = (signedOrbit x).image (fun y => m • y) := by
  ext y
  simp only [mem_signedOrbit, Finset.mem_image]
  constructor
  · rintro ⟨σ, s, rfl⟩
    exact ⟨signedPermutation x σ s, ⟨σ, s, rfl⟩, (map_nsmul (signedEquiv σ s) m x).symm⟩
  · rintro ⟨_, ⟨σ, s, rfl⟩, rfl⟩
    exact ⟨σ, s, map_nsmul (signedEquiv σ s) m x⟩

private theorem site_nsmul_inj {m : ℕ} (hm : 0 < m) :
    Function.Injective (fun x : Sites => m • x) := by
  intro x y he
  funext i
  have h := congrFun he i
  simp only [nsmul_site_apply] at h
  exact mul_left_cancel₀ (show (m : ℤ) ≠ 0 by exact_mod_cast hm.ne') h

private theorem orbit_axis_symmetry (i : Fin dd) (m : ℕ) :
    signedOrbit (m • basisSite i) = signedOrbit (m • eOne) := by
  let σ : Equiv.Perm (Fin dd) := Equiv.swap i 0
  have h : signedEquiv σ (fun _ => false) (m • eOne) = m • basisSite i := by
    rw [map_nsmul, perm_basis]
    simp [σ, Equiv.swap_apply_right]
  exact signedOrbit_eq_of_mem (mem_signedOrbit.mpr ⟨σ, fun _ => false, h⟩)

private theorem greenOrbitMoment_orbit_eq {n : ℕ} {x y : Sites} (h : signedOrbit x = signedOrbit y) :
    greenOrbitMoment n x = greenOrbitMoment n y := by
  simp only [greenOrbitMoment, orbitCos, h]

/-- [PROVED] The Green orbit moment along an axis is bounded by the moment at twice a unit step. -/
theorem continuation_axis_bound {n : ℕ} (hn : n ≤ 4) (i : Fin dd) (m : ℕ) (hm : 2 ≤ m) :
    greenOrbitMoment n (m • basisSite i) ≤ greenOrbitMoment n (2 • eOne) := by
  rw [greenOrbitMoment_orbit_eq (orbit_axis_symmetry i m), continuation_orbit_moment_formula hn,
    continuation_orbit_moment_formula hn, signedOrbit_nsmul, signedOrbit_nsmul]
  have hinj : Function.Injective (fun x : Sites => m • x) := site_nsmul_inj (by omega)
  have hinj₂ : Function.Injective (fun x : Sites => (2 : ℕ) • x) := site_nsmul_inj (by decide)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj₂,
    Finset.sum_image hinj.injOn, Finset.sum_image hinj₂.injOn]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro y _
  rw [← smul_add, ← smul_add]
  apply continuation_green_coordinate_mono hn
  intro j
  simp only [nsmul_site_apply, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ hm

private def siteParity (x : Sites) : ZMod 2 := ∑ i, (x i : ZMod 2)

private theorem siteParity_signed (x : Sites) (σ : Equiv.Perm (Fin dd)) (s : Fin dd → Bool) :
    siteParity (signedPermutation x σ s) = siteParity x := by
  unfold siteParity
  rw [← Equiv.sum_comp σ (fun i => (x i : ZMod 2))]
  exact Finset.sum_congr rfl fun i _ => by
    cases h : s i <;> simp [signedPermutation, h, ZMod.neg_eq_self_mod_two]

private theorem siteParity_neighbour {x : Sites} (h : latticeL1 x = 1) : siteParity x = 1 := by
  obtain ⟨i, m, (rfl | rfl), rfl⟩ :=
    unitStep_iff_signed.mp ((latticeL1_eq_one_iff_step x).mp h) <;>
    simp [siteParity, Pi.single_apply, apply_ite, ZMod.neg_eq_self_mod_two]

private theorem orbit_displacement_non_neighbour {x y : Sites} (hy : y ∈ signedOrbit x) :
    latticeL1 (x + y) ≠ 1 := by
  intro h
  have hp := siteParity_neighbour h
  obtain ⟨σ, s, rfl⟩ := mem_signedOrbit.mp hy
  have hpy : siteParity (signedPermutation x σ s) = siteParity x := siteParity_signed x σ s
  have ha (x y : Sites) : siteParity (x + y) = siteParity x + siteParity y := by
    simp [siteParity, Finset.sum_add_distrib]
  rw [ha, hpy, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul] at hp
  exact zero_ne_one hp

private theorem pair_basis_perm {i j : Fin dd} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin dd), σ.symm 0 = i ∧ σ.symm 1 = j := by
  let a (s : Fin 2) : Fin dd := if s = 0 then i else j
  let b (s : Fin 2) : Fin dd := if s = 0 then 0 else 1
  have ha : Function.Injective a := by
    intro p q hh
    fin_cases p <;> fin_cases q <;> simp_all [a]
  have hb : Function.Injective b := by
    intro p q hh
    fin_cases p <;> fin_cases q <;> simp_all [b]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair b a hb ha
  exact ⟨σ.symm, by simpa [a, b] using hσ 0, by simpa [a, b] using hσ 1⟩

set_option maxHeartbeats 800000 in
private theorem green_nonzero_even_bound {n : ℕ} (hn : n ≤ 4) {z : Sites}
    (hz : z ≠ 0) (h₁ : latticeL1 z ≠ 1) :
    greenIntegral n 0 z ≤ max (greenIntegral n 0 (2 • eOne)) (greenIntegral n 0 (eOne + eTwo)) := by
  by_cases h : ∃ i, 2 ≤ (z i).natAbs
  · obtain ⟨i, hi⟩ := h
    have he : signedEquiv (Equiv.swap i 0) (fun _ => false) ((2 : ℕ) • eOne) =
        (2 : ℕ) • basisSite i := by
      rw [map_nsmul, perm_basis]
      simp [Equiv.swap_apply_right]
    have hsym : greenIntegral n 0 ((2 : ℕ) • basisSite i) = greenIntegral n 0 (2 • eOne) := by
      exact (congrArg (greenIntegral n 0) he.symm).trans
        (greenIntegral_symmetric hn ((2 : ℕ) • eOne) (Equiv.swap i 0) (fun _ => false))
    refine (continuation_green_coordinate_mono hn (x := (2 : ℕ) • basisSite i) ?_).trans
      (hsym.le.trans (le_max_left _ _))
    intro j
    by_cases hj : j = i
    · subst j
      simpa [nsmul_site_apply, basisSite] using hi
    · simp [basisSite, Pi.single_eq_of_ne hj]
  · push Not at h
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ z j ≠ 0 := by
      by_contra! hh
      apply h₁
      unfold latticeL1
      rw [Finset.sum_eq_single i]
      · have hi' := Int.natAbs_pos.mpr hi
        have hl := h i
        omega
      · intro j _ hj
        rw [hh j hj, Int.natAbs_zero]
      · simp
    obtain ⟨σ, hσ₀, hσ₁⟩ := pair_basis_perm hji.symm
    have he : signedEquiv σ (fun _ => false) (eOne + eTwo) = basisSite i + basisSite j := by
      rw [map_add, perm_basis, perm_basis, hσ₀, hσ₁]
    have hs : greenIntegral n 0 (basisSite i + basisSite j) =
        greenIntegral n 0 (eOne + eTwo) := by
      exact (congrArg (greenIntegral n 0) he.symm).trans
        (greenIntegral_symmetric hn (eOne + eTwo) σ (fun _ => false))
    refine (continuation_green_coordinate_mono hn (x := basisSite i + basisSite j) ?_).trans
      (hs.le.trans (le_max_right _ _))
    intro k
    by_cases hki : k = i
    · subst k
      simpa [basisSite, Pi.single_eq_of_ne hji.symm] using Nat.succ_le_of_lt (Int.natAbs_pos.mpr hi)
    · by_cases hkj : k = j
      · subst k
        simpa [basisSite, Pi.single_eq_of_ne hki] using Nat.succ_le_of_lt (Int.natAbs_pos.mpr hj)
      · simp [basisSite, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]

/-- [PROVED] The orbit average for a site with two or more occupied coordinates
has at most one return term. Every other displacement is bounded by the larger
of the two Green coefficients at distance two. -/
theorem continuation_multiple_coordinates_bound {n : ℕ} (hn : n ≤ 4) {x : Sites}
    (hx : 2 ≤ ({i : Fin dd | x i ≠ 0} : Set (Fin dd)).ncard) :
    greenOrbitMoment n x ≤ greenIntegral n 0 0 / 180 +
      (179 / 180) * max (greenIntegral n 0 (2 • eOne)) (greenIntegral n 0 (eOne + eTwo)) := by
  let S := signedOrbit x
  let N := (S.card : ℝ)
  let U := greenIntegral n 0 0
  let M := max (greenIntegral n 0 (2 • eOne)) (greenIntegral n 0 (eOne + eTwo))
  have hc : 180 ≤ S.card := continuation_orbit_card hx
  have hN : (180 : ℝ) ≤ N := by
    change (180 : ℝ) ≤ (S.card : ℝ)
    exact_mod_cast hc
  have hNp : 0 < N := by linarith
  have hx' : -x ∈ S := neg_mem_signedOrbit (self_mem_signedOrbit x)
  have hMU : M ≤ U := by
    apply max_le <;> apply continuation_green_coordinate_mono hn <;> simp
  have hsum : (∑ y ∈ S, greenIntegral n 0 (x + y)) ≤ U + (N - 1) * M := by
    rw [← Finset.sum_erase_add _ _ hx']
    have he : greenIntegral n 0 (x + -x) = U := by simp [U]
    rw [he, add_comm U]
    refine add_le_add ?_ le_rfl
    calc
      _ ≤ ∑ _y ∈ S.erase (-x), M := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hy
        exact green_nonzero_even_bound hn (fun h => hne (eq_neg_of_add_eq_zero_right h))
          (orbit_displacement_non_neighbour hm)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx',
          Nat.cast_sub (show 1 ≤ S.card by omega), Nat.cast_one]
  rw [continuation_orbit_moment_formula hn]
  calc
    _ ≤ (U + (N - 1) * M) / N := div_le_div_of_nonneg_right hsum hNp.le
    _ = M + (U - M) / N := by field_simp; ring
    _ ≤ M + (U - M) / 180 := add_le_add le_rfl
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hMU) (by norm_num) hN)
    _ = _ := by dsimp [U, M]; ring

/-- The uniform continuation majorant for nonzero endpoints. It takes the
maximum of the nearest-neighbour, axis and multiple-coordinate bounds. -/
def continuationUniformBound (n t : ℕ) : ℝ :=
  max (originOrbitBound n (t + 1))
    (max (Real.sqrt (greenIntegral n (2 * t) 0 * greenOrbitMoment n (2 • eOne)))
      (Real.sqrt (greenIntegral n (2 * t) 0 * (greenIntegral n 0 0 / 180 +
        (179 / 180) * max (greenIntegral n 0 (2 • eOne)) (greenIntegral n 0 (eOne + eTwo))))))

private theorem signed_axis_of_small_support {x : Sites} (hx : x ≠ 0) (hL : latticeL1 x ≠ 1)
    (h : (siteSupport x).card < 2) :
    ∃ i : Fin dd, ∃ m : ℕ, 2 ≤ m ∧ signedOrbit x = signedOrbit (m • basisSite i) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hzero (j : Fin dd) (hj : j ≠ i) : x j = 0 := by
    by_contra hn
    have hc : 2 ≤ (siteSupport x).card :=
      (show (siteSupport x).Nontrivial from ⟨j, mem_siteSupport.mpr hn, i, mem_siteSupport.mpr hi, hj⟩)
        |>.two_le_card
    omega
  let m := (x i).natAbs
  have hm : 2 ≤ m := by
    have hsum : latticeL1 x = m := by
      unfold latticeL1
      rw [Finset.sum_eq_single i]
      · intro j _ hj
        simp [hzero j hj]
      · simp
    have hpos : 0 < m := Int.natAbs_pos.mpr hi
    omega
  refine ⟨i, m, hm, signedOrbit_eq_of_mem (mem_signedOrbit.mpr ⟨1, fun _ => decide (x i < 0), ?_⟩)⟩
  funext j
  by_cases hj : j = i
  · subst j
    by_cases hs : x i < 0
    · simp [signedPermutation, basisSite, m, hs, abs_of_neg hs]
    · simp [signedPermutation, basisSite, m, hs, abs_of_nonneg (le_of_not_gt hs)]
  · simp [signedPermutation, basisSite, Pi.single_eq_of_ne hj, hzero j hj]

/-- [PROVED] A single majorant bounds the orbit integrals at every nonzero endpoint. -/
theorem continuation_uniform_orbit_bound {n : ℕ} (hn : n ≤ 4) (t : ℕ) {x : Sites} (hx : x ≠ 0) :
    OrbitBound (fun _ n t => continuationUniformBound n t) x n t := by
  have hnonneg : 0 ≤ continuationUniformBound n t :=
    (Real.sqrt_nonneg _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hI : Integrable (fun k => greenAbsPower n t k * |orbitCos x k|) torusMeasure := by
    simp only [greenAbsPower, mul_assoc]
    apply mul_green_power_integrable hn
      ((stepSymbol_continuous.measurable.abs.pow_const t).mul (orbitCos_continuous x).measurable.abs)
    intro k
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_step_pow_le_one k t)).trans
      (abs_orbitCos_le_one x k)
  have hIn (k : Frequency) : 0 ≤ greenAbsPower n t k * |orbitCos x k| :=
    mul_nonneg (mul_nonneg (pow_nonneg (green_nonneg k) _) (pow_nonneg (abs_nonneg _) _)) (abs_nonneg _)
  refine ⟨hnonneg, ?_⟩
  simp only
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hIn)]
  apply ENNReal.ofReal_le_ofReal
  change orbitIntegral (greenAbsPower n t) x ≤ _
  by_cases hL : latticeL1 x = 1
  · exact (continuation_neighbour_bound hn t x hL).trans (le_max_left _ _)
  have hI0 : 0 ≤ greenIntegral n (2 * t) 0 := by
    rw [greenIntegral_origin hn]
    apply integral_nonneg
    intro k
    change 0 ≤ greenSymbol k ^ n * stepSymbol k ^ (2 * t)
    rw [pow_mul (stepSymbol k) 2 t]
    exact mul_nonneg (pow_nonneg (green_nonneg k) _) (pow_nonneg (sq_nonneg _) _)
  refine (continuation_green_cauchy_schwarz hn t x).trans ?_
  by_cases hS : 2 ≤ (siteSupport x).card
  · have hh := continuation_multiple_coordinates_bound hn (by rwa [← siteSupport_ncard])
    exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh hI0)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · obtain ⟨i, m, hm, he⟩ := signed_axis_of_small_support hx hL (lt_of_not_ge hS)
    have hh := (greenOrbitMoment_orbit_eq he).le.trans (continuation_axis_bound hn i m hm)
    exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh hI0)).trans
      ((le_max_left _ _).trans (le_max_right _ _))

end UniformOrbitBounds

end MSF10
