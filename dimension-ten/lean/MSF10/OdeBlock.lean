import MSF10.Subcritical
import MSF.Highdim.ProofWeakEscape

/-! The deleted-edge resolvent and susceptibility estimates in Section 3. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory ProbabilityTheory Set
open MSF.Highdim
open WP2 (Site)
open scoped Classical ComplexConjugate ENNReal Topology

open private unitSteps mem_unitSteps card_unitSteps unitStep_iff_signed unitStep_neg signedStep Jpow_fourier
  adjacency adjacency_tsum Jpow_succ_eq Jpow_bounds originMass nbEnding mem_nbEnding nbCount_eq_card
  avoidsReturn_two_iff from MSF10.Subcritical
open private chi_one_le tau_param_mono from MSF10.Subcritical
open private fullWalkKernel fullWalkInverse punctureCorrection parityForm from MSF10.Statements
open private puncturedWalks from MSF10.Numeric
open private spreadAdj_translate from MSF.Highdim.ProofPropUpper
open private configProb configWeight configWeight_split otherWeight pivotalWeight closedPivotal hasDerivAt_configProb
  from MSF.Highdim.ProofWeakEscape
open private spreadLaw_probability spreadWeight_eq_label measurable_spreadOpened measurable_reachable
  spreadOpened_symm from MSF.Highdim.ProofForestLower

attribute [local instance] spreadLaw_probability

private theorem eOne_adj : spreadAdj 1 (0 : Site dd) eOne :=
  unitStep_iff_signed.mpr ⟨0, 1, Or.inl rfl, rfl⟩

private theorem adj_sub (x y : Site dd) : spreadAdj 1 x y ↔ spreadAdj 1 0 (y - x) := by
  have h := spreadAdj_translate (R := 1) x 0 (y - x)
  simpa only [add_zero, show x + (y - x) = y by abel] using h

private theorem J_neg (x : Site dd) : J (-x) = J x := by
  have h : spreadAdj 1 0 (-x) ↔ spreadAdj 1 0 x :=
    ⟨fun h => by simpa only [Subcritical.UnitStep, neg_neg] using unitStep_neg h, unitStep_neg⟩
  simp only [J, h]

private theorem J_nonneg (x : Site dd) : 0 ≤ J x := by
  unfold J
  split <;> norm_num

private theorem J_summable : Summable J :=
  summable_of_ne_finset_zero (s := unitSteps dd) fun x hx => by
    have hn : ¬ spreadAdj 1 (0 : Site dd) x := fun h => hx (mem_unitSteps.mpr h)
    simp [J, hn]

private theorem J_sum : ∑' x, J x = 1 := by
  rw [tsum_eq_sum (s := unitSteps dd)]
  · calc
      _ = ∑ _x ∈ unitSteps dd, (1 / 20 : ℝ) :=
        Finset.sum_congr rfl fun x hx => by
          have ha : spreadAdj 1 (0 : Site dd) x := mem_unitSteps.mp hx
          simp [J, ha]
      _ = 1 := by norm_num [card_unitSteps, dd]
  · intro x hx
    have hn : ¬ spreadAdj 1 (0 : Site dd) x := fun h => hx (mem_unitSteps.mpr h)
    simp [J, hn]

private theorem character_norm (k : Frequency) (x : Site dd) : ‖character k x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem stepSymbol_le_one (k : Frequency) : stepSymbol k ≤ 1 := by
  have hnorm (x : Site dd) : ‖(J x : ℂ) * character k x‖ = J x := by
    rw [norm_mul, character_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (J_nonneg x)]
  unfold stepSymbol fourierReal fourier
  calc
    _ ≤ ‖∑' x, (J x : ℂ) * character k x‖ := Complex.re_le_norm _
    _ ≤ ∑' x, ‖(J x : ℂ) * character k x‖ :=
      norm_tsum_le_tsum_norm (by simp_rw [hnorm]; exact J_summable)
    _ = 1 := by simp_rw [hnorm]; exact J_sum

private theorem infraredBound_mono {p g g' : ℝ} (h : InfraredBound p g) (hg : g ≤ g') :
    InfraredBound p g' := fun k hk hk0 =>
  (h k hk hk0).trans (mul_le_mul_of_nonneg_right hg (inv_nonneg.mpr (sub_nonneg.mpr
    (stepSymbol_le_one k))))

section Fourier

open private boxMeasure periodMeasure periodBox latticeCharacter coordinateCharacter
  latticeCharacter_integral latticeCharacter_single coordinateCharacter_sum
  walkSymbol continuous_walkSymbol continuous_integrable_box from MSF10.PolygonBudget

private theorem torusMeasure_eq : torusMeasure = boxMeasure dd := by
  symm
  apply Measure.pi_eq
  intro S hS
  have hbox : torusBox = univ.pi (fun _ : Fin dd => Icc (-Real.pi) Real.pi) := by
    rw [pi_univ_Icc]
    rfl
  have hcut : (univ.pi S ∩ torusBox) =
      univ.pi (fun i => S i ∩ Icc (-Real.pi) Real.pi) := by
    rw [hbox]
    ext k
    simp only [mem_inter_iff, mem_univ_pi]
    exact forall_and.symm
  have hperiod : volume.restrict periodBox = (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [torusMeasure, Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hS),
    hcut, volume_pi_pi]
  simp only [periodMeasure, hperiod, Measure.smul_apply, Measure.restrict_apply (hS _),
    smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.inv_pow, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * Real.pi)]

private instance : IsProbabilityMeasure torusMeasure := by
  rw [torusMeasure_eq]
  unfold boxMeasure
  infer_instance

private theorem character_eq_latticeCharacter (k : Frequency) (x : Site dd) :
    character k x = latticeCharacter x k := by
  unfold character phase latticeCharacter coordinateCharacter
  push_cast
  simp only [Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  ring

private theorem character_add (k : Frequency) (x y : Site dd) :
    character k (x + y) = character k x * character k y := by
  simp [character, phase, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, Complex.exp_add]

/-- [PROVED] The normalized box measure integrates every nontrivial lattice character to
zero and the constant character to one. -/
theorem characterOrthogonality_proved : characterOrthogonality := by
  intro x
  simp_rw [torusIntegral, torusMeasure_eq, character_eq_latticeCharacter, latticeCharacter_integral]

private theorem fourier_J_eq (k : Frequency) :
    fourier (fun x => (J x : ℂ)) k = (walkSymbol k / 20 : ℝ) := by
  rw [fourier, tsum_eq_sum (s := unitSteps dd)]
  · have hh (f : Bool → ℂ) : (∑ b, f b) = f true + f false := by
      rw [show (Finset.univ : Finset Bool) = {true, false} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
    calc
      _ = ∑ x ∈ unitSteps dd, (1 / 20 : ℂ) * character k x :=
        Finset.sum_congr rfl fun x hx => by
          have ha : spreadAdj 1 (0 : Site dd) x := mem_unitSteps.mp hx
          simp [J, ha]
      _ = _ := by
        rw [← Finset.mul_sum, unitSteps, Finset.sum_map, ← Finset.univ_product_univ, Finset.sum_product]
        simp only [Function.Embedding.coeFn_mk, signedStep, hh, Bool.false_eq_true, ite_false,
          ite_true, character_eq_latticeCharacter, latticeCharacter_single, coordinateCharacter_sum,
          walkSymbol, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_ofNat]
        ring
  · intro x hx
    have hn : ¬ spreadAdj 1 (0 : Site dd) x := fun h => hx (mem_unitSteps.mpr h)
    simp [J, hn]

private theorem stepSymbol_eq (k : Frequency) : stepSymbol k = walkSymbol k / 20 := by
  simp [stepSymbol, fourierReal, fourier_J_eq]

private theorem abs_stepSymbol_le_one (k : Frequency) : |stepSymbol k| ≤ 1 := by
  have h : |walkSymbol k| ≤ 20 := by
    calc
      _ ≤ ∑ i : Fin dd, |2 * Real.cos (k i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin dd, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
      _ = 20 := by norm_num [dd]
  rw [stepSymbol_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  exact (div_le_one (by norm_num)).mpr h

private theorem stepSymbol_continuous : Continuous stepSymbol := by
  rw [funext stepSymbol_eq]
  exact continuous_walkSymbol.div_const _

private def greenMajorantTerm (n : ℕ) (k : Frequency) : ℝ :=
  (Nat.choose (n + 3) 3 : ℝ) * (stepSymbol k ^ 2) ^ n

private theorem greenMajorant_nonneg (n : ℕ) (k : Frequency) : 0 ≤ greenMajorantTerm n k :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sq_nonneg _) _)

private theorem greenMajorant_integrable (n : ℕ) : Integrable (greenMajorantTerm n) torusMeasure := by
  rw [torusMeasure_eq]
  exact continuous_integrable_box (continuous_const.mul ((stepSymbol_continuous.pow 2).pow n))

private theorem greenMajorant_integral (n : ℕ) :
    (∫ k, greenMajorantTerm n k ∂torusMeasure) =
      (Nat.choose (n + 3) 3 : ℝ) * PolygonBudget.evenReturn n := by
  simp_rw [greenMajorantTerm, torusMeasure_eq, integral_const_mul, ← pow_mul, stepSymbol_eq,
    div_pow, integral_div, PolygonBudget.evenReturn, PolygonBudget.walkMoment]

private theorem summable_greenMajorant_integrals :
    Summable (fun n => ∫ k, greenMajorantTerm n k ∂torusMeasure) := by
  simp_rw [greenMajorant_integral]
  apply (summable_nat_add_iff 1).mp
  have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hs : Summable (fun n : ℕ => 1 / (↑(n + 1) : ℝ) ^ 2) :=
    hp.comp_injective (i := fun n : ℕ => n + 1) (add_left_injective 1)
  have hc := hs.mul_left (125 * 59 : ℝ)
  refine Summable.of_nonneg_of_le ?_ ?_ hc
  · intro n
    exact mul_nonneg (Nat.cast_nonneg _) ((Subcritical.simple_return_even (n + 1)) ▸ (Jpow_bounds _ _).1)
  · intro n
    have hn : (0 : ℝ) < (↑(n + 1) : ℝ) := by positivity
    have hchoose : (Nat.choose ((n + 1) + 3) 3 : ℝ) ≤ 125 * (↑(n + 1) : ℝ) ^ 3 := by
      calc
        _ ≤ (↑((n + 1) + 3) : ℝ) ^ 3 := by exact_mod_cast Nat.choose_le_pow ((n + 1) + 3) 3
        _ ≤ (5 * (↑(n + 1) : ℝ)) ^ 3 := by
          apply pow_le_pow_left₀ (by positivity)
          push_cast
          linarith
        _ = _ := by ring
    have hb := PolygonBudget.walkMoment_tail_bound (n + 1) (by omega)
    calc
      _ ≤ (Nat.choose ((n + 1) + 3) 3 : ℝ) * (59 / (↑(n + 1) : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      _ ≤ (125 * (↑(n + 1) : ℝ) ^ 3) * (59 / (↑(n + 1) : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ = _ := by field_simp

private theorem greenMajorant_ae_lt_top :
    ∀ᵐ k ∂torusMeasure, (∑' n, ENNReal.ofReal (greenMajorantTerm n k)) < ⊤ := by
  have hm (n : ℕ) : Measurable (fun k => ENNReal.ofReal (greenMajorantTerm n k)) :=
    (continuous_const.mul ((stepSymbol_continuous.pow 2).pow n)).measurable.ennreal_ofReal
  apply ae_lt_top (Measurable.tsum hm)
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (greenMajorant_integrable _)
    (Eventually.of_forall (greenMajorant_nonneg _))]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (greenMajorant_nonneg n))
    summable_greenMajorant_integrals]
  exact ENNReal.ofReal_ne_top

private theorem abs_stepSymbol_ae_lt_one : ∀ᵐ k ∂torusMeasure, |stepSymbol k| < 1 := by
  filter_upwards [greenMajorant_ae_lt_top] with k hk
  refine (abs_stepSymbol_le_one k).lt_of_ne fun he => ?_
  have hj : stepSymbol k ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
  have hle (n : ℕ) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (greenMajorantTerm n k) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    simp only [greenMajorantTerm, hj, one_pow, mul_one]
    exact_mod_cast (Nat.choose_pos (show 3 ≤ n + 3 by omega))
  have htop := ENNReal.tsum_le_tsum hle
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at htop
  exact (not_le_of_gt hk) htop

private theorem greenMajorant_tsum_integrable :
    Integrable (fun k => ∑' n, greenMajorantTerm n k) torusMeasure := by
  have hm (n : ℕ) : Measurable (greenMajorantTerm n) :=
    (continuous_const.mul ((stepSymbol_continuous.pow 2).pow n)).measurable
  refine ⟨(Measurable.tsum hm).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lt_top_iff_ne_top]
  have heq : ∀ᵐ k ∂torusMeasure,
      ‖∑' n, greenMajorantTerm n k‖ₑ = ∑' n, ENNReal.ofReal (greenMajorantTerm n k) := by
    filter_upwards [abs_stepSymbol_ae_lt_one] with k hk
    have hr : ‖stepSymbol k ^ 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_lt_one₀ (abs_nonneg _) hk (by decide : 2 ≠ 0))
    rw [Real.enorm_of_nonneg (tsum_nonneg fun n => greenMajorant_nonneg n k),
      ENNReal.ofReal_tsum_of_nonneg (fun n => greenMajorant_nonneg n k)
      (summable_choose_mul_geometric_of_norm_lt_one 3 hr)]
  rw [lintegral_congr_ae heq, lintegral_tsum (fun n => (hm n).ennreal_ofReal.aemeasurable)]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (greenMajorant_integrable _)
    (Eventually.of_forall (greenMajorant_nonneg _))]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (greenMajorant_nonneg n))
    summable_greenMajorant_integrals]
  exact ENNReal.ofReal_ne_top

/-- [PROVED] The return-integral integrand is integrable in dimension ten. The
even-walk majorant uses the Gaussian return-tail bound from the polygon calculation. -/
theorem return_integrable_proved :
    Integrable (fun k => stepSymbol k ^ 2 * greenSymbol k ^ 4) torusMeasure := by
  apply (greenMajorant_tsum_integrable.const_mul 16).mono'
  · exact (stepSymbol_continuous.measurable.pow_const 2 |>.mul
      ((measurable_const.sub stepSymbol_continuous.measurable).inv.pow_const 4)).aestronglyMeasurable
  filter_upwards [abs_stepSymbol_ae_lt_one] with k hk
  let j := stepSymbol k
  have hj : |j| < 1 := hk
  have hj0 : 0 < 1 - j := by linarith [le_abs_self j]
  have hj1 : 0 < 1 - j ^ 2 := by
    rw [← sq_abs]
    nlinarith [mul_pos (sub_pos.mpr hj) (by linarith [abs_nonneg j] : 0 < 1 + |j|)]
  have hr : ‖j ^ 2‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sub_pos]
  have hgreen : (∑' n, greenMajorantTerm n k) = (1 - j ^ 2)⁻¹ ^ 4 := by
    change (∑' n : ℕ, (Nat.choose (n + 3) 3 : ℝ) * (j ^ 2) ^ n) = _
    simpa only [one_div, inv_pow] using tsum_choose_mul_geometric_of_norm_lt_one 3 hr
  have hj₂ : j ^ 2 ≤ 1 := by linarith
  change ‖j ^ 2 * (1 - j)⁻¹ ^ 4‖ ≤ 16 * (∑' n, greenMajorantTerm n k)
  rw [hgreen, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]
  calc
    _ ≤ (1 - j)⁻¹ ^ 4 := mul_le_of_le_one_left (by positivity) hj₂
    _ = ((1 + j) * (1 - j ^ 2)⁻¹) ^ 4 := by
      congr 1
      field_simp
      all_goals ring
    _ ≤ _ := by
      rw [mul_pow, show (16 : ℝ) = 2 ^ 4 by norm_num]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith [neg_abs_le j]) (by linarith [le_abs_self j]) _) (by positivity)

private def convIndices : Site dd × Site dd ≃ Site dd × Site dd where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem conv_nonneg {f g : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (x : Site dd) : 0 ≤ conv f g x :=
  tsum_nonneg fun y => mul_nonneg (hf _) (hg y)

private theorem summable_conv {f g : Site dd → ℝ} (hf : Summable f) (hg : Summable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) : Summable (conv f g) := by
  have h := convIndices.summable_iff.mpr (hf.mul_of_nonneg hg hf₀ hg₀)
  exact ((summable_prod_of_nonneg (f := fun z : Site dd × Site dd => f (z.1 - z.2) * g z.2)
    (fun z => mul_nonneg (hf₀ _) (hg₀ _))).mp h).2

private theorem summable_conv_term {f g : Site dd → ℝ} (hf : Summable f) (hg : Summable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (x : Site dd) :
    Summable (fun y => f (x - y) * g y) :=
  (hf.mul_of_nonneg hg hf₀ hg₀).comp_injective (i := fun y => (x - y, y))
    (fun _ _ h => congrArg Prod.snd h)

private theorem conv_comm (f g : Site dd → ℝ) : conv f g = conv g f := by
  funext x
  let e : Site dd ≃ Site dd :=
    ⟨fun y => x - y, fun y => x - y, fun _ => sub_sub_cancel _ _, fun _ => sub_sub_cancel _ _⟩
  calc
    _ = ∑' y, f (x - (x - y)) * g (x - y) := (e.tsum_eq _).symm
    _ = _ := by
      rw [conv]
      exact tsum_congr fun y => by rw [sub_sub_cancel, mul_comm]

private theorem conv_term_shift {f g : Site dd → ℝ} (a b : Site dd) :
    (∑' z, f (z - a) * g (b - z)) = conv f g (b - a) := by
  rw [conv_comm f g, conv]
  have he := (Equiv.addLeft a).tsum_eq (fun z => f (z - a) * g (b - z))
  change (∑' t, f (a + t - a) * g (b - (a + t))) = _ at he
  simpa only [add_sub_cancel_left, sub_add_eq_sub_sub, mul_comm] using he.symm

private theorem conv_delta_left (f : Site dd → ℝ) : conv (Jpow 0) f = f := by
  funext x
  rw [conv, tsum_eq_single x]
  · simp [Jpow]
  · intro y hy
    simp [Jpow, sub_eq_zero, Ne.symm hy]

private theorem cpow_one (f : Site dd → ℝ) : cpow f 1 = f :=
  conv_delta_left f

private theorem Jpow_one : Jpow 1 = J :=
  conv_delta_left J

private theorem cpow_summable {f : Site dd → ℝ} (hf : Summable f) (h₀ : ∀ x, 0 ≤ f x)
    (n : ℕ) : Summable (cpow f n) ∧ ∀ x, 0 ≤ cpow f n x := by
  induction n with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun x hx => ?_, fun x => ?_⟩
    · have h : x ≠ 0 := by simpa using hx
      simp [cpow, h]
    · unfold cpow
      split <;> norm_num
  | succ n ih =>
    exact ⟨summable_conv ih.1 hf ih.2 h₀, conv_nonneg ih.2 h₀⟩

private theorem toENNReal_conv {f g : Site dd → ℝ} (hf : Summable f) (hg : Summable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (z : Site dd) :
    ENNReal.ofReal (conv f g z) =
      ∑' y, ENNReal.ofReal (f (z - y)) * ENNReal.ofReal (g y) := by
  rw [conv, ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hf₀ _) (hg₀ y))
    (summable_conv_term hf hg hf₀ hg₀ z)]
  exact tsum_congr fun y => ENNReal.ofReal_mul (hf₀ _)

private theorem conv_assoc {f g h : Site dd → ℝ}
    (hf : Summable f) (hg : Summable g) (hh : Summable h)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (hh₀ : ∀ x, 0 ≤ h x) :
    conv (conv f g) h = conv f (conv g h) := by
  funext z
  apply (ENNReal.ofReal_eq_ofReal_iff (conv_nonneg (conv_nonneg hf₀ hg₀) hh₀ z)
    (conv_nonneg hf₀ (conv_nonneg hg₀ hh₀) z)).mp
  rw [toENNReal_conv (summable_conv hf hg hf₀ hg₀) hh (conv_nonneg hf₀ hg₀) hh₀,
    toENNReal_conv hf (summable_conv hg hh hg₀ hh₀) hf₀ (conv_nonneg hg₀ hh₀)]
  simp_rw [toENNReal_conv hf hg hf₀ hg₀, toENNReal_conv hg hh hg₀ hh₀,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  conv_rhs => rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  have he := (Equiv.addRight a).tsum_eq (fun b =>
    ENNReal.ofReal (f (z - b)) * (ENNReal.ofReal (g (b - a)) * ENNReal.ofReal (h a)))
  change (∑' b, ENNReal.ofReal (f (z - (b + a))) *
      (ENNReal.ofReal (g (b + a - a)) * ENNReal.ofReal (h a))) = _ at he
  have hsub (b : Site dd) : z - (b + a) = z - a - b := by rw [add_comm, sub_add_eq_sub_sub]
  simpa only [add_sub_cancel_right, hsub, mul_assoc] using he

private theorem conv_invariant (e : Site dd ≃+ Site dd) {f g : Site dd → ℝ}
    (hf : ∀ x, f (e x) = f x) (hg : ∀ x, g (e x) = g x) (z : Site dd) :
    conv f g (e z) = conv f g z := by
  rw [conv, ← e.toEquiv.tsum_eq (fun y => f (e z - y) * g y)]
  change (∑' y, f (e z - e y) * g (e y)) = conv f g z
  simp only [← map_sub, hf, hg, conv]

private theorem cpow_invariant (e : Site dd ≃+ Site dd) {f : Site dd → ℝ}
    (hf : ∀ x, f (e x) = f x) (n : ℕ) (z : Site dd) : cpow f n (e z) = cpow f n z := by
  induction n generalizing z with
  | zero =>
    have he : e z = 0 ↔ z = 0 := ⟨fun hz => e.injective (hz.trans (map_zero e).symm),
      fun hz => hz.symm ▸ map_zero e⟩
    simp [cpow, he]
  | succ n ih => exact conv_invariant e ih hf z

private theorem fourier_summable {f : Site dd → ℂ} (hf : Summable (fun x => ‖f x‖)) (k : Frequency) :
    Summable (fun x => ‖f x * character k x‖) := by
  simpa only [norm_mul, character_norm, mul_one] using hf

set_option maxHeartbeats 1000000 in
/-- [PROVED] Convolution of absolutely summable kernels transforms to a product of
Fourier series. -/
theorem fourierConvolution_proved : fourierConvolution := by
  intro f g hf hg k
  let F (z : Site dd) := (f z : ℂ) * character k z
  let H (z : Site dd) := (g z : ℂ) * character k z
  have hF : Summable (fun z => ‖F z‖) :=
    fourier_summable (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf) k
  have hH : Summable (fun z => ‖H z‖) :=
    fourier_summable (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hg) k
  have hprod := summable_mul_of_summable_norm hF hH
  have hrow (z : Site dd) : Summable (fun y => F (z - y) * H y) :=
    hprod.comp_injective (i := fun y => (z - y, y)) (fun _ _ h => congrArg Prod.snd h)
  unfold fourier
  change _ = (∑' z, F z) * (∑' z, H z)
  rw [tsum_mul_tsum_of_summable_norm hF hH, ← convIndices.tsum_eq (fun z => F z.1 * H z.2)]
  change _ = (∑' z : Site dd × Site dd, F (z.1 - z.2) * H z.2)
  have hprod' : Summable (fun z : Site dd × Site dd => F (z.1 - z.2) * H z.2) :=
    convIndices.summable_iff.mpr hprod
  rw [hprod'.tsum_prod' hrow]
  apply tsum_congr
  intro z
  change ((↑(∑' y, f (z - y) * g y) : ℂ) * character k z) = _
  rw [Complex.ofReal_tsum, ← tsum_mul_right]
  apply tsum_congr
  intro y
  rw [Complex.ofReal_mul, show character k z = character k (z - y) * character k y by
    rw [← character_add, sub_add_cancel]]
  dsimp only [F, H]
  ring

private theorem character_continuous (x : Site dd) : Continuous (fun k => character k x) := by
  unfold character phase
  fun_prop

private theorem fourier_coefficient_zero {f : Site dd → ℂ} (hf : Summable (fun x => ‖f x‖)) :
    torusIntegral (fourier f) = f 0 := by
  unfold torusIntegral fourier
  have hi (x : Site dd) : Integrable (fun k => f x * character k x) torusMeasure := by
    apply (integrable_const ‖f x‖).mono' ((continuous_const.mul (character_continuous x)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun k => by
      change ‖f x * character k x‖ ≤ ‖f x‖
      rw [norm_mul, character_norm, mul_one]
  have hs : Summable (fun x => ∫ k, ‖f x * character k x‖ ∂torusMeasure) := by
    simpa only [norm_mul, character_norm, mul_one, integral_const, probReal_univ, one_smul] using hf
  rw [← integral_tsum_of_summable_integral_norm hi hs, tsum_eq_single 0]
  · rw [integral_const_mul, ← show torusIntegral (fun k => character k 0) =
      ∫ k, character k 0 ∂torusMeasure from rfl, characterOrthogonality_proved]
    simp
  · intro x hx
    rw [integral_const_mul, ← show torusIntegral (fun k => character k x) =
      ∫ k, character k x ∂torusMeasure from rfl, characterOrthogonality_proved]
    simp [hx]

private theorem character_neg (k : Frequency) (x : Site dd) :
    character k (-x) = conj (character k x) := by
  have hp : phase k (-x) = -phase k x := by simp [phase, mul_neg, Finset.sum_neg_distrib]
  rw [character, character, hp, ← Complex.exp_conj]
  simp

private theorem fourier_of_even {f : Site dd → ℝ} (hf : ∀ x, f (-x) = f x) (k : Frequency) :
    fourier (fun x => (f x : ℂ)) k = ↑(fourierReal f k) := by
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [fourier, Complex.conj_tsum]
  simp only [map_mul, Complex.conj_ofReal, ← character_neg]
  have hh := (Equiv.neg (Site dd)).tsum_eq (fun x => (f x : ℂ) * character k x)
  change (∑' x, (f (-x) : ℂ) * character k (-x)) = _ at hh
  simpa only [hf] using hh

private theorem fourier_integrable {f : Site dd → ℂ} (hf : Summable (fun x => ‖f x‖)) :
    Integrable (fourier f) torusMeasure := by
  apply (integrable_const (∑' x, ‖f x‖)).mono'
  · exact (Measurable.tsum (fun x => (continuous_const.mul
      (character_continuous x)).measurable)).aestronglyMeasurable
  · filter_upwards with k
    have hs := norm_tsum_le_tsum_norm (fourier_summable hf k)
    simpa only [fourier, norm_mul, character_norm, mul_one] using hs

private theorem cpow_fourier {f : Site dd → ℝ} (hf : Summable f) (hf₀ : ∀ x, 0 ≤ f x)
    (n : ℕ) (k : Frequency) :
    fourier (fun x => (cpow f n x : ℂ)) k = fourier (fun x => (f x : ℂ)) k ^ n := by
  induction n with
  | zero =>
    rw [fourier, tsum_eq_single 0]
    · simp [cpow, character, phase]
    · intro x hx
      simp [cpow, hx]
  | succ n ih =>
    rw [cpow, fourierConvolution_proved _ _ ?_ ?_ k, ih, pow_succ]
    · simpa only [abs_of_nonneg ((cpow_summable hf hf₀ n).2 _)] using (cpow_summable hf hf₀ n).1
    · simpa only [abs_of_nonneg (hf₀ _)] using hf

private theorem ae_mem_torus_punctured :
    ∀ᵐ k ∂torusMeasure, k ∈ torusBox ∧ k ≠ 0 := by
  have hb : ∀ᵐ k ∂torusMeasure, k ∈ torusBox :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have h0 : torusMeasure {0} = 0 := by
    rw [torusMeasure, Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton 0),
      show volume ({0} ∩ torusBox) = 0 from measure_mono_null inter_subset_left (measure_singleton 0),
      smul_eq_mul, mul_zero]
  exact hb.and (ae_iff.mpr (by simpa using h0))

/-- [PROVED] The fourfold convolution with two steps is bounded by the return
integral using the infrared comparison and nonnegativity of the two-point symbol. -/
theorem V_four_two_le_return {p g : ℝ} (hs : Summable (tau p))
    (he : ∀ x, tau p (-x) = tau p x)
    (hpos : ∀ k ∈ torusBox, 0 ≤ fourierReal (tau p) k) (hIR : InfraredBound p g) :
    V p 4 2 0 ≤ g ^ 4 * returnIntegral := by
  let w := cpow (tau p) 4
  let R (k : Frequency) := stepSymbol k ^ 2 * fourierReal (tau p) k ^ 4
  have hτ (x : Site dd) : 0 ≤ tau p x := measureReal_nonneg
  have hw := cpow_summable hs hτ 4
  have hJ := cpow_summable J_summable J_nonneg 2
  have hJp : cpow J 2 = Jpow 2 := rfl
  have hsum : Summable (fun x => ‖(V p 4 2 x : ℂ)‖) := by
    simp only [V, ← hJp]
    simp only [Complex.norm_real, Real.norm_of_nonneg (conv_nonneg hw.2 hJ.2 _)]
    exact summable_conv hw.1 hJ.1 hw.2 hJ.2
  have hF (k : Frequency) : fourier (fun x => (V p 4 2 x : ℂ)) k = (R k : ℂ) := by
    rw [V, ← hJp, fourierConvolution_proved _ _ ?_ ?_ k, cpow_fourier hs hτ,
      cpow_fourier J_summable J_nonneg, fourier_of_even he, fourier_of_even J_neg]
    · change (fourierReal (tau p) k : ℂ) ^ 4 * (stepSymbol k : ℂ) ^ 2 = (R k : ℂ)
      simp only [R, Complex.ofReal_mul, Complex.ofReal_pow]
      exact mul_comm _ _
    · simpa only [abs_of_nonneg (hw.2 _)] using hw.1
    · simpa only [abs_of_nonneg (hJ.2 _)] using hJ.1
  have hIF := fourier_integrable hsum
  have hR : (fun k => RCLike.re (fourier (fun x => (V p 4 2 x : ℂ)) k)) = R :=
    funext fun k => by rw [hF]; rfl
  have hi : Integrable R torusMeasure := by
    rw [← hR]
    exact hIF.re
  have heq : (∫ k, R k ∂torusMeasure) = V p 4 2 0 := by
    rw [← hR, integral_re hIF]
    exact congrArg (RCLike.re (K := ℂ)) (fourier_coefficient_zero hsum)
  rw [← heq, returnIntegral, torusIntegral, ← integral_const_mul]
  refine integral_mono_ae hi (return_integrable_proved.const_mul _) ?_
  filter_upwards [ae_mem_torus_punctured] with k hk
  have hle := pow_le_pow_left₀ (hpos k hk.1) (hIR k hk.1 hk.2) 4
  have hb := mul_le_mul_of_nonneg_left hle (sq_nonneg (stepSymbol k))
  dsimp only [R]
  simpa only [mul_pow, mul_left_comm] using hb

open private walkIntegrand continuous_latticeCharacter from MSF10.PolygonBudget

private theorem Jpow_le_evenReturn (m n : ℕ) (hn : 2 * n ≤ m) (x : Site dd) :
    Jpow m x ≤ PolygonBudget.evenReturn n := by
  have hnorm (k : Frequency) :
      ‖walkIntegrand m x k‖ ≤ (20 : ℝ) ^ m * (stepSymbol k) ^ (2 * n) := by
    rw [walkIntegrand, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      ← character_eq_latticeCharacter, character_norm, mul_one]
    have hs (k : Frequency) : walkSymbol k = 20 * stepSymbol k := by rw [stepSymbol_eq]; ring
    rw [hs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20), mul_pow, pow_mul, ← sq_abs]
    exact mul_le_mul_of_nonneg_left
      (by rw [← pow_mul]; exact pow_le_pow_of_le_one (abs_nonneg _) (abs_stepSymbol_le_one k) hn)
      (by positivity)
  have hW : Integrable (walkIntegrand m x) (boxMeasure dd) :=
    continuous_integrable_box
      (((Complex.continuous_ofReal.comp continuous_walkSymbol).pow m).mul
        (continuous_latticeCharacter x))
  have hI : Integrable (fun k => (20 : ℝ) ^ m * stepSymbol k ^ (2 * n)) (boxMeasure dd) :=
    continuous_integrable_box (continuous_const.mul (stepSymbol_continuous.pow _))
  rw [Jpow_fourier, div_le_iff₀ (by positivity : 0 < (20 : ℝ) ^ m)]
  calc
    _ ≤ ‖PolygonBudget.walkCoefficient m x‖ := Complex.re_le_norm _
    _ ≤ ∫ k, ‖walkIntegrand m x k‖ ∂boxMeasure dd := norm_integral_le_integral_norm _
    _ ≤ ∫ k, (20 : ℝ) ^ m * stepSymbol k ^ (2 * n) ∂boxMeasure dd :=
      integral_mono hW.norm hI hnorm
    _ = _ := by
      simp_rw [integral_const_mul, stepSymbol_eq, div_pow, integral_div,
        PolygonBudget.evenReturn, PolygonBudget.walkMoment]
      ring

end Fourier

section Resolvent

private def econv (f g : Site dd → ℝ≥0∞) (x : Site dd) : ℝ≥0∞ :=
  ∑' y, f (x - y) * g y

private theorem econv_assoc (f g h : Site dd → ℝ≥0∞) :
    econv (econv f g) h = econv f (econv g h) := by
  funext z
  simp only [econv]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  conv_rhs => rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  have he := (Equiv.addRight a).tsum_eq (fun b => f (z - b) * (g (b - a) * h a))
  change (∑' b, f (z - (b + a)) * (g (b + a - a) * h a)) = _ at he
  have hsub (b : Site dd) : z - (b + a) = z - a - b := by rw [add_comm, sub_add_eq_sub_sub]
  simpa only [add_sub_cancel_right, hsub, mul_assoc] using he

private theorem econv_comm (f g : Site dd → ℝ≥0∞) : econv f g = econv g f := by
  funext x
  let e : Site dd ≃ Site dd :=
    ⟨fun y => x - y, fun y => x - y, fun _ => sub_sub_cancel _ _, fun _ => sub_sub_cancel _ _⟩
  calc
    _ = ∑' y, f (x - (x - y)) * g (x - y) := (e.tsum_eq _).symm
    _ = _ := by
      rw [econv]
      exact tsum_congr fun y => by rw [sub_sub_cancel, mul_comm]

private theorem econv_ofReal {f g : Site dd → ℝ} (hf : Summable f) (hg : Summable g)
    (h₀f : ∀ x, 0 ≤ f x) (h₀g : ∀ x, 0 ≤ g x) :
    econv (ENNReal.ofReal ∘ f) (ENNReal.ofReal ∘ g) = ENNReal.ofReal ∘ conv f g :=
  funext fun x => (toENNReal_conv hf hg h₀f h₀g x).symm

private theorem Jpow_econv_add (m n : ℕ) :
    econv (ENNReal.ofReal ∘ Jpow m) (ENNReal.ofReal ∘ Jpow n) =
      ENNReal.ofReal ∘ Jpow (m + n) := by
  have he (k : ℕ) : cpow J k = Jpow k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [cpow, Jpow, ih]
  have hs (k : ℕ) : Summable (Jpow k) := he k ▸ (cpow_summable J_summable J_nonneg k).1
  have h₀ (k : ℕ) (x : Site dd) : 0 ≤ Jpow k x := (Jpow_bounds k x).1
  induction n with
  | zero =>
    funext x
    rw [econv, tsum_eq_single 0]
    · simp [Jpow]
    · intro y hy
      simp [Jpow, hy]
  | succ n ih =>
    have hstep (k : ℕ) : ENNReal.ofReal ∘ Jpow (k + 1) =
        econv (ENNReal.ofReal ∘ Jpow k) (ENNReal.ofReal ∘ J) :=
      (econv_ofReal (hs k) J_summable (h₀ k) J_nonneg).symm
    change econv (ENNReal.ofReal ∘ Jpow m) (ENNReal.ofReal ∘ Jpow (n + 1)) = _
    rw [hstep, ← econv_assoc, ih, ← hstep]
    rfl

private def greenSeries (j : ℕ) (x : Site dd) : ℝ≥0∞ :=
  ∑' n : ℕ, (Nat.choose (n + j) j : ℝ≥0∞) * ENNReal.ofReal (Jpow n x)

private theorem greenSeries_zero : greenSeries 0 = ENNReal.ofReal ∘ G := by
  funext x
  have h := ENNReal.ofReal_tsum_of_nonneg (fun n => (Jpow_bounds n x).1) (subcrit02_proved x).1
  simpa only [greenSeries, G, Function.comp_apply, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    using h.symm

private theorem econv_tsum_left {ι : Type*} (f : ι → Site dd → ℝ≥0∞) (g : Site dd → ℝ≥0∞) (z : Site dd) :
    econv (fun x => ∑' i, f i x) g z = ∑' i, econv (f i) g z := by
  simp only [econv]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]

private theorem greenSeries_succ (j : ℕ) : econv (greenSeries j) (greenSeries 0) = greenSeries (j + 1) := by
  funext z
  have hscaled (n m : ℕ) (c : ℝ≥0∞) :
      econv (fun x => c * ENNReal.ofReal (Jpow n x)) (ENNReal.ofReal ∘ Jpow m) z =
        c * ENNReal.ofReal (Jpow (n + m) z) := by
    simp only [econv, Function.comp_apply, mul_assoc, ENNReal.tsum_mul_left]
    exact congrArg (c * ·) (congrFun (Jpow_econv_add n m) z)
  have hstep (n : ℕ) :
      econv (fun x => (↑((n + j).choose j) : ℝ≥0∞) * ENNReal.ofReal (Jpow n x)) (greenSeries 0) z =
        ∑' m : ℕ, (↑((n + j).choose j) : ℝ≥0∞) * ENNReal.ofReal (Jpow (n + m) z) := by
    rw [show greenSeries 0 = (fun x => ∑' m : ℕ, ENNReal.ofReal (Jpow m x)) by
      funext x
      simp [greenSeries]]
    rw [econv_comm, econv_tsum_left]
    exact tsum_congr fun m => (congrFun (econv_comm _ _) z).trans (hscaled n m _)
  rw [show greenSeries j = (fun x => ∑' n : ℕ,
    (↑((n + j).choose j) : ℝ≥0∞) * ENNReal.ofReal (Jpow n x)) from rfl, econv_tsum_left]
  simp_rw [hstep, ← ENNReal.tsum_prod]
  unfold greenSeries
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk, tsum_fintype]
  have hx (x : ↥(Finset.HasAntidiagonal.antidiagonal n)) : x.val.1 + x.val.2 = n :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp x.property
  simp_rw [hx, ← Finset.sum_mul, ← Nat.cast_sum]
  congr 2
  change (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).attach, (x.val.1 + j).choose j) = _
  calc
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (p.1 + j).choose j :=
      Finset.sum_attach _ (fun p : ℕ × ℕ => (p.1 + j).choose j)
    _ = _ := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => (a + j).choose j)]
      simpa only [Nat.add_assoc] using Nat.sum_range_add_choose n j

private theorem greenSeries_summable (j : ℕ) (hj : j ≤ 3) (x : Site dd) :
    Summable (fun n : ℕ => (Nat.choose (n + j) j : ℝ) * Jpow n x) := by
  have hbound (ε : ℕ) (he : ε ≤ 1) :
      Summable (fun n : ℕ => (Nat.choose (2 * n + ε + j) j : ℝ) * Jpow (2 * n + ε) x) := by
    apply (summable_nat_add_iff 1).mp
    have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have hshift : Summable (fun n : ℕ => 1 / (↑(n + 1) : ℝ) ^ 2) :=
      hsum.comp_injective (i := fun n : ℕ => n + 1) (add_left_injective 1)
    refine Summable.of_nonneg_of_le ?_ ?_ (hshift.mul_left (216 * 59 : ℝ))
    · intro n
      exact mul_nonneg (Nat.cast_nonneg _) (Jpow_bounds _ _).1
    · intro n
      let m := n + 1
      have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
      have hbase : 2 * m + ε + j ≤ 6 * m := by dsimp only [m]; omega
      have hpos : (1 : ℝ) ≤ (2 * m + ε + j : ℕ) := by
        exact_mod_cast (show 1 ≤ 2 * m + ε + j by dsimp only [m]; omega)
      have hc : (Nat.choose (2 * m + ε + j) j : ℝ) ≤ 216 * (m : ℝ) ^ 3 := by
        calc
          _ ≤ (↑(2 * m + ε + j) : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow (2 * m + ε + j) j
          _ ≤ (↑(2 * m + ε + j) : ℝ) ^ 3 := pow_le_pow_right₀ hpos hj
          _ ≤ (↑(6 * m) : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hbase) _
          _ = _ := by push_cast; ring
      have hb : Jpow (2 * m + ε) x ≤ 59 / (m : ℝ) ^ 5 :=
        (Jpow_le_evenReturn _ _ (by omega) x).trans
          (PolygonBudget.walkMoment_tail_bound m (by dsimp only [m]; omega))
      change (Nat.choose (2 * m + ε + j) j : ℝ) * Jpow (2 * m + ε) x ≤ 216 * 59 * (1 / (m : ℝ) ^ 2)
      calc
        _ ≤ (216 * (m : ℝ) ^ 3) * (59 / (m : ℝ) ^ 5) :=
          mul_le_mul hc hb (Jpow_bounds _ _).1 (by positivity)
        _ = _ := by field_simp
  exact (by simpa only [add_zero] using hbound 0 (by decide) :
    Summable (fun n : ℕ => (Nat.choose (2 * n + j) j : ℝ) * Jpow (2 * n) x)).even_add_odd
      (hbound 1 le_rfl)

private theorem greenSeries_ne_top (j : ℕ) (hj : j ≤ 3) (x : Site dd) : greenSeries j x ≠ ⊤ := by
  have hf (n : ℕ) : 0 ≤ (Nat.choose (n + j) j : ℝ) * Jpow n x :=
    mul_nonneg (Nat.cast_nonneg _) (Jpow_bounds n x).1
  have he := ENNReal.ofReal_tsum_of_nonneg hf (greenSeries_summable j hj x)
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at he
  rw [show greenSeries j x = _ from he.symm]
  exact ENNReal.ofReal_ne_top

private theorem summable_of_econv_ne_top {f g : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {z : Site dd} (h : econv (ENNReal.ofReal ∘ f) (ENNReal.ofReal ∘ g) z ≠ ⊤) :
    Summable (fun x => f (z - x) * g x) := by
  simp only [econv, Function.comp_apply, ← ENNReal.ofReal_mul (hf _)] at h
  have hs := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp h
  simpa only [Real.coe_toNNReal _ (mul_nonneg (hf _) (hg _))] using hs

private theorem cpowG_nonneg (j : ℕ) (x : Site dd) : 0 ≤ cpow G j x := by
  induction j generalizing x with
  | zero =>
    unfold cpow
    split <;> norm_num
  | succ j ih => exact conv_nonneg ih (fun _ => tsum_nonneg fun n => (Jpow_bounds n _).1) x

private theorem cpowG_eq_greenSeries (j : ℕ) (hj : j ≤ 3) :
    ENNReal.ofReal ∘ cpow G (j + 1) = greenSeries j := by
  induction j with
  | zero => rw [cpow_one, greenSeries_zero]
  | succ j ih =>
    have h := ih (by omega)
    have he : econv (ENNReal.ofReal ∘ cpow G (j + 1)) (ENNReal.ofReal ∘ G) = greenSeries (j + 1) := by
      rw [h, ← greenSeries_zero, greenSeries_succ]
    funext z
    have hs := summable_of_econv_ne_top (cpowG_nonneg (j + 1)) (by simpa only [cpow_one] using cpowG_nonneg 1)
      (z := z) (by rw [he]; exact greenSeries_ne_top _ hj z)
    change ENNReal.ofReal (conv (cpow G (j + 1)) G z) = _
    rw [conv, ENNReal.ofReal_tsum_of_nonneg
      (fun x => mul_nonneg (cpowG_nonneg (j + 1) _) (by simpa only [cpow_one] using cpowG_nonneg 1 x)) hs]
    simp_rw [ENNReal.ofReal_mul (cpowG_nonneg (j + 1) _)]
    exact congrFun he z

private theorem cpowG_summable_term (j : ℕ) (hj : j ≤ 2) (z : Site dd) :
    Summable (fun x => cpow G (j + 1) (z - x) * G x) := by
  apply summable_of_econv_ne_top (cpowG_nonneg _) (by simpa only [cpow_one] using cpowG_nonneg 1)
  rw [cpowG_eq_greenSeries j (by omega), ← greenSeries_zero, greenSeries_succ]
  exact greenSeries_ne_top _ (by omega) z

private theorem green_equation (x : Site dd) :
    G x = originMass x + 1 / 20 * adjacency G x := by
  have hs (y : Site dd) : Summable (fun n => Jpow n y) := (subcrit02_proved y).1
  unfold G
  rw [(hs x).tsum_eq_zero_add, adjacency_tsum Jpow hs, ← tsum_mul_left]
  simp_rw [Jpow_succ_eq]
  rfl

private theorem fullWalkInverse_apply (x y : Site dd) :
    fullWalkInverse (1 / 19) x y = (matrixId x y - J (y - x)) / alpha := by
  rw [fullWalkInverse, adj_sub]
  by_cases hx : x = y
  · subst y
    norm_num [matrixId, J, alpha, spreadAdj]
  · by_cases hj : spreadAdj 1 0 (y - x) <;> norm_num [matrixId, J, alpha, hx, hj]

private theorem J_support_sum (f : Site dd → ℝ) :
    (∑' t, J t * f t) = 1 / 20 * ∑ t ∈ unitSteps dd, f t := by
  rw [tsum_eq_sum (s := unitSteps dd), Finset.mul_sum]
  · exact Finset.sum_congr rfl fun t ht => by
      have ha : spreadAdj 1 (0 : Site dd) t := mem_unitSteps.mp ht
      simp [J, ha]
  · intro t ht
    have hn : ¬ spreadAdj 1 (0 : Site dd) t := fun h => ht (mem_unitSteps.mpr h)
    simp [J, hn]

private theorem econv_step (f : Site dd → ℝ) (hf : ∀ x, 0 ≤ f x) (z : Site dd) :
    econv (ENNReal.ofReal ∘ f) (ENNReal.ofReal ∘ J) z =
      ENNReal.ofReal (1 / 20 * adjacency f z) := by
  have hsum : Summable (fun x => J x * f (z - x)) :=
    summable_of_ne_finset_zero (s := unitSteps dd) fun x hx => by
      have h : ¬ spreadAdj 1 (0 : Site dd) x := fun he => hx (mem_unitSteps.mpr he)
      simp [J, h]
  simp only [adjacency]
  rw [← J_support_sum (fun x => f (z - x)), ENNReal.ofReal_tsum_of_nonneg
    (fun x => mul_nonneg (J_nonneg x) (hf _)) hsum, econv]
  exact tsum_congr fun x => by rw [ENNReal.ofReal_mul (J_nonneg x), mul_comm]; rfl

private theorem greenSeries_step_zero :
    greenSeries 0 = (ENNReal.ofReal ∘ Jpow 0) +
      econv (greenSeries 0) (ENNReal.ofReal ∘ J) := by
  funext z
  rw [greenSeries_zero, Pi.add_apply, econv_step G (by simpa only [cpow_one] using cpowG_nonneg 1),
    Function.comp_apply, green_equation z, ENNReal.ofReal_add]
  · rfl
  · change 0 ≤ Jpow 0 z
    exact (Jpow_bounds 0 z).1
  · simp only [adjacency]
    rw [← J_support_sum]
    exact tsum_nonneg fun x => mul_nonneg (J_nonneg x) (tsum_nonneg fun n => (Jpow_bounds n _).1)

private theorem econv_delta_right (f : Site dd → ℝ≥0∞) : econv f (ENNReal.ofReal ∘ Jpow 0) = f := by
  funext z
  rw [econv, tsum_eq_single 0]
  · simp [Jpow]
  · intro x hx
    simp [Jpow, hx]

private theorem econv_add_right (f g h : Site dd → ℝ≥0∞) :
    econv f (g + h) = econv f g + econv f h := by
  funext x
  simp only [econv, Pi.add_apply, mul_add, ENNReal.tsum_add]

private theorem greenSeries_step (j : ℕ) :
    greenSeries (j + 1) = greenSeries j +
      econv (greenSeries (j + 1)) (ENNReal.ofReal ∘ J) := by
  calc
    greenSeries (j + 1) = econv (greenSeries j) (greenSeries 0) := (greenSeries_succ j).symm
    _ = econv (greenSeries j) ((ENNReal.ofReal ∘ Jpow 0) + econv (greenSeries 0) (ENNReal.ofReal ∘ J)) :=
      congrArg (econv (greenSeries j)) greenSeries_step_zero
    _ = _ := by rw [econv_add_right, econv_delta_right, ← econv_assoc, greenSeries_succ]

private theorem cpowG_equation (j : ℕ) (hj : j ≤ 3) (z : Site dd) :
    cpow G (j + 1) z = cpow G j z + 1 / 20 * adjacency (cpow G (j + 1)) z := by
  cases j with
  | zero =>
    rw [cpow_one]
    exact green_equation z
  | succ j =>
    have h := congrFun (greenSeries_step j) z
    rw [← cpowG_eq_greenSeries (j + 1) hj, ← cpowG_eq_greenSeries j (by omega),
      Pi.add_apply, econv_step _ (cpowG_nonneg _), Function.comp_apply, Function.comp_apply,
      ← ENNReal.ofReal_add (cpowG_nonneg _ _) (by
        simp only [adjacency]
        rw [← J_support_sum]
        exact tsum_nonneg fun x => mul_nonneg (J_nonneg x) (cpowG_nonneg _ _))] at h
    refine (ENNReal.ofReal_eq_ofReal_iff (cpowG_nonneg _ _) (add_nonneg (cpowG_nonneg _ _) ?_)).mp h
    simp only [adjacency]
    rw [← J_support_sum]
    exact tsum_nonneg fun x => mul_nonneg (J_nonneg x) (cpowG_nonneg _ _)

private theorem latticeId_left (A : LatticeMatrix) (x y : Site dd) :
    matrixMul matrixId A x y = A x y := by
  rw [matrixMul, tsum_eq_single x]
  · simp [matrixId]
  · intro z hz
    simp [matrixId, Ne.symm hz]

private theorem latticeId_right (A : LatticeMatrix) (x y : Site dd) :
    matrixMul A matrixId x y = A x y := by
  rw [matrixMul, tsum_eq_single y]
  · simp [matrixId]
  · intro z hz
    simp [matrixId, hz]

/-- [PROVED] The full-lattice nonbacktracking kernel inverts its finite-range
inverse on both sides at the endpoint parameter `1 / 19`. -/
theorem fullWalk_inverse_proved :
    matrixMul fullWalkKernel (fullWalkInverse (1 / 19)) = matrixId ∧
      matrixMul (fullWalkInverse (1 / 19)) fullWalkKernel = matrixId := by
  have hα : alpha ≠ 0 := by norm_num [alpha]
  have hm (x y : Site dd) : originMass (y - x) = matrixId x y := by
    simp [originMass, matrixId, sub_eq_zero, eq_comm]
  have hG (x y : Site dd) : G (y - x) - 1 / 20 * adjacency G (y - x) = matrixId x y := by
    rw [← hm]
    linarith only [green_equation (y - x)]
  constructor
  · funext x y
    rw [matrixMul]
    simp_rw [fullWalkInverse_apply, fullWalkKernel,
      show ∀ a b : ℝ, alpha * a * (b / alpha) = a * b from fun a b => by field_simp]
    simp_rw [mul_sub]
    let e : Site dd ≃ Site dd :=
      ⟨fun t => y - t, fun t => y - t, fun _ => sub_sub_cancel _ _, fun _ => sub_sub_cancel _ _⟩
    have he (f : Site dd → ℝ) : (∑' z, f (y - z)) = ∑' z, f z := e.tsum_eq f
    have hJ : Summable (fun z => G (z - x) * J (y - z)) := by
      apply summable_of_ne_finset_zero (s := (unitSteps dd).image e)
      intro z hz
      have hn : ¬ spreadAdj 1 0 (y - z) := fun h =>
        hz (Finset.mem_image.mpr ⟨y - z, mem_unitSteps.mpr h, sub_sub_cancel _ _⟩)
      simp [J, hn]
    have hI : Summable (fun z => G (z - x) * matrixId z y) :=
      summable_of_ne_finset_zero (s := {y}) fun z hz => by
        simp [matrixId, (show z ≠ y by simpa using hz)]
    rw [hI.tsum_sub hJ, show (∑' z, G (z - x) * matrixId z y) =
      matrixMul (fun a b => G (b - a)) matrixId x y from rfl, latticeId_right]
    have hk : (∑' z, G (z - x) * J (y - z)) = 1 / 20 * adjacency G (y - x) := by
      calc
        _ = ∑' t, J t * G (y - x - t) := by
          rw [← he (fun t => J t * G (y - x - t))]
          apply tsum_congr
          intro z
          rw [mul_comm, show y - x - (y - z) = z - x by abel]
        _ = _ := J_support_sum _
    rw [hk]
    exact hG x y
  · funext x y
    rw [matrixMul]
    simp_rw [fullWalkInverse_apply, fullWalkKernel,
      show ∀ a b : ℝ, (a / alpha) * (alpha * b) = a * b from fun a b => by field_simp]
    simp_rw [sub_mul]
    have hI : Summable (fun z => matrixId x z * G (y - z)) :=
      summable_of_ne_finset_zero (s := {x}) fun z hz => by
        simp [matrixId, (show x ≠ z by simpa [eq_comm] using hz)]
    have hJ : Summable (fun z => J (z - x) * G (y - z)) := by
      apply summable_of_ne_finset_zero (s := (unitSteps dd).image (fun t => x + t))
      intro z hz
      have hn : ¬ spreadAdj 1 0 (z - x) := fun h => hz (Finset.mem_image.mpr
        ⟨z - x, mem_unitSteps.mpr h, by abel⟩)
      simp [J, hn]
    rw [hI.tsum_sub hJ, show (∑' z, matrixId x z * G (y - z)) =
      matrixMul matrixId (fun a b => G (b - a)) x y from rfl, latticeId_left]
    have hshift := (Equiv.addLeft x).tsum_eq (fun z => J (z - x) * G (y - z))
    have hk : (∑' z, J (z - x) * G (y - z)) = 1 / 20 * adjacency G (y - x) := by
      rw [← hshift]
      change (∑' t, J (x + t - x) * G (y - (x + t))) = _
      simp_rw [add_sub_cancel_left, sub_add_eq_sub_sub]
      exact J_support_sum _
    rw [hk]
    exact hG x y

private def walkIncrements {n : ℕ} (w : Fin (n + 1) → Site dd) : List (Site dd) :=
  List.ofFn fun i : Fin n => w i.succ - w i.castSucc

private theorem walkIncrements_sum {n : ℕ} (w : Fin (n + 1) → Site dd) :
    (walkIncrements w).sum = w (Fin.last n) - w 0 := by
  rw [walkIncrements, List.sum_ofFn]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h := ih (fun i => w i.succ)
    change (∑ i : Fin n, (w i.succ.succ - w i.castSucc.succ)) =
      w (Fin.last (n + 1)) - w ((0 : Fin (n + 1)).succ) at h
    rw [show (∑ i : Fin n, (w i.succ.succ - w i.succ.castSucc)) =
        ∑ i : Fin n, (w i.succ.succ - w i.castSucc.succ) from
      Finset.sum_congr rfl fun (i : Fin n) _ => by
        rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext rfl], h]
    change w ((0 : Fin (n + 1)).succ) - w 0 +
      (w (Fin.last (n + 1)) - w ((0 : Fin (n + 1)).succ)) = _
    abel

private theorem walkIncrements_injOn {n : ℕ} {a : Site dd} :
    InjOn (walkIncrements (n := n)) {w | w 0 = a} := by
  intro w hw z hz he
  have hd := List.ofFn_injective he
  funext i
  induction i using Fin.induction with
  | zero => exact hw.trans hz.symm
  | succ i ih =>
    have h := congrFun hd i
    change w i.succ - w i.castSucc = z i.succ - z i.castSucc at h
    rwa [ih, sub_left_inj] at h

private theorem puncturedWalks_subset_nb {u v a b : Site dd} {n : ℕ}
    {w : Fin (n + 1) → Site dd} (hw : w ∈ puncturedWalks u v a b n) :
    walkIncrements w ∈ nbEnding n (b - a) := by
  obtain ⟨hstart, hend, hstep, hnb⟩ := hw
  apply mem_nbEnding.mpr
  refine ⟨List.length_ofFn, ?_, ?_, ?_⟩
  · rw [walkIncrements_sum, hend, hstart]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (adj_sub _ _).mp (hstep i).1
  · rw [avoidsReturn_two_iff, walkIncrements, List.isChain_ofFn]
    intro i hi he
    let l : Fin (n + 1) := ⟨i, by omega⟩
    let m : Fin (n + 1) := ⟨i + 1, by omega⟩
    let r : Fin (n + 1) := ⟨i + 2, by omega⟩
    change w m - w l = -(w r - w m) at he
    rw [neg_sub, sub_right_inj] at he
    exact hnb l m r rfl rfl he

private theorem puncturedWalks_count_le (u v a b : Site dd) (n : ℕ) :
    (puncturedWalks u v a b n).ncard ≤ Subcritical.nbCount n (b - a) := by
  rw [nbCount_eq_card, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn walkIncrements (fun _ hw => puncturedWalks_subset_nb hw)
    (walkIncrements_injOn.mono fun _ hw => hw.1)

/-- [PROVED] The deleted nonbacktracking series converges at `1 / 19` and is
dominated by the full-lattice nonbacktracking kernel. -/
theorem puncturedWalkKernel_le_full (u v a b : Site dd) :
    Summable (fun n => ((puncturedWalks u v a b n).ncard : ℝ) * (1 / 19) ^ n) ∧
      0 ≤ puncturedWalkKernel u v (1 / 19) a b ∧
      puncturedWalkKernel u v (1 / 19) a b ≤ fullWalkKernel a b := by
  have hq : (Subcritical.branching dd)⁻¹ = (1 / 19 : ℝ) := by norm_num [Subcritical.branching]
  have h := (subcrit02_proved (b - a)).2.2
  rw [hq] at h
  have h₀ (n : ℕ) : 0 ≤ ((puncturedWalks u v a b n).ncard : ℝ) * (1 / 19) ^ n := by positivity
  have hle (n : ℕ) := mul_le_mul_of_nonneg_right
    (show ((puncturedWalks u v a b n).ncard : ℝ) ≤ Subcritical.nbCount n (b - a) by
      exact_mod_cast puncturedWalks_count_le u v a b n) (by positivity : 0 ≤ (1 / 19 : ℝ) ^ n)
  have hs := Summable.of_nonneg_of_le h₀ hle h.1
  refine ⟨hs, tsum_nonneg h₀, ?_⟩
  rw [puncturedWalkKernel, fullWalkKernel, show alpha = (1 - 1 / 19 : ℝ) by norm_num [alpha],
    ← h.2.1]
  exact Summable.tsum_le_tsum hle hs h.1

private theorem puncturedWalks_reverse (u v a b : Site dd) (n : ℕ) :
    Set.BijOn (fun (w : Fin (n + 1) → Site dd) i => w i.rev)
      (puncturedWalks u v a b n) (puncturedWalks u v b a n) := by
  have hm (x y : Site dd) : MapsTo (fun (w : Fin (n + 1) → Site dd) i => w i.rev)
      (puncturedWalks u v x y n) (puncturedWalks u v y x n) := by
    rintro w ⟨hstart, hend, hstep, hnb⟩
    refine ⟨by simpa only [Fin.rev_zero] using hend, by simpa only [Fin.rev_last] using hstart, ?_, ?_⟩
    · intro i
      have h := hstep i.rev
      change spreadAdj 1 (w i.castSucc.rev) (w i.succ.rev) ∧ s(w i.castSucc.rev, w i.succ.rev) ≠ s(u, v)
      rw [Fin.rev_castSucc, Fin.rev_succ, Sym2.eq_swap]
      exact ⟨SimpleGraph.Adj.symm (G := spreadGraph dd 1) h.1, h.2⟩
    · intro i j k hij hjk he
      apply hnb k.rev j.rev i.rev _ _ he.symm
      · simp only [Fin.val_rev]
        omega
      · simp only [Fin.val_rev]
        omega
  refine ⟨hm a b, ?_, ?_⟩
  · intro w _ z _ h
    funext i
    simpa only [Fin.rev_rev] using congrFun h i.rev
  · intro w hw
    refine ⟨fun i => w i.rev, hm b a hw, ?_⟩
    funext i
    simp

/-- [PROVED] Reversing the finite walks makes the deleted nonbacktracking kernel
symmetric in its two arguments. -/
theorem puncturedWalkKernel_symm (u v a b : Site dd) (q : ℝ) :
    puncturedWalkKernel u v q a b = puncturedWalkKernel u v q b a := by
  unfold puncturedWalkKernel
  exact tsum_congr fun n => by rw [(puncturedWalks_reverse u v a b n).ncard_eq]

private def puncturedAdj (u v a b : Site dd) : Prop :=
  spreadAdj 1 a b ∧ s(a, b) ≠ s(u, v)

private theorem puncturedAdj_symm {u v a b : Site dd} (h : puncturedAdj u v a b) :
    puncturedAdj u v b a :=
  ⟨SimpleGraph.Adj.symm (G := spreadGraph dd 1) h.1, by rw [Sym2.eq_swap]; exact h.2⟩

private def puncturedNeighbours (u v a : Site dd) : Finset (Site dd) :=
  ((unitSteps dd).image (a + ·)).filter fun b => s(a, b) ≠ s(u, v)

private theorem mem_puncturedNeighbours {u v a b : Site dd} :
    b ∈ puncturedNeighbours u v a ↔ puncturedAdj u v a b := by
  have h : b ∈ (unitSteps dd).image (a + ·) ↔ spreadAdj 1 a b := by
    rw [adj_sub, Finset.mem_image]
    exact ⟨fun ⟨z, hz, he⟩ => (show b - a = z by rw [← he]; abel) ▸ mem_unitSteps.mp hz,
      fun hb => ⟨b - a, mem_unitSteps.mpr hb, by abel⟩⟩
  simp only [puncturedNeighbours, Finset.mem_filter, puncturedAdj, h]

private def tailWalks (u v prev a b : Site dd) (n : ℕ) : Set (Fin (n + 1) → Site dd) :=
  {w ∈ puncturedWalks u v a b n | ∀ i : Fin n, i.val = 0 → w i.succ ≠ prev}

private theorem puncturedWalks_cons {u v a b : Site dd} {n : ℕ} (w : Fin (n + 1) → Site dd) :
    Fin.cons a w ∈ puncturedWalks u v a b (n + 1) ↔
      puncturedAdj u v a (w 0) ∧ w ∈ tailWalks u v a (w 0) b n := by
  constructor
  · rintro ⟨_, hb, hstep, hnb⟩
    refine ⟨hstep 0, ⟨rfl, hb, fun i => hstep i.succ, ?_⟩, ?_⟩
    · intro i j k hij hjk
      exact hnb i.succ j.succ k.succ (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega)
    · intro i hi he
      exact hnb 0 (0 : Fin (n + 1)).succ i.succ.succ rfl
        (by simp only [Fin.val_succ, Fin.val_zero]; omega) he.symm
  · rintro ⟨hadj, ⟨_, hb, hstep, hnb⟩, hfirst⟩
    refine ⟨rfl, hb, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact hadj
      | succ i => exact hstep i
    · intro i j k hij hjk he
      induction i using Fin.cases with
      | zero =>
        have hj : j.val = 1 := hij.symm
        have hk : k.val = 2 := by omega
        let l : Fin n := ⟨0, by omega⟩
        have hkl : k = l.succ.succ := Fin.ext hk
        rw [hkl] at he
        exact hfirst l rfl he.symm
      | succ i =>
        have hi : i.val + 1 + 1 = j.val := hij
        let j' : Fin (n + 1) := ⟨j.val - 1, by omega⟩
        let k' : Fin (n + 1) := ⟨k.val - 1, by omega⟩
        have hk' : k = k'.succ := Fin.ext (by change k.val = (k.val - 1) + 1; omega)
        rw [hk'] at he
        exact hnb i j' k'
          (by change i.val + 1 = j.val - 1; omega)
          (by change (j.val - 1) + 1 = k.val - 1; omega) he

private theorem puncturedWalks_finite (u v a b : Site dd) (n : ℕ) :
    (puncturedWalks u v a b n).Finite :=
  (Finset.finite_toSet (nbEnding n (b - a))).of_injOn (fun _ hw => puncturedWalks_subset_nb hw)
    (walkIncrements_injOn.mono fun _ hw => hw.1)

private theorem tailWalks_finite (u v prev a b : Site dd) (n : ℕ) :
    (tailWalks u v prev a b n).Finite :=
  (puncturedWalks_finite u v a b n).subset fun _ hw => hw.1

private theorem subtype_heq {α : Type*} {S T : Set α} (hST : S = T) {x : S} {y : T}
    (hxy : x.val = y.val) : HEq x y := by
  subst T
  exact heq_of_eq (Subtype.ext hxy)

private theorem puncturedWalks_first_step (u v a b : Site dd) (n : ℕ) :
    (puncturedWalks u v a b (n + 1)).ncard =
      ∑ x ∈ puncturedNeighbours u v a, (tailWalks u v a x b n).ncard := by
  let N := puncturedNeighbours u v a
  have htail (w : puncturedWalks u v a b (n + 1)) :
      puncturedAdj u v a (Fin.tail w.val 0) ∧
      Fin.tail w.val ∈ tailWalks u v a (Fin.tail w.val 0) b n := by
    apply (puncturedWalks_cons (Fin.tail w.val)).mp
    have hstart : w.val 0 = a := w.property.1
    rw [(congrArg (fun x => Fin.cons x (Fin.tail w.val)) hstart.symm).trans (Fin.cons_self_tail w.val)]
    exact w.property
  let e : ↥(puncturedWalks u v a b (n + 1)) ≃ (Σ x : ↥N, ↥(tailWalks u v a x.val b n)) :=
    { toFun := fun w => ⟨⟨Fin.tail w.val 0, mem_puncturedNeighbours.mpr (htail w).1⟩,
        ⟨Fin.tail w.val, (htail w).2⟩⟩
      invFun := fun z => ⟨Fin.cons a z.2.val, (puncturedWalks_cons z.2.val).mpr (by
        have h : z.2.val 0 = z.1.val := z.2.property.1.1
        rw [h]
        exact ⟨mem_puncturedNeighbours.mp z.1.property, z.2.property⟩)⟩
      left_inv := fun w => Subtype.ext (by
        change Fin.cons a (Fin.tail w.val) = w.val
        have hstart : w.val 0 = a := w.property.1
        exact (congrArg (fun x => Fin.cons x (Fin.tail w.val)) hstart.symm).trans
          (Fin.cons_self_tail w.val))
      right_inv := fun z => by
        have h : (z.2.val 0 : Site dd) = z.1.val := z.2.property.1.1
        have htail' : Fin.tail (Fin.cons (α := fun _ => Site dd) a z.2.val) = z.2.val :=
          Fin.tail_cons _ _
        have hz : Fin.cons a z.2.val ∈ puncturedWalks u v a b (n + 1) :=
          (puncturedWalks_cons z.2.val).mpr (h.symm ▸
            ⟨mem_puncturedNeighbours.mp z.1.property, z.2.property⟩)
        let w : ↥(puncturedWalks u v a b (n + 1)) := ⟨Fin.cons a z.2.val, hz⟩
        have hhead : (⟨Fin.tail w.val 0, mem_puncturedNeighbours.mpr (htail w).1⟩ : ↥N) = z.1 :=
          Subtype.ext ((congrFun htail' 0).trans h)
        exact Sigma.ext hhead (subtype_heq (congrArg (fun x : ↥N => tailWalks u v a x.val b n) hhead)
          htail') }
  have (x : N) : Finite (tailWalks u v a x.val b n) := tailWalks_finite u v a x.val b n
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_coe_set_eq]
  exact Finset.sum_attach N (fun x => (tailWalks u v a x b n).ncard)

private theorem tailWalks_partition {u v a x b : Site dd} (hax : puncturedAdj u v a x) (n : ℕ) :
    (puncturedWalks u v a b (n + 1)).ncard =
      (tailWalks u v x a b (n + 1)).ncard + (tailWalks u v a x b n).ncard := by
  let W := {w ∈ puncturedWalks u v a b (n + 1) | w ((0 : Fin (n + 1)).succ) = x}
  have hW : W.Finite := (puncturedWalks_finite u v a b (n + 1)).subset fun _ hw => hw.1
  have he : Set.BijOn (Fin.cons a) (tailWalks u v a x b n) W := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      have h : w 0 = x := hw.1.1
      exact ⟨(puncturedWalks_cons w).mpr (h.symm ▸ ⟨hax, hw⟩), h⟩
    · intro w _ z _ h
      exact (congrArg Fin.tail h)
    · intro w hw
      have hstart : w 0 = a := hw.1.1
      have hcons : Fin.cons a (Fin.tail w) = w := by rw [← hstart, Fin.cons_self_tail]
      have h := (puncturedWalks_cons (Fin.tail w)).mp (hcons ▸ hw.1)
      exact ⟨Fin.tail w, hw.2 ▸ h.2, hcons⟩
  have hsplit : puncturedWalks u v a b (n + 1) = tailWalks u v x a b (n + 1) ∪ W := by
    ext w
    constructor
    · intro hw
      by_cases h : w ((0 : Fin (n + 1)).succ) = x
      · exact Or.inr ⟨hw, h⟩
      · exact Or.inl ⟨hw, fun i hi => (Fin.ext hi : i = 0).symm ▸ h⟩
    · rintro (hw | hw) <;> exact hw.1
  rw [hsplit, Set.ncard_union_eq _ (tailWalks_finite u v x a b (n + 1)) hW, ← he.ncard_eq]
  exact Set.disjoint_left.mpr fun _ h h' => h.2 0 rfl h'.2

private def walkQ : ℝ := 1 / 19

private theorem walkQ_pos : 0 < walkQ := by norm_num [walkQ]

private def tailKernel (u v prev a b : Site dd) : ℝ :=
  ∑' n : ℕ, ((tailWalks u v prev a b n).ncard : ℝ) * walkQ ^ n

private theorem tailKernel_summable (u v prev a b : Site dd) :
    Summable (fun n : ℕ => ((tailWalks u v prev a b n).ncard : ℝ) * walkQ ^ n) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg walkQ_pos.le n)) _
    (puncturedWalkKernel_le_full u v a b).1
  intro n
  have h := Set.ncard_le_ncard (fun _ hw => hw.1 : tailWalks u v prev a b n ⊆ puncturedWalks u v a b n)
    (puncturedWalks_finite u v a b n)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (pow_nonneg walkQ_pos.le _)

private theorem puncturedWalks_zero (u v a b : Site dd) :
    ((puncturedWalks u v a b 0).ncard : ℝ) = matrixId a b := by
  have h : puncturedWalks u v a b 0 = if a = b then {fun _ => a} else ∅ := by
    ext f
    have hlast : Fin.last 0 = 0 := rfl
    have hf : f = (fun _ => a) ↔ f 0 = a := by
      refine ⟨fun h => congrFun h 0, fun h => funext fun i => ?_⟩
      rwa [show i = 0 from Fin.ext (by have hi := i.isLt; omega)]
    by_cases hab : a = b
    · subst b
      simp [puncturedWalks, hf, show ∀ k : Fin 1, k = 0 from fun _ => Subsingleton.elim _ _]
    · have hnot : ¬ (f 0 = a ∧ f 0 = b) := fun hh => hab (hh.1.symm.trans hh.2)
      simp [puncturedWalks, hlast, hab, hnot]
  rw [h]
  split <;> simp [matrixId, *]

private theorem tailWalks_zero (u v a x b : Site dd) :
    tailWalks u v a x b 0 = puncturedWalks u v x b 0 := by
  ext w
  simp [tailWalks]

private theorem puncturedKernel_first_step (u v a b : Site dd) :
    puncturedWalkKernel u v walkQ a b =
      matrixId a b + walkQ * ∑ x ∈ puncturedNeighbours u v a, tailKernel u v a x b := by
  have hs : Summable (fun n : ℕ => ((puncturedWalks u v a b n).ncard : ℝ) * walkQ ^ n) :=
    (puncturedWalkKernel_le_full u v a b).1
  rw [puncturedWalkKernel, hs.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, puncturedWalks_zero, puncturedWalks_first_step, Nat.cast_sum,
    pow_succ, Finset.sum_mul, ← mul_assoc]
  rw [Summable.tsum_finsetSum (fun x _ => (tailKernel_summable u v a x b).mul_right walkQ)]
  simp only [tailKernel, mul_comm _ walkQ]
  simp_rw [tsum_mul_left, ← Finset.mul_sum]

private theorem puncturedKernel_exclude_first {u v a x b : Site dd} (hax : puncturedAdj u v a x) :
    puncturedWalkKernel u v walkQ a b = tailKernel u v x a b + walkQ * tailKernel u v a x b := by
  have hc (n : ℕ) :
      ((puncturedWalks u v a b (n + 1)).ncard : ℝ) * walkQ ^ (n + 1) =
        ((tailWalks u v x a b (n + 1)).ncard : ℝ) * walkQ ^ (n + 1) +
          walkQ * (((tailWalks u v a x b n).ncard : ℝ) * walkQ ^ n) := by
    rw [tailWalks_partition hax, Nat.cast_add, pow_succ]
    ring
  have hB : Summable (fun n : ℕ => ((puncturedWalks u v a b n).ncard : ℝ) * walkQ ^ n) :=
    (puncturedWalkKernel_le_full u v a b).1
  rw [puncturedWalkKernel, tailKernel, hB.tsum_eq_zero_add,
    (tailKernel_summable u v x a b).tsum_eq_zero_add, pow_zero, mul_one, mul_one,
    tailWalks_zero]
  simp_rw [hc]
  have hs : Summable (fun n : ℕ => ((tailWalks u v x a b (n + 1)).ncard : ℝ) * walkQ ^ (n + 1)) :=
    (tailKernel_summable u v x a b).comp_injective (i := fun n => n + 1) (add_left_injective 1)
  rw [hs.tsum_add ((tailKernel_summable u v a x b).mul_left walkQ), tsum_mul_left]
  simp only [tailKernel]
  ring

private theorem puncturedKernel_equation (u v a b : Site dd) :
    let K := puncturedWalkKernel u v walkQ
    let N := puncturedNeighbours u v a
    (1 + walkQ ^ 2 * ((N.card : ℝ) - 1)) * K a b -
      walkQ * ∑ x ∈ N, K x b = (1 - walkQ ^ 2) * matrixId a b := by
  dsimp only
  let K := puncturedWalkKernel u v walkQ
  let N := puncturedNeighbours u v a
  have hU (x : Site dd) (hx : x ∈ N) :
      (1 - walkQ ^ 2) * tailKernel u v a x b = K x b - walkQ * K a b := by
    have hab := mem_puncturedNeighbours.mp hx
    have h₁ := puncturedKernel_exclude_first (b := b) hab
    have h₂ := puncturedKernel_exclude_first (b := b) (puncturedAdj_symm hab)
    dsimp only [K]
    linear_combination -h₂ + walkQ * h₁
  have hsum : (1 - walkQ ^ 2) * ∑ x ∈ N, tailKernel u v a x b =
      (∑ x ∈ N, K x b) - (N.card : ℝ) * walkQ * K a b := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hU, Finset.sum_sub_distrib]
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hfirst : K a b = matrixId a b + walkQ * ∑ x ∈ N, tailKernel u v a x b :=
    puncturedKernel_first_step u v a b
  change (1 + walkQ ^ 2 * ((N.card : ℝ) - 1)) * K a b -
    walkQ * ∑ x ∈ N, K x b = (1 - walkQ ^ 2) * matrixId a b
  linear_combination (1 - walkQ ^ 2) * hfirst + walkQ * hsum

private theorem puncturedNeighbours_card {u v : Site dd} (huv : spreadAdj 1 u v) (a : Site dd) :
    ((puncturedNeighbours u v a).card : ℝ) = if a = u ∨ a = v then 19 else 20 := by
  let N := (unitSteps dd).image (a + ·)
  have hcard : N.card = 20 := by
    rw [show N = (unitSteps dd).image (a + ·) from rfl, Finset.card_image_of_injective _ (add_right_injective a)]
    norm_num [card_unitSteps, dd]
  have hmem (z : Site dd) : z ∈ N ↔ spreadAdj 1 a z := by
    rw [adj_sub, show N = (unitSteps dd).image (a + ·) from rfl, Finset.mem_image]
    exact ⟨fun ⟨z', hz', he⟩ => (show z - a = z' by rw [← he]; abel) ▸ mem_unitSteps.mp hz',
      fun hb => ⟨z - a, mem_unitSteps.mpr hb, by abel⟩⟩
  have hn : u ≠ v := (spreadGraph dd 1).ne_of_adj huv
  by_cases hu : a = u
  · have hs : puncturedNeighbours u v a = N.erase v := by
      ext z
      simp [puncturedNeighbours, N, Finset.mem_erase, hu, hn, and_comm]
    rw [hs, Finset.card_erase_of_mem ((hmem v).mpr (hu.symm ▸ huv)), hcard]
    norm_num [hu]
  by_cases hv : a = v
  · have hs : puncturedNeighbours u v a = N.erase u := by
      ext z
      simp [puncturedNeighbours, N, Finset.mem_erase, hv, Ne.symm hn, and_comm]
    rw [hs, Finset.card_erase_of_mem ((hmem u).mpr (hv.symm ▸
      SimpleGraph.Adj.symm (G := spreadGraph dd 1) huv)), hcard]
    norm_num [hv]
  · have hs : puncturedNeighbours u v a = N := by
      ext z
      simp [puncturedNeighbours, N, hu, hv]
    simp [hs, hu, hv, hcard]

private theorem puncturedInverse_apply {u v : Site dd} (huv : spreadAdj 1 u v) (a b : Site dd) :
    (fullWalkInverse walkQ + punctureCorrection walkQ u v) a b =
      ((1 + walkQ ^ 2 * (((puncturedNeighbours u v a).card : ℝ) - 1)) * matrixId a b -
        walkQ * (if puncturedAdj u v a b then 1 else 0)) / (1 - walkQ ^ 2) := by
  have hn : u ≠ v := (spreadGraph dd 1).ne_of_adj huv
  by_cases hab : a = b
  · subst b
    have hloop : ¬ spreadAdj 1 a a := (spreadGraph dd 1).loopless.irrefl a
    have hdiag : s(a, a) ≠ s(u, v) := by
      intro he
      rcases Sym2.eq_iff.mp he with h | h
      · exact hn (h.1.symm.trans h.2)
      · exact hn (h.2.symm.trans h.1)
    rw [puncturedNeighbours_card huv]
    by_cases hz : a = u ∨ a = v <;>
      simp only [Pi.add_apply, fullWalkInverse, punctureCorrection, matrixId, puncturedAdj, hloop,
        hdiag, hz, eq_self, true_and, false_and, ite_true, ite_false] <;> norm_num [walkQ]
  · by_cases he : s(a, b) = s(u, v)
    · have hA : spreadAdj 1 a b := by
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact SimpleGraph.Adj.symm (G := spreadGraph dd 1) huv
      have hN : ¬ puncturedAdj u v a b := fun h => h.2 he
      simp only [Pi.add_apply, fullWalkInverse, punctureCorrection, matrixId, hA, hab, he,
        false_and, hN, ite_true, ite_false, mul_zero, add_zero, sub_zero, zero_sub, mul_one]
      rw [neg_div, neg_add_cancel, zero_div]
    · have hN : puncturedAdj u v a b ↔ spreadAdj 1 a b := and_iff_left he
      simp only [Pi.add_apply, fullWalkInverse, punctureCorrection, matrixId, hab, hN, he,
        false_and, ite_false, mul_zero, add_zero]

set_option maxHeartbeats 800000 in
/-- [PROVED] The deleted nonbacktracking series inverts the corrected finite-range
inverse on both sides. The recursion counts walks with a specified first step and
walks forbidden to take that first step. -/
theorem puncturedWalk_inverse_proved {u v : Site dd} (huv : spreadAdj 1 u v) :
    let K := puncturedWalkKernel u v walkQ
    let H := fullWalkInverse walkQ + punctureCorrection walkQ u v
    matrixMul H K = matrixId ∧ matrixMul K H = matrixId := by
  dsimp only
  let K := puncturedWalkKernel u v walkQ
  let H := fullWalkInverse walkQ + punctureCorrection walkQ u v
  change matrixMul H K = matrixId ∧ matrixMul K H = matrixId
  have hleft (a b : Site dd) : matrixMul H K a b = matrixId a b := by
    let N := puncturedNeighbours u v a
    let c := 1 + walkQ ^ 2 * ((N.card : ℝ) - 1)
    let d := 1 - walkQ ^ 2
    have hd : d ≠ 0 := by norm_num [d, walkQ]
    have hh (x : Site dd) :
        H a x * K x b = (c * (matrixId a x * K x b) - walkQ * ((if x ∈ N then 1 else 0) * K x b)) / d := by
      have hN : (if puncturedAdj u v a x then (1 : ℝ) else 0) = (if x ∈ N then 1 else 0) :=
        if_congr mem_puncturedNeighbours.symm rfl rfl
      change (fullWalkInverse walkQ + punctureCorrection walkQ u v) a x * K x b = _
      rw [puncturedInverse_apply huv, hN]
      change (c * matrixId a x - walkQ * (if x ∈ N then 1 else 0)) / d * K x b = _
      rw [div_mul_eq_mul_div, sub_mul, mul_assoc, mul_assoc]
    have hi : Summable (fun x => c * (matrixId a x * K x b)) :=
      summable_of_ne_finset_zero (s := {a}) fun x hx => by
        simp only [matrixId, show a ≠ x by simpa [eq_comm] using hx, ite_false, zero_mul, mul_zero]
    have hn : Summable (fun x : Site dd => walkQ * ((if x ∈ N then (1 : ℝ) else 0) * K x b)) := by
      apply summable_of_ne_finset_zero (s := N)
      intro x hx
      rw [ite_eq_right hx, zero_mul, mul_zero]
    have hN : (∑' x, walkQ * ((if x ∈ N then (1 : ℝ) else 0) * K x b)) = walkQ * ∑ x ∈ N, K x b := by
      rw [tsum_mul_left]
      apply congrArg (walkQ * ·)
      rw [tsum_eq_sum (s := N)]
      · exact Finset.sum_congr rfl fun x hx => by simp only [hx, ite_true, one_mul]
      · intro x hx
        simp only [hx, ite_false, zero_mul]
    have hI : (∑' x, c * (matrixId a x * K x b)) = c * K a b := by
      rw [tsum_mul_left, show (∑' x, matrixId a x * K x b) = matrixMul matrixId K a b from rfl,
        latticeId_left]
    have hrec : c * K a b - walkQ * ∑ x ∈ N, K x b = d * matrixId a b :=
      puncturedKernel_equation u v a b
    calc
      matrixMul H K a b =
          ∑' x, (c * (matrixId a x * K x b) - walkQ * ((if x ∈ N then 1 else 0) * K x b)) / d :=
        tsum_congr hh
      _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [tsum_mul_right, hi.tsum_sub hn, hI, hN, hrec, mul_right_comm, mul_inv_cancel₀ hd, one_mul]
  have hsymm (a b : Site dd) : H a b = H b a := by
    by_cases hab : a = b
    · subst b
      rfl
    · have hN : puncturedAdj u v a b ↔ puncturedAdj u v b a :=
        ⟨puncturedAdj_symm, puncturedAdj_symm⟩
      change (fullWalkInverse walkQ + punctureCorrection walkQ u v) a b =
        (fullWalkInverse walkQ + punctureCorrection walkQ u v) b a
      simp only [puncturedInverse_apply huv, matrixId, hab, Ne.symm hab, ite_false, mul_zero, hN]
  refine ⟨funext fun a => funext (hleft a), funext fun a => funext fun b => ?_⟩
  calc
    matrixMul K H a b = matrixMul H K b a := by
      apply tsum_congr
      intro x
      rw [hsymm x b, show K a x = K x a from puncturedWalkKernel_symm u v a x walkQ, mul_comm]
    _ = matrixId b a := hleft b a
    _ = matrixId a b := by simp [matrixId, eq_comm]

private def endpointEmbed (u v : Site dd) : (Fin 2 → ℝ) →ₗ[ℝ] (Site dd → ℝ) where
  toFun f x := if x = u then f 0 else if x = v then f 1 else 0
  map_add' f g := by
    funext x
    split_ifs <;> simp_all
  map_smul' c f := by
    funext x
    split_ifs <;> simp_all

/-- Multiplication by the correction kernel uses only its two endpoint columns. -/
def punctureAction (q : ℝ) (u v : Site dd) : (Site dd → ℝ) →ₗ[ℝ] (Site dd → ℝ) where
  toFun f x := punctureCorrection q u v x u * f u + punctureCorrection q u v x v * f v
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

private theorem punctureAction_values {u v : Site dd} (huv : u ≠ v) (f : Site dd → ℝ) :
    punctureAction (1 / 19) u v f = endpointEmbed u v
      ![(-f u + 19 * f v) / 360, (19 * f u - f v) / 360] := by
  funext x
  change punctureCorrection (1 / 19) u v x u * f u + punctureCorrection (1 / 19) u v x v * f v =
    if x = u then (-f u + 19 * f v) / 360 else if x = v then (19 * f u - f v) / 360 else 0
  by_cases hx : x = u
  · subst x
    norm_num [punctureCorrection, huv, Ne.symm huv, Sym2.eq_iff]
    ring
  by_cases hy : x = v
  · subst x
    norm_num [punctureCorrection, huv, Ne.symm huv, Sym2.eq_iff]
    ring
  · simp [punctureCorrection, hx, hy]

/-- [PROVED] The correction has rank two on the full space of real lattice functions. -/
theorem punctureAction_rank {u v : Site dd} (huv : u ≠ v) :
    Module.finrank ℝ (LinearMap.range (punctureAction (1 / 19) u v)) = 2 := by
  have hr : LinearMap.range (punctureAction (1 / 19) u v) =
      LinearMap.range (endpointEmbed u v) := by
    ext f
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨_, (punctureAction_values huv g).symm⟩
    · rintro ⟨g, rfl⟩
      refine ⟨endpointEmbed u v ![g 0 + 19 * g 1, 19 * g 0 + g 1], ?_⟩
      rw [punctureAction_values huv]
      congr 1
      funext i
      fin_cases i <;> simp [endpointEmbed, Ne.symm huv] <;> ring
  rw [hr, LinearMap.finrank_range_of_inj]
  · simp
  · intro f g h
    funext i
    fin_cases i
    · simpa [endpointEmbed] using congrFun h u
    · simpa [endpointEmbed, Ne.symm huv] using congrFun h v

/-- [PROVED] The endpoint parity vectors diagonalize the correction. Scaling both entries
by the same constant gives the identity for the normalized parity vectors. -/
theorem punctureAction_parity {u v : Site dd} (huv : u ≠ v) {σ : ℝ}
    (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    let q : ℝ := 1 / 19
    let s := endpointEmbed u v ![1, σ]
    punctureAction q u v s = (σ * q / (1 + σ * q)) • s := by
  simp only [mem_insert_iff, mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl
  all_goals
    dsimp only
    rw [punctureAction_values huv, ← LinearMap.map_smul]
    congr 1
    funext i
    fin_cases i <;> norm_num [endpointEmbed, Ne.symm huv]

/-- [PROVED] The cube identity in a single parity sector follows from the rank-one
resolvent identity and self-adjointness for the symmetric pairing. -/
theorem rankOne_resolvent_cube {V : Type*} [AddCommGroup V] [Module ℝ V]
    (form : LinearMap.BilinForm ℝ V)
    (B P : V →ₗ[ℝ] V) (s : V) (c : ℝ)
    (hB : ∀ x y, form x (B y) = form (B x) y)
    (hP : ∀ x y, form x (P y) = form (P x) y)
    (hres : ∀ x, P x = B x - (c * form s (P x)) • B s) :
    let F₁ := form s (B s)
    let F₂ := form s (B (B s))
    let F₃ := form s (B (B (B s)))
    let h := 1 + c * F₁
    h ≠ 0 ∧ form s (P (P (P s))) = F₃ / h ^ 2 - c * F₂ ^ 2 / h ^ 3 := by
  dsimp only
  let w := B s
  let z := P s
  let f := form s w
  let h := 1 + c * f
  change h ≠ 0 ∧ form s (P (P z)) = form s (B (B w)) / h ^ 2 - c * form s (B w) ^ 2 / h ^ 3
  have pair_eq (x : V) : h * form s (P x) = form s (B x) := by
    have hb := congrArg (form s) (hres x)
    simp only [map_sub, map_smul, smul_eq_mul] at hb
    dsimp only [h, f, w]
    linear_combination hb
  have h0 : h ≠ 0 := by
    intro hz
    have hf := pair_eq s
    rw [hz, zero_mul] at hf
    change 0 = f at hf
    simp [h, ← hf] at hz
  have hz : z = h⁻¹ • w := by
    have hb : form s z = f / h := (eq_div_iff h0).mpr (by simpa only [mul_comm] using pair_eq s)
    have hcoef : 1 - c * (f / h) = h⁻¹ := by
      field_simp
      change h - c * f = 1
      dsimp [h]
      ring
    calc
      z = w - (c * (f / h)) • w := by simpa only [w, z, hb] using hres s
      _ = (1 - c * (f / h)) • w := by rw [sub_smul, one_smul]
      _ = h⁻¹ • w := by rw [hcoef]
  have hw : form w (P w) = form w (B w) - (c * (form s (B w) / h)) * form w w := by
    have hb : form s (P w) = form s (B w) / h :=
      (eq_div_iff h0).mpr (by simpa only [mul_comm] using pair_eq w)
    simpa only [map_sub, map_smul, smul_eq_mul, hb, ← show w = B s from rfl] using
      congrArg (form w) (hres w)
  refine ⟨h0, ?_⟩
  calc
    form s (P (P z)) = form z (P z) := hP s (P z)
    _ = h⁻¹ * (h⁻¹ * form w (P w)) := by
      rw [hz]
      simp [map_smul, smul_eq_mul]
    _ = _ := by
      rw [hw, ← hB s w, ← hB s (B w)]
      field_simp

/-- [PROVED] Half the gap between the two normalized endpoint parity forms is the
off-diagonal entry whenever the two off-diagonal entries agree. -/
theorem parityForm_offDiagonal (A : LatticeMatrix) (u v : Site dd) (h : A u v = A v u) :
    A u v = (parityForm A 1 u v - parityForm A (-1) u v) / 2 := by
  unfold parityForm
  rw [← h]
  ring

end Resolvent

/-- [PROVED] Finite-volume Russo for a monotone event on bond bits, with the deleted
coordinates held at zero. The sum contains just the rates of active bonds. -/
theorem finite_deleted_russo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Set (ι → Bool)} (hE : IsUpperSet E) (active : ι → Prop) (p : ℝ) :
    HasDerivAt (fun t => configProb (fun i => if active i then t else 0) E)
      (∑ i, if active i then pivotalWeight (fun j => if active j then p else 0) E i else 0) p := by
  have h (i : ι) : HasDerivAt (fun t : ℝ => if active i then t else 0)
      (if active i then 1 else 0) p := by
    by_cases hi : active i
    · simpa only [hi, ite_true] using hasDerivAt_id' p
    · simp [hi, hasDerivAt_const]
  have hsum (i : ι) : (if active i then (1 : ℝ) else 0) *
      pivotalWeight (fun j => if active j then p else 0) E i =
      if active i then pivotalWeight (fun j => if active j then p else 0) E i else 0 := by
    split_ifs <;> simp
  simpa only [hsum] using hasDerivAt_configProb hE h

section FiniteVolume

local notation "Bond" => SpreadBond dd 1
local notation "Label" => SpreadWgt dd 1

private def volumeConfigWith (F : Finset Bond) (p : F → ℝ) (ω : Label) : F → Bool :=
  fun i => decide ((ω i.val : ℝ) ≤ p i)

private def volumeConfig (F : Finset Bond) (p : ℝ) (ω : Label) : F → Bool :=
  volumeConfigWith F (fun _ => p) ω

/-- Connectivity using only the bonds in the finite volume. A deleted bond can be
removed from the volume before taking the threshold configuration. -/
def finiteConnectionEvent (F : Finset Bond) (a b : Site dd) : Set (F → Bool) :=
  {σ | Relation.ReflTransGen (fun x y => ∃ i : F, i.val.val = s(x, y) ∧ σ i = true) a b}

private theorem finiteConnection_upper (F : Finset Bond) (a b : Site dd) :
    IsUpperSet (finiteConnectionEvent F a b) := by
  intro σ τ h hconn
  exact hconn.mono (fun _ _ ⟨i, hi, hσ⟩ => ⟨i, hi, by
    have hbit := h i
    rw [hσ] at hbit
    cases ht : τ i
    · rw [ht] at hbit
      exact ((by decide : ¬ true ≤ false) hbit).elim
    · rfl⟩) a b

private theorem configProb_eq_bkProb {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (A : Set (ι → Bool)) :
    configProb p A = LatticeProb.prob p A := by
  simp only [LatticeProb.prob, configProb]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : σ ∈ A <;> simp [hσ, configWeight, LatticeProb.weight, LatticeProb.wgt]

private theorem volumeConfigWith_prob (F : Finset Bond) {p : F → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (A : Set (F → Bool)) :
    (spreadLaw dd 1).real (volumeConfigWith F p ⁻¹' A) = configProb p A := by
  let q (i : F) : unitInterval := ⟨p i, hp i⟩
  let ν := Measure.pi fun i : F => bernoulliMeasure true false (q i)
  let f (ω : Label) (i : F) := ω i.val
  have hf : MeasurePreserving f (spreadLaw dd 1)
      (Measure.pi fun _ : F => (volume : Measure unitInterval)) :=
    ⟨Measurable.of_eval fun i => measurable_pi_apply i.val,
      (Measure.map_infinitePi_infinitePi_of_inj (f := Subtype.val) Subtype.val_injective).trans
        (Measure.infinitePi_eq_pi _)⟩
  have h : MeasurePreserving (volumeConfigWith F p) (spreadLaw dd 1) ν :=
    (measurePreserving_pi _ _ (fun i => ⟨MSF.Sprinkling.measurable_criticalBit (q i),
      MSF.Sprinkling.map_criticalBit (q i)⟩)).comp hf
  rw [← map_measureReal_apply h.measurable A.toFinite.measurableSet, h.map_eq]
  unfold ν
  rw [measureReal_def, LatticeProb.measure_pi_toReal_eq_prob]
  have hq (i : F) : (bernoulliMeasure true false (q i) {true}).toReal = p i := by simp [q]
  simp only [hq]
  exact (configProb_eq_bkProb p A).symm

private theorem volumeConfig_prob (F : Finset Bond) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (A : Set (F → Bool)) :
    (spreadLaw dd 1).real (volumeConfig F p ⁻¹' A) = configProb (fun _ => p) A :=
  volumeConfigWith_prob F (fun _ => hp) A

/-- The two-point probability using the finite set of bonds `F`. -/
def finiteConnectivity (F : Finset Bond) (a b : Site dd) (p : ℝ) : ℝ :=
  (spreadLaw dd 1).real (volumeConfig F p ⁻¹' finiteConnectionEvent F a b)

private theorem prob_closedPivotal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (A : Set (ι → Bool)) (i : ι) :
    configProb p (closedPivotal A i) = (1 - p i) * pivotalWeight p A i := by
  rw [configProb, pivotalWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : σ ∈ closedPivotal A i
  · have hb : σ i = false := by
      cases hb : σ i
      · rfl
      · exact False.elim (hσ.1 (by simpa only [← hb, Function.update_eq_self] using hσ.2))
    rw [ite_eq_left hσ, ite_eq_left hσ, configWeight_split p σ i]
    simp [hb]
  · simp [hσ]

/-- [PROVED] The finite-volume derivative of connectivity is the sum of the probabilities
of closed pivotal bonds, divided by `1 - p`. Taking the volume with `e` erased gives
Russo's formula for the finite deleted graph. -/
theorem finiteConnectivity_russo (F : Finset Bond) (a b : Site dd) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (finiteConnectivity F a b)
      (∑ i : F, (spreadLaw dd 1).real
        (volumeConfig F p ⁻¹' closedPivotal (finiteConnectionEvent F a b) i) / (1 - p)) p := by
  have h := hasDerivAt_configProb (finiteConnection_upper F a b)
    (p := fun t _ => t) (r := fun _ => 1) (s := p) (fun _ => hasDerivAt_id' p)
  have heq : (fun t => configProb (fun _ : F => t) (finiteConnectionEvent F a b)) =ᶠ[𝓝 p]
      finiteConnectivity F a b := by
    filter_upwards [Icc_mem_nhds hp.1 hp.2] with t ht
    exact (volumeConfig_prob F ht _).symm
  refine (h.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  simp only [one_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [volumeConfig_prob F ⟨hp.1.le, hp.2.le⟩, prob_closedPivotal_eq]
  field_simp [sub_ne_zero.mpr hp.2.ne']

/-- [PROVED] The finite susceptibility derivative is the sum of the closed
pivotal probabilities over the target sites and the bonds of the volume. -/
theorem finiteSusceptibility_russo (F : Finset Bond) (X : Finset (Site dd)) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q => ∑ x ∈ X, finiteConnectivity F 0 x q)
      (∑ x ∈ X, ∑ i : F, (spreadLaw dd 1).real
        (volumeConfig F p ⁻¹' closedPivotal (finiteConnectionEvent F 0 x) i) / (1 - p)) p :=
  HasDerivAt.fun_sum (u := X) fun x _ => finiteConnectivity_russo F 0 x hp

private def bitEdge {F : Finset Bond} (σ : F → Bool) (x y : Site dd) : Prop :=
  ∃ i : F, i.val.val = s(x, y) ∧ σ i = true

private theorem bitEdge_symm {F : Finset Bond} {σ : F → Bool} {x y : Site dd}
    (h : bitEdge σ x y) : bitEdge σ y x := by
  simpa only [bitEdge, Sym2.eq_swap (a := y) (b := x)] using h

private theorem bitReach_symm {F : Finset Bond} {σ : F → Bool} {x y : Site dd}
    (h : Relation.ReflTransGen (bitEdge σ) x y) : Relation.ReflTransGen (bitEdge σ) y x := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.head (bitEdge_symm he)

private theorem reach_add_bond {V : Type*} {r : V → V → Prop} {a b u v : V}
    (h : Relation.ReflTransGen (fun x y => r x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) a b) :
    Relation.ReflTransGen r a b ∨
      (Relation.ReflTransGen r a u ∧ Relation.ReflTransGen r v b) ∨
      (Relation.ReflTransGen r a v ∧ Relation.ReflTransGen r u b) := by
  induction h with
  | refl => exact Or.inl .refl
  | tail _ hstep ih =>
    rcases hstep with hstep | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl (h.tail hstep)
      · exact Or.inr (Or.inl ⟨h₁, h₂.tail hstep⟩)
      · exact Or.inr (Or.inr ⟨h₁, h₂.tail hstep⟩)
    · rcases ih with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr (Or.inl ⟨h, .refl⟩)
      · exact Or.inr (Or.inl ⟨h, .refl⟩)
      · exact Or.inl h
    · rcases ih with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr (Or.inr ⟨h, .refl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h, .refl⟩)

private theorem disjoint_connections_of_separate {F : Finset Bond} (σ : F → Bool)
    {a b u v : Site dd} (hn : σ ∉ finiteConnectionEvent F a b)
    (h₁ : Relation.ReflTransGen (bitEdge σ) a u) (h₂ : Relation.ReflTransGen (bitEdge σ) v b) :
    σ ∈ LatticeProb.disjointOcc (finiteConnectionEvent F a u) (finiteConnectionEvent F v b) := by
  let R := Relation.ReflTransGen (bitEdge σ)
  let K := (Finset.univ : Finset F).filter fun i => σ i = true ∧ ∃ x ∈ i.val.val, R a x
  let L := (Finset.univ : Finset F).filter fun i => σ i = true ∧ ∀ x ∈ i.val.val, ¬ R a x
  have hd : Disjoint K L := Finset.disjoint_left.mpr fun i hk hl => by
    obtain ⟨x, hx, hr⟩ := (Finset.mem_filter.mp hk).2.2
    exact (Finset.mem_filter.mp hl).2.2 x hx hr
  rw [LatticeProb.disjointOcc_eq_wit (finiteConnection_upper F a u) (finiteConnection_upper F v b)]
  refine ⟨K, L, hd, fun i hi => (Finset.mem_filter.mp hi).2.1, fun i hi => (Finset.mem_filter.mp hi).2.1, ?_, ?_⟩
  · change Relation.ReflTransGen (bitEdge (LatticeProb.indic K)) a u
    induction h₁ with
    | refl => exact .refl
    | @tail x y hx hstep ih =>
      obtain ⟨i, hi, hbit⟩ := hstep
      have hx' : x ∈ i.val.val := by rw [hi]; simp
      exact ih.tail ⟨i, hi, decide_eq_true (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hbit, x, hx', hx⟩)⟩
  · change Relation.ReflTransGen (bitEdge (LatticeProb.indic L)) v b
    have hnv : ¬ R a v := fun hr => hn (hr.trans h₂)
    clear hn
    induction h₂ with
    | refl => exact .refl
    | @tail x y hx hstep ih =>
      obtain ⟨i, hi, hbit⟩ := hstep
      have he (z : Site dd) (hz : z ∈ i.val.val) : ¬ R a z := by
        rw [hi, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact fun hr => hnv (hr.trans (bitReach_symm hx))
        · exact fun hr => hnv (hr.trans (bitReach_symm (hx.tail ⟨i, hi, hbit⟩)))
      exact ih.tail ⟨i, hi, decide_eq_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit, he⟩)⟩

/-- [PROVED] A closed pivotal bond yields disjoint connectivity witnesses on at
least one of its two orientations. This is the finite-volume event inclusion for
the BK upper bound. -/
theorem finite_pivotal_subset_disjoint (F : Finset Bond) (i : F) {a b u v : Site dd}
    (he : i.val.val = s(u, v)) :
    closedPivotal (finiteConnectionEvent F a b) i ⊆
      LatticeProb.disjointOcc (finiteConnectionEvent F a u) (finiteConnectionEvent F v b) ∪
      LatticeProb.disjointOcc (finiteConnectionEvent F a v) (finiteConnectionEvent F u b) := by
  intro σ h
  have hchange : Relation.ReflTransGen (bitEdge (Function.update σ i true)) a b := h.2
  have hstep {x y : Site dd} (hh : bitEdge (Function.update σ i true) x y) :
      bitEdge σ x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    obtain ⟨j, hj, hj'⟩ := hh
    by_cases hji : j = i
    · subst j
      exact Or.inr (Sym2.eq_iff.mp (hj.symm.trans he))
    · exact Or.inl ⟨j, hj, by simpa only [Function.update_of_ne hji] using hj'⟩
  have hevent := reach_add_bond (hchange.mono (fun _ _ => hstep) a b)
  rcases hevent with hconn | ⟨hau, hvb⟩ | ⟨hav, hub⟩
  · exact False.elim (h.1 hconn)
  · exact Or.inl (disjoint_connections_of_separate σ h.1 hau hvb)
  · exact Or.inr (disjoint_connections_of_separate σ h.1 hav hub)

/-- [PROVED] The finite Russo contribution of a single bond is at most the sum of
the two products of endpoint connection probabilities. The pivotal bond can be
held closed because its weight in Russo's sum uses only the other coordinates. -/
theorem finite_pivotalWeight_le (F : Finset Bond) (i : F) {a b u v : Site dd}
    (hei : i.val.val = s(u, v)) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    pivotalWeight (fun _ => p) (finiteConnectionEvent F a b) i ≤
      finiteConnectivity F a u p * finiteConnectivity F v b p +
      finiteConnectivity F a v p * finiteConnectivity F u b p := by
  let P := Function.update (fun _ : F => p) i 0
  let E := finiteConnectionEvent F a b
  have hP (j : F) : P j ∈ Icc (0 : ℝ) 1 := by
    by_cases hj : j = i
    · subst j
      simp [P]
    · simp [P, Function.update_of_ne hj, hp]
  have hleP (j : F) : P j ≤ p := by
    by_cases hj : j = i
    · subst j
      simp [P, hp.1]
    · simp [P, Function.update_of_ne hj]
  have hweight : pivotalWeight (fun _ => p) E i = configProb P (closedPivotal E i) := by
    rw [prob_closedPivotal_eq, show P i = 0 by simp [P], sub_zero, one_mul]
    unfold pivotalWeight
    apply Finset.sum_congr rfl
    intro σ _
    have hother : otherWeight (fun _ => p) σ i = otherWeight P σ i := by
      unfold otherWeight
      exact Finset.prod_congr rfl fun j hj => by
        simp only [P, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hother]
  have hmono (x y : Site dd) : configProb P (finiteConnectionEvent F x y) ≤ finiteConnectivity F x y p := by
    rw [← volumeConfigWith_prob F hP]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    refine finiteConnection_upper F x y (fun j => ?_) hω
    change decide ((ω j.val : ℝ) ≤ P j) ≤ decide ((ω j.val : ℝ) ≤ p)
    by_cases hj : (ω j.val : ℝ) ≤ P j
    · rw [decide_eq_true hj, decide_eq_true (hj.trans (hleP j))]
    · rw [decide_eq_false hj]
      exact Bool.false_le _
  have hBK (x y z w : Site dd) :
      configProb P (LatticeProb.disjointOcc (finiteConnectionEvent F x y) (finiteConnectionEvent F z w)) ≤
        finiteConnectivity F x y p * finiteConnectivity F z w p := by
    have hb := LatticeProb.prob_disjointOcc_le (fun j => (hP j).1) (fun j => (hP j).2)
      (finiteConnection_upper F x y) (finiteConnection_upper F z w)
    have hb' : configProb P (LatticeProb.disjointOcc (finiteConnectionEvent F x y) (finiteConnectionEvent F z w)) ≤
        configProb P (finiteConnectionEvent F x y) * configProb P (finiteConnectionEvent F z w) := by
      simpa only [configProb_eq_bkProb] using hb
    exact hb'.trans (mul_le_mul (hmono x y) (hmono z w)
      (by rw [← volumeConfigWith_prob F hP]; exact measureReal_nonneg) measureReal_nonneg)
  let A := LatticeProb.disjointOcc (finiteConnectionEvent F a u) (finiteConnectionEvent F v b)
  let B := LatticeProb.disjointOcc (finiteConnectionEvent F a v) (finiteConnectionEvent F u b)
  have hsum : configProb P (closedPivotal E i) ≤ configProb P A + configProb P B := by
    rw [← volumeConfigWith_prob F hP, ← volumeConfigWith_prob F hP, ← volumeConfigWith_prob F hP]
    refine (measureReal_mono (preimage_mono (finite_pivotal_subset_disjoint F i (a := a) (b := b) hei))).trans ?_
    rw [preimage_union]
    exact measureReal_union_le _ _
  rw [hweight]
  exact hsum.trans (add_le_add (hBK a u v b) (hBK a v u b))

private theorem finiteConnection_preimage (F : Finset Bond) (p : ℝ) (a b : Site dd) :
    volumeConfig F p ⁻¹' finiteConnectionEvent F a b =
      {ω | Relation.ReflTransGen (fun x y => spreadOpened ω p x y ∧
        ∃ i ∈ F, i.val = s(x, y)) a b} := by
  ext ω
  have he (x y : Site dd) :
      (∃ i : F, i.val.val = s(x, y) ∧ volumeConfig F p ω i = true) ↔
      spreadOpened ω p x y ∧ ∃ i ∈ F, i.val = s(x, y) := by
    constructor
    · rintro ⟨i, hi, hopen⟩
      have ha : spreadAdj 1 x y := by
        have hmem := i.val.property
        rwa [hi] at hmem
      refine ⟨⟨ha, ?_⟩, i.val, i.property, hi⟩
      rw [spreadWeight_eq_label ω ha, ← (Subtype.ext hi : i.val = ⟨s(x, y), ha⟩)]
      exact of_decide_eq_true hopen
    · rintro ⟨⟨ha, ho⟩, i, hi, he⟩
      refine ⟨⟨i, hi⟩, he, decide_eq_true ?_⟩
      simpa only [spreadWeight_eq_label ω ha, ← (Subtype.ext he : i = ⟨s(x, y), ha⟩)] using ho
  exact ⟨fun h => h.mono (fun x y => (he x y).mp) a b,
    fun h => h.mono (fun x y => (he x y).mpr) a b⟩

/-- [PROVED] Finite-volume connectivity probabilities converge along the directed set of
finite bond sets, with the specified unoriented bond excluded from every volume. -/
theorem finiteConnectivity_tendsto_deletedTau (u v a b : Site dd) (p : ℝ) :
    Tendsto (fun F : Finset Bond => finiteConnectivity (F.filter fun i => i.val ≠ s(u, v)) a b p)
      atTop (𝓝 (deletedTau p u v a b)) := by
  let E (F : Finset Bond) :=
    volumeConfig (F.filter fun i => i.val ≠ s(u, v)) p ⁻¹'
      finiteConnectionEvent (F.filter fun i => i.val ≠ s(u, v)) a b
  have hE (F : Finset Bond) : E F = {ω | Relation.ReflTransGen
      (fun x y => spreadOpened ω p x y ∧ ∃ i ∈ F, i.val ≠ s(u, v) ∧ i.val = s(x, y)) a b} := by
    simp only [E, finiteConnection_preimage, Finset.mem_filter, and_assoc]
  have hmono : Monotone E := by
    intro F F' hFF
    rw [hE, hE]
    intro ω hω
    exact hω.mono (fun _ _ ⟨ho, i, hi, hd, he⟩ => ⟨ho, i, hFF hi, hd, he⟩) a b
  have hU : (⋃ F, E F) = {ω | Relation.ReflTransGen
      (fun x y => spreadOpened ω p x y ∧ s(x, y) ≠ s(u, v)) a b} := by
    ext ω
    simp only [mem_iUnion, hE, mem_ofPred_eq]
    constructor
    · rintro ⟨F, hF⟩
      exact hF.mono (fun _ _ ⟨ho, _, _, hd, he⟩ => ⟨ho, he ▸ hd⟩) a b
    · intro h
      clear hmono hE E
      induction h with
      | refl => exact ⟨∅, .refl⟩
      | @tail x y _ hs ih =>
        obtain ⟨F, hF⟩ := ih
        let i : Bond := ⟨s(x, y), hs.1.1⟩
        refine ⟨insert i F, ?_⟩
        exact (hF.mono (fun _ _ ⟨ho, j, hj, hd, he⟩ =>
          ⟨ho, j, Finset.mem_insert_of_mem hj, hd, he⟩) _ _).tail
          ⟨hs.1, i, Finset.mem_insert_self _ _, hs.2, rfl⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := spreadLaw dd 1) hmono
  rw [hU] at hlim
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hlim

/-- The finite pivotal sum in Russo's formula, with the specified bond removed. -/
def finiteDeletedPivotalSum (u v a b : Site dd) (F : Finset Bond) (p : ℝ) : ℝ :=
  let H := F.filter fun i => i.val ≠ s(u, v)
  ∑ i : H, (spreadLaw dd 1).real
    (volumeConfig H p ⁻¹' closedPivotal (finiteConnectionEvent H a b) i) / (1 - p)

/-- [PROVED] Local uniform convergence of the pivotal sums suffices to pass the
finite-volume derivative identity to the infinite deleted graph. The probabilities
themselves converge by exhaustion at every parameter. -/
theorem deletedTau_hasDerivAt_of_pivotal_limit (u v a b : Site dd)
    {I : Set ℝ} (hI : IsOpen I) (hsub : I ⊆ Ioo (0 : ℝ) 1) {P : ℝ → ℝ}
    (hP : TendstoLocallyUniformlyOn (finiteDeletedPivotalSum u v a b) P atTop I)
    {p : ℝ} (hp : p ∈ I) :
    HasDerivAt (fun q => deletedTau q u v a b) (P p) p := by
  have hD (F : Finset Bond) (q : ℝ) (hq : q ∈ I) :
      HasDerivAt (finiteConnectivity (F.filter fun i => i.val ≠ s(u, v)) a b)
        (finiteDeletedPivotalSum u v a b F q) q :=
    finiteConnectivity_russo _ _ _ (hsub hq)
  exact hasDerivAt_of_tendstoLocallyUniformlyOn hI hP (Eventually.of_forall hD)
    (fun q _ => finiteConnectivity_tendsto_deletedTau u v a b q) hp

end FiniteVolume

section Symmetry

local notation "Bond" => SpreadBond dd 1
local notation "Label" => SpreadWgt dd 1

private def connectionEvent (p : ℝ) (a b : Site dd) : Set Label :=
  {ω | b ∈ spreadCluster ω p a}

private def connection (p : ℝ) (a b : Site dd) : ℝ :=
  (spreadLaw dd 1).real (connectionEvent p a b)

private theorem connectionEvent_measurable (p : ℝ) (a b : Site dd) :
    MeasurableSet (connectionEvent p a b) :=
  (measurable_reachable (measurable_spreadOpened _) a b).setOf

private def mapBond (e : Site dd ≃ Site dd)
    (he : ∀ a b, spreadAdj 1 (e a) (e b) ↔ spreadAdj 1 a b) (i : Bond) : Bond :=
  ⟨Sym2.map e i.val, Sym2.inductionOn i.val (fun a b h => (he a b).mpr h) i.property⟩

private def pullLabels (e : Site dd ≃ Site dd)
    (he : ∀ a b, spreadAdj 1 (e a) (e b) ↔ spreadAdj 1 a b) (ω : Label) : Label :=
  fun i => ω (mapBond e he i)

private theorem pullLabels_preserving (e : Site dd ≃ Site dd)
    (he : ∀ a b, spreadAdj 1 (e a) (e b) ↔ spreadAdj 1 a b) :
    MeasurePreserving (pullLabels e he) (spreadLaw dd 1) (spreadLaw dd 1) :=
  ⟨Measurable.of_eval fun i => measurable_pi_apply (mapBond e he i),
    Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h =>
      Subtype.ext (Sym2.map.injective e.injective (congrArg Subtype.val h)))⟩

private theorem opened_pullLabels (e : Site dd ≃ Site dd)
    (he : ∀ a b, spreadAdj 1 (e a) (e b) ↔ spreadAdj 1 a b)
    (p : ℝ) (ω : Label) (a b : Site dd) :
    spreadOpened (pullLabels e he ω) p a b ↔ spreadOpened ω p (e a) (e b) := by
  by_cases hab : spreadAdj 1 a b
  · have hab' := (he a b).mpr hab
    rw [spreadOpened, spreadOpened, spreadWeight_eq_label _ hab, spreadWeight_eq_label _ hab']
    simp [hab, hab', pullLabels, mapBond]
  · simp [spreadOpened, hab, he a b]

private theorem reach_pullLabels (e : Site dd ≃ Site dd)
    (he : ∀ a b, spreadAdj 1 (e a) (e b) ↔ spreadAdj 1 a b)
    (p : ℝ) (ω : Label) (a b : Site dd) :
    b ∈ spreadCluster (pullLabels e he ω) p a ↔ e b ∈ spreadCluster ω p (e a) := by
  refine ⟨Relation.ReflTransGen.lift e (fun s t => (opened_pullLabels e he p ω s t).mp) a b, ?_⟩
  intro h
  have hback (s t : Site dd) (hst : spreadOpened ω p s t) :
      spreadOpened (pullLabels e he ω) p (e.symm s) (e.symm t) :=
    (opened_pullLabels e he p ω _ _).mpr (by simpa using hst)
  have hb := Relation.ReflTransGen.lift e.symm hback (e a) (e b) h
  change Relation.ReflTransGen (spreadOpened (pullLabels e he ω) p) a b
  simpa only [Function.onFun, Equiv.symm_apply_apply] using hb

private theorem connection_equiv (e : Site dd ≃ Site dd)
    (he : ∀ a b, spreadAdj 1 (e a) (e b) ↔ spreadAdj 1 a b) (p : ℝ) (a b : Site dd) :
    connection p a b = connection p (e a) (e b) := by
  have hpre : pullLabels e he ⁻¹' connectionEvent p a b = connectionEvent p (e a) (e b) :=
    Set.ext fun ω => reach_pullLabels e he p ω a b
  have hm := pullLabels_preserving e he
  unfold connection
  rw [← hpre, ← map_measureReal_apply hm.measurable (connectionEvent_measurable p a b), hm.map_eq]

private theorem connection_eq_tau (p : ℝ) (a b : Site dd) :
    connection p a b = tau p (b - a) := by
  symm
  change connection p 0 (b - a) = connection p a b
  simpa only [show ∀ x : Site dd, (Equiv.addLeft a) x = a + x from fun _ => rfl,
    add_zero, show a + (b - a) = b by abel] using
    connection_equiv (Equiv.addLeft a) (spreadAdj_translate a) p 0 (b - a)

private theorem reach_symm {p : ℝ} {a b : Site dd} {ω : Label}
    (h : b ∈ spreadCluster ω p a) : a ∈ spreadCluster ω p b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.head (spreadOpened_symm hstep)

private theorem connection_symm (p : ℝ) (a b : Site dd) : connection p a b = connection p b a := by
  have he : connectionEvent p a b = connectionEvent p b a := Set.ext fun _ => ⟨reach_symm, reach_symm⟩
  simp only [connection, he]

/-- [PROVED] The ordinary two-point function is even by symmetry of connectivity
and translation invariance of the independent bond labels. -/
theorem tau_even (p : ℝ) (x : Site dd) : tau p (-x) = tau p x := by
  have h := connection_symm p x 0
  simpa only [connection_eq_tau, zero_sub, sub_zero] using h

private def coordinatePerm (π : Equiv.Perm (Fin dd)) : Site dd ≃+ Site dd where
  toFun x i := x (π i)
  invFun x i := x (π.symm i)
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_add' _ _ := rfl

private theorem coordinatePerm_adj (π : Equiv.Perm (Fin dd)) (a b : Site dd) :
    spreadAdj 1 (coordinatePerm π a) (coordinatePerm π b) ↔ spreadAdj 1 a b := by
  unfold spreadAdj
  change (0 < ∑ i, (a (π i) - b (π i)).natAbs) ∧ (∑ i, (a (π i) - b (π i)).natAbs) ≤ 1 ↔ _
  have h := Equiv.sum_comp π (fun i => (a i - b i).natAbs)
  change (∑ i, (a (π i) - b (π i)).natAbs) = ∑ i, (a i - b i).natAbs at h
  rw [h]

private theorem tau_perm (π : Equiv.Perm (Fin dd)) (p : ℝ) (x : Site dd) :
    tau p (coordinatePerm π x) = tau p x := by
  have h := connection_equiv (coordinatePerm π).toEquiv (coordinatePerm_adj π) p 0 x
  change connection p 0 x = connection p (coordinatePerm π 0) (coordinatePerm π x) at h
  rw [connection_eq_tau, connection_eq_tau] at h
  simpa only [map_zero, sub_zero] using h.symm

private theorem J_perm (π : Equiv.Perm (Fin dd)) (x : Site dd) : J (coordinatePerm π x) = J x := by
  have h : spreadAdj 1 0 (coordinatePerm π x) ↔ spreadAdj 1 0 x := by
    simpa only [map_zero] using coordinatePerm_adj π 0 x
  simp only [J, h]

private theorem constant_on_neighbours {f : Site dd → ℝ}
    (hneg : ∀ x, f (-x) = f x) (hperm : ∀ π x, f (coordinatePerm π x) = f x)
    {a b : Site dd} (ha : spreadAdj 1 0 a) (hb : spreadAdj 1 0 b) : f a = f b := by
  obtain ⟨i, t, ht, rfl⟩ := unitStep_iff_signed.mp ha
  obtain ⟨j, s, hs, rfl⟩ := unitStep_iff_signed.mp hb
  have h (k : Fin dd) : f (Pi.single k (-1)) = f (Pi.single k 1) := by
    rw [Pi.single_neg, hneg]
  have heq : coordinatePerm (Equiv.swap j i) (Pi.single i (1 : ℤ)) = Pi.single j 1 := by
    ext k
    change (Pi.single i (1 : ℤ) : Site dd) ((Equiv.swap j i) k) = (Pi.single j (1 : ℤ) : Site dd) k
    have hij := Equiv.swap_apply_left j i
    by_cases hk : k = j
    · subst k
      simp
    · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (fun he => hk ((Equiv.swap j i).injective
        (he.trans hij.symm)))]
  have hh : f (Pi.single j 1) = f (Pi.single i 1) := by rw [← heq, hperm]
  rcases ht with rfl | rfl <;> rcases hs with rfl | rfl <;> simp only [h, hh]

/-- [PROVED] For a lattice edge the one-step diagram equals the two-step diagram
at the origin. Signed coordinate symmetry makes every nearest-neighbour term in
the second step average equal to the specified one. -/
theorem V_four_one_eq_two {p : ℝ} (hτ : Summable (tau p)) {u v : Site dd} (huv : spreadAdj 1 u v) :
    V p 4 1 (v - u) = V p 4 2 0 := by
  let w := cpow (tau p) 4
  have hτ₀ (x : Site dd) : 0 ≤ tau p x := measureReal_nonneg
  have hw := cpow_summable hτ hτ₀ 4
  have hpow : Jpow 2 = conv J J := by rw [Jpow, Jpow_one]
  have hn : ∀ x, conv w J (-x) = conv w J x := fun x =>
    conv_invariant (AddEquiv.neg _) (cpow_invariant (AddEquiv.neg _) (tau_even p) 4) J_neg x
  have hp : ∀ π x, conv w J (coordinatePerm π x) = conv w J x := fun π x =>
    conv_invariant (coordinatePerm π) (cpow_invariant _ (tau_perm π p) 4) (J_perm π) x
  rw [V, V, Jpow_one, hpow, ← conv_assoc hw.1 J_summable J_summable hw.2 J_nonneg J_nonneg]
  change conv w J (v - u) = ∑' x, conv w J (0 - x) * J x
  simp_rw [zero_sub, hn, mul_comm _ (J _)]
  rw [J_support_sum]
  have he (x : Site dd) (hx : x ∈ unitSteps dd) : conv w J x = conv w J (v - u) :=
    constant_on_neighbours hn hp (mem_unitSteps.mp hx) ((adj_sub u v).mp huv)
  rw [Finset.sum_congr rfl fun x hx => he x hx]
  simp [card_unitSteps, dd]

private theorem G_invariant (e : Site dd ≃+ Site dd) (hJ : ∀ x, J (e x) = J x) (x : Site dd) :
    G (e x) = G x := by
  have he (n : ℕ) (z : Site dd) : Jpow n (e z) = Jpow n z := by
    induction n generalizing z with
    | zero => exact cpow_invariant e hJ 0 z
    | succ n ih => exact conv_invariant e ih hJ z
  unfold G
  exact tsum_congr fun n => he n x

private theorem fullWalk_power (n : ℕ) (a b : Site dd) :
    matrixPow fullWalkKernel n a b = alpha ^ n * cpow G n (b - a) := by
  induction n generalizing a b with
  | zero => simp [matrixPow, matrixId, cpow, sub_eq_zero, eq_comm]
  | succ n ih =>
    simp only [matrixPow, matrixMul, ih, fullWalkKernel, cpow, pow_succ]
    rw [← conv_term_shift a b, ← tsum_mul_left]
    exact tsum_congr fun z => by ring

/-- [PROVED] The full-resolvent parity form is determined by the two consecutive
Green convolution coefficients at the origin. The neighbour coefficient comes
from the Green equation and signed coordinate invariance. -/
theorem fullWalk_parity_power {u v : Site dd} (huv : spreadAdj 1 u v) (σ : ℝ)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    parityForm (matrixPow fullWalkKernel j) σ u v =
      (1 - walkQ) ^ j * (cpow G j 0 + σ * (cpow G j 0 - cpow G (j - 1) 0)) := by
  have hneg (z : Site dd) : cpow G j (-z) = cpow G j z :=
    cpow_invariant (AddEquiv.neg _) (G_invariant (AddEquiv.neg _) J_neg) j z
  have hperm (π : Equiv.Perm (Fin dd)) (z : Site dd) :
      cpow G j (coordinatePerm π z) = cpow G j z :=
    cpow_invariant _ (G_invariant _ (J_perm π)) j z
  have hstep : (1 / 20) * adjacency (cpow G j) 0 = cpow G j (v - u) := by
    simp only [adjacency, zero_sub, hneg]
    rw [Finset.sum_congr rfl fun x hx =>
      constant_on_neighbours hneg hperm (mem_unitSteps.mp hx) ((adj_sub u v).mp huv)]
    rw [Finset.sum_const, nsmul_eq_mul, card_unitSteps]
    norm_num [dd]
    ring
  have heq : cpow G j (v - u) = cpow G j 0 - cpow G (j - 1) 0 := by
    have h := cpowG_equation (j - 1) (by omega) 0
    rw [show j - 1 + 1 = j by omega, hstep] at h
    linarith only [h]
  have hflip : cpow G j (u - v) = cpow G j (v - u) := by
    rw [← neg_sub, hneg]
  unfold parityForm
  simp only [fullWalk_power, sub_self, hflip, heq, show 1 - walkQ = alpha by norm_num [walkQ, alpha]]
  ring

end Symmetry

section FourierPositivity

local notation "Label" => SpreadWgt dd 1
local notation "P" => spreadLaw dd 1

private theorem summable_connection {p : ℝ} (hτ : Summable (tau p)) (a : Site dd) :
    Summable (connection p a) := by
  change Summable (fun b => connection p a b)
  simp_rw [connection_eq_tau]
  exact hτ.comp_injective (i := fun x => x - a) (fun _ _ h => sub_left_inj.mp h)

private theorem cluster_finite_ae {p : ℝ} (hτ : Summable (tau p)) :
    ∀ᵐ ω ∂P, ∀ a : Site dd, (spreadCluster ω p a).Finite := by
  rw [ae_all_iff]
  intro a
  let ψ (x : Site dd) := (connectionEvent p a x).indicator (fun _ : Label => (1 : ℝ≥0∞))
  have hm (x : Site dd) : Measurable (ψ x) :=
    measurable_const.indicator (connectionEvent_measurable p a x)
  have hI : (∫⁻ ω, ∑' x, ψ x ω ∂P) ≠ ⊤ := by
    rw [lintegral_tsum (fun x => (hm x).aemeasurable)]
    have hψ (x : Site dd) : (∫⁻ ω, ψ x ω ∂P) = ENNReal.ofReal (connection p a x) := by
      change (∫⁻ ω, (connectionEvent p a x).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) = _
      rw [lintegral_indicator_const (connectionEvent_measurable p a x), one_mul]
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    simp_rw [hψ]
    have h₀ (x : Site dd) : 0 ≤ connection p a x := measureReal_nonneg
    rw [← ENNReal.ofReal_tsum_of_nonneg h₀ (summable_connection hτ a)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) hI] with ω hω
  by_contra hf
  have : Infinite ↥(spreadCluster ω p a) := Set.infinite_coe_iff.mpr hf
  have hh : (∑' x, ψ x ω) = ∑' _ : ↥(spreadCluster ω p a), (1 : ℝ≥0∞) := by
    exact (tsum_subtype (spreadCluster ω p a) (fun _ => (1 : ℝ≥0∞))).symm
  rw [hh, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hω
  exact (lt_irrefl _) hω

private def clusterMass (p : ℝ) (a : Site dd) (ω : Label) : ℝ :=
  ∑' x, (spreadCluster ω p a).indicator (fun _ => (1 : ℝ)) x

private def clusterFourier (p : ℝ) (k : Frequency) (a : Site dd) (ω : Label) : ℂ :=
  ∑' x, (spreadCluster ω p a).indicator (fun x => character k (x - a)) x

private def clusterTransport (p : ℝ) (k : Frequency) (a b : Site dd) (ω : Label) : ℂ :=
  (spreadCluster ω p a).indicator (fun _ => (clusterMass p a ω : ℂ)⁻¹ * clusterFourier p k a ω) b

private theorem measurable_clusterTransport (p : ℝ) (k : Frequency) (a b : Site dd) :
    Measurable (clusterTransport p k a b) := by
  have hm : Measurable (clusterMass p a) :=
    Measurable.tsum fun x => measurable_const.indicator (connectionEvent_measurable p a x)
  have hf : Measurable (clusterFourier p k a) :=
    Measurable.tsum fun x => measurable_const.indicator (connectionEvent_measurable p a x)
  exact (Complex.continuous_ofReal.measurable.comp hm).inv.mul hf |>.indicator
    (connectionEvent_measurable p a b)

private theorem clusterMass_pos {p : ℝ} {a : Site dd} {ω : Label}
    (hf : (spreadCluster ω p a).Finite) : 0 < clusterMass p a ω := by
  have hs : Summable (fun x => (spreadCluster ω p a).indicator (fun _ => (1 : ℝ)) x) :=
    summable_of_ne_finset_zero (s := hf.toFinset) fun x hx => by
      rw [Set.indicator_of_notMem (by simpa only [Set.Finite.mem_toFinset] using hx)]
  refine zero_lt_one.trans_le ?_
  have h := hs.le_tsum a fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  simpa only [clusterMass, Set.indicator_of_mem (show a ∈ spreadCluster ω p a from
    Relation.ReflTransGen.refl)] using h

private theorem clusterFourier_norm_le {p : ℝ} (k : Frequency) {a : Site dd} {ω : Label}
    (hf : (spreadCluster ω p a).Finite) : ‖clusterFourier p k a ω‖ ≤ clusterMass p a ω := by
  unfold clusterFourier clusterMass
  have he (x : Site dd) :
      ‖(spreadCluster ω p a).indicator (fun x => character k (x - a)) x‖ =
        (spreadCluster ω p a).indicator (fun _ => (1 : ℝ)) x := by
    simp only [Set.indicator_apply, apply_ite norm, character_norm, norm_zero]
  exact (norm_tsum_le_tsum_norm (summable_of_ne_finset_zero (s := hf.toFinset) (fun x hx => by
    rw [he, Set.indicator_of_notMem (by simpa only [Set.Finite.mem_toFinset] using hx)]))).trans_eq
    (tsum_congr he)

private theorem clusterTransport_norm_le {p : ℝ} (k : Frequency) (a b : Site dd) (ω : Label)
    (hf : (spreadCluster ω p a).Finite) :
    ‖clusterTransport p k a b ω‖ ≤ (connectionEvent p a b).indicator (fun _ => (1 : ℝ)) ω := by
  by_cases hb : b ∈ spreadCluster ω p a
  · have hm := clusterMass_pos hf
    rw [clusterTransport, Set.indicator_of_mem hb, Set.indicator_of_mem (show ω ∈ connectionEvent p a b from hb),
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm.le]
    exact (mul_le_mul_of_nonneg_left (clusterFourier_norm_le k hf) (inv_nonneg.mpr hm.le)).trans_eq
      (inv_mul_cancel₀ hm.ne')
  · rw [clusterTransport, Set.indicator_of_notMem hb, Set.indicator_of_notMem
      (show ω ∉ connectionEvent p a b from hb), norm_zero]

private theorem clusterTransport_translate (p : ℝ) (k : Frequency) (a : Site dd) (ω : Label) :
    clusterTransport p k 0 (-a) (pullLabels (Equiv.addLeft a) (spreadAdj_translate a) ω) =
      clusterTransport p k a 0 ω := by
  let η := pullLabels (Equiv.addLeft a) (spreadAdj_translate a) ω
  have he (x : Site dd) : x ∈ spreadCluster η p 0 ↔ a + x ∈ spreadCluster ω p a := by
    have hx := reach_pullLabels (Equiv.addLeft a) (spreadAdj_translate a) p ω 0 x
    change x ∈ spreadCluster η p 0 ↔ a + x ∈ spreadCluster ω p (a + 0) at hx
    simpa only [add_zero] using hx
  have hM : clusterMass p 0 η = clusterMass p a ω := by
    unfold clusterMass
    rw [← (Equiv.addLeft a).tsum_eq ((spreadCluster ω p a).indicator (fun _ => (1 : ℝ)))]
    change (∑' x, (spreadCluster η p 0).indicator (fun _ => (1 : ℝ)) x) =
      ∑' x, (spreadCluster ω p a).indicator (fun _ => (1 : ℝ)) (a + x)
    simp only [Set.indicator_apply, he]
  have hF : clusterFourier p k 0 η = clusterFourier p k a ω := by
    unfold clusterFourier
    rw [← (Equiv.addLeft a).tsum_eq ((spreadCluster ω p a).indicator (fun x => character k (x - a)))]
    change (∑' x, (spreadCluster η p 0).indicator (fun x => character k (x - 0)) x) =
      ∑' x, (spreadCluster ω p a).indicator (fun x => character k (x - a)) (a + x)
    simp only [Set.indicator_apply, he, sub_zero, add_sub_cancel_left]
  have hzero := he (-a)
  rw [add_neg_cancel] at hzero
  simp only [clusterTransport, η, Set.indicator_apply, hzero, hM, hF]

/-- [PROVED] The two-point Fourier series is nonnegative whenever susceptibility
is finite. The mass sent by a site to its cluster is its normalized Fourier
sum. Translation invariance identifies the incoming sum with the outgoing sum,
and the incoming sum is a squared modulus divided by the cluster size. -/
theorem tau_fourier_nonneg {p : ℝ} (hτ : Summable (tau p)) (k : Frequency) :
    0 ≤ fourierReal (tau p) k := by
  let U := clusterTransport p k
  have ha := cluster_finite_ae hτ
  have hU (a b : Site dd) : Integrable (U a b) P := by
    apply ((integrable_const (1 : ℝ)).indicator (connectionEvent_measurable p a b)).mono'
      (measurable_clusterTransport p k a b).aestronglyMeasurable
    filter_upwards [ha] with ω hω using clusterTransport_norm_le k a b ω (hω a)
  have hnorm (a b : Site dd) : (∫ ω, ‖U a b ω‖ ∂P) ≤ connection p a b := by
    have he : (∫ ω, (connectionEvent p a b).indicator (fun _ => (1 : ℝ)) ω ∂P) = connection p a b := by
      rw [integral_indicator_const (1 : ℝ) (connectionEvent_measurable p a b)]
      simp [connection]
    rw [← he]
    apply integral_mono_ae (hU a b).norm
      ((integrable_const (1 : ℝ)).indicator (connectionEvent_measurable p a b))
    filter_upwards [ha] with ω hω using clusterTransport_norm_le k a b ω (hω a)
  have hou : Summable (fun b => ∫ ω, ‖U 0 b ω‖ ∂P) :=
    .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (hnorm 0) (summable_connection hτ 0)
  have hin : Summable (fun a => ∫ ω, ‖U a 0 ω‖ ∂P) :=
    .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun a => (hnorm a 0).trans_eq
      (connection_symm p a 0)) (summable_connection hτ 0)
  have heq (a : Site dd) : (∫ ω, U a 0 ω ∂P) = ∫ ω, U 0 (-a) ω ∂P := by
    change (∫ ω, clusterTransport p k a 0 ω ∂P) = ∫ ω, clusterTransport p k 0 (-a) ω ∂P
    simp_rw [← clusterTransport_translate p k a]
    have hm := pullLabels_preserving (Equiv.addLeft a) (spreadAdj_translate a)
    have he := integral_map_of_stronglyMeasurable (μ := P) hm.measurable
      (measurable_clusterTransport p k 0 (-a)).stronglyMeasurable
    rw [hm.map_eq] at he
    exact he.symm
  have hbalance : (∫ ω, ∑' b, U 0 b ω ∂P) = ∫ ω, ∑' a, U a 0 ω ∂P := by
    rw [← integral_tsum_of_summable_integral_norm (hU 0) hou,
      ← integral_tsum_of_summable_integral_norm (fun a => hU a 0) hin]
    simp_rw [heq]
    exact ((Equiv.neg (Site dd)).tsum_eq (fun a => ∫ ω, U 0 a ω ∂P)).symm
  have hrow : (fun ω => ∑' b, U 0 b ω) =ᵐ[P] clusterFourier p k 0 := by
    filter_upwards [ha] with ω hω
    let M := clusterMass p 0 ω
    let S := clusterFourier p k 0 ω
    have hM : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (clusterMass_pos (hω 0)).ne'
    have hpt (b : Site dd) : U 0 b ω =
        ((M : ℂ)⁻¹ * S) * (spreadCluster ω p 0).indicator (fun _ => (1 : ℂ)) b := by
      by_cases hb : b ∈ spreadCluster ω p 0 <;> simp [U, clusterTransport, hb, M, S]
    have hsum : (∑' b, (spreadCluster ω p 0).indicator (fun _ => (1 : ℂ)) b) = (M : ℂ) := by
      change _ = (↑(∑' b, (spreadCluster ω p 0).indicator (fun _ => (1 : ℝ)) b) : ℂ)
      rw [Complex.ofReal_tsum]
      exact tsum_congr fun b => by
        by_cases hb : b ∈ spreadCluster ω p 0 <;> simp [hb]
    simp_rw [hpt]
    rw [tsum_mul_left, hsum]
    change (M : ℂ)⁻¹ * S * (M : ℂ) = S
    rw [mul_right_comm, inv_mul_cancel₀ hM, one_mul]
  have hcol : ∀ᵐ ω ∂P, 0 ≤ (∑' a, U a 0 ω).re := by
    filter_upwards [ha] with ω hω
    let M := clusterMass p 0 ω
    let S := clusterFourier p k 0 ω
    have hc (a : Site dd) (h : a ∈ spreadCluster ω p 0) :
        spreadCluster ω p a = spreadCluster ω p 0 :=
      Set.ext fun _ => ⟨fun h' => h.trans h', fun h' => (reach_symm h).trans h'⟩
    have hpt (a : Site dd) : U a 0 ω = ((M : ℂ)⁻¹ * S) *
        conj ((spreadCluster ω p 0).indicator (character k) a) := by
      by_cases h : a ∈ spreadCluster ω p 0
      · have hm : clusterMass p a ω = M := by simp only [M, clusterMass, hc a h]
        have hs : clusterFourier p k a ω = S * conj (character k a) := by
          dsimp only [S, clusterFourier]
          rw [hc a h, ← tsum_mul_right]
          apply tsum_congr
          intro b
          by_cases hb : b ∈ spreadCluster ω p 0
          · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, sub_zero, sub_eq_add_neg,
              character_add, character_neg]
          · simp only [Set.indicator_of_notMem hb, zero_mul]
        simp only [U, clusterTransport, Set.indicator_of_mem h, Set.indicator_of_mem (reach_symm h),
          hm, hs, mul_assoc]
      · simp only [U, clusterTransport, Set.indicator_of_notMem h,
          Set.indicator_of_notMem (fun hh => h (reach_symm hh)), map_zero, mul_zero]
    simp_rw [hpt, tsum_mul_left, ← Complex.conj_tsum]
    rw [show (∑' a, (spreadCluster ω p 0).indicator (character k) a) = S by
      simp only [S, clusterFourier, sub_zero]]
    change 0 ≤ (((M : ℂ)⁻¹ * S) * conj S).re
    rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr (clusterMass_pos (hω 0)).le) (Complex.normSq_nonneg _)
  have hFourier : (∫ ω, clusterFourier p k 0 ω ∂P) = fourier (fun x => (tau p x : ℂ)) k := by
    let Y (x : Site dd) := (connectionEvent p 0 x).indicator (fun _ : Label => character k x)
    have hY (x : Site dd) : Integrable (Y x) P :=
      (integrable_const _).indicator (connectionEvent_measurable p 0 x)
    have hYn (x : Site dd) : (∫ ω, ‖Y x ω‖ ∂P) = tau p x := by
      simp only [Y, Set.indicator_apply, apply_ite norm, character_norm, norm_zero]
      rw [← show (connectionEvent p 0 x).indicator (fun _ => (1 : ℝ)) =
          fun ω => if ω ∈ connectionEvent p 0 x then 1 else 0 from rfl, integral_indicator_const]
      · simp [tau, connectionEvent]
      · exact connectionEvent_measurable p 0 x
    have hsum : Summable (fun x => ∫ ω, ‖Y x ω‖ ∂P) := by simpa only [hYn] using hτ
    simp only [clusterFourier, sub_zero]
    change (∫ ω, ∑' x, Y x ω ∂P) = _
    rw [← integral_tsum_of_summable_integral_norm hY hsum]
    apply tsum_congr
    intro x
    change (∫ ω, (connectionEvent p 0 x).indicator (fun _ => character k x) ω ∂P) = _
    rw [integral_indicator_const _ (connectionEvent_measurable p 0 x)]
    rfl
  unfold fourierReal
  rw [← hFourier, ← integral_congr_ae hrow, hbalance]
  by_cases hi : Integrable (fun ω => ∑' a, U a 0 ω) P
  · change 0 ≤ RCLike.re (∫ ω, ∑' a, U a 0 ω ∂P)
    rw [← integral_re hi]
    exact integral_nonneg_of_ae hcol
  · rw [integral_undef hi, Complex.zero_re]

end FourierPositivity

section Triangle

private theorem deletedTau_le_tau (p : ℝ) (u v a b : Site dd) :
    deletedTau p u v a b ≤ tau p (b - a) := by
  rw [← connection_eq_tau]
  exact measureReal_mono (fun _ h => h.mono (fun _ _ h' => h'.1) a b)

private theorem deletedTau_mono (u v a b : Site dd) :
    Monotone (fun p => deletedTau p u v a b) := by
  intro p q hpq
  exact measureReal_mono (fun _ h => h.mono (fun _ _ h' => ⟨⟨h'.1.1, h'.1.2.trans hpq⟩, h'.2⟩) a b)

private theorem summable_conv_term_shift {f g : Site dd → ℝ} (hf : Summable f) (hg : Summable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (a b : Site dd) :
    Summable (fun z => f (z - a) * g (b - z)) :=
  (hf.mul_of_nonneg hg hf₀ hg₀).comp_injective (i := fun z => (z - a, b - z))
    (fun _ _ h => sub_left_inj.mp (congrArg Prod.fst h))

private def chainTerm (A B C : LatticeMatrix) (a b : Site dd) (z : Site dd × Site dd) : ℝ :=
  A a z.2 * B z.2 z.1 * C z.1 b

private def displacementKernel (f : Site dd → ℝ) : LatticeMatrix := fun a b => f (b - a)

private theorem chain_sum_translates {f g h : Site dd → ℝ} (hf : Summable f) (hg : Summable g)
    (hh : Summable h) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (hh₀ : ∀ x, 0 ≤ h x)
    (a b : Site dd) :
    let K := chainTerm (displacementKernel f) (displacementKernel g) (displacementKernel h) a b
    Summable K ∧ (∑' z, K z) = conv (conv f g) h (b - a) := by
  dsimp only
  let K := chainTerm (displacementKernel f) (displacementKernel g) (displacementKernel h) a b
  have hrow (z : Site dd) : Summable (fun y => K (z, y)) := by
    change Summable (fun y => f (y - a) * g (z - y) * h (b - z))
    exact (summable_conv_term_shift hf hg hf₀ hg₀ a z).mul_right (h (b - z))
  have hsum (z : Site dd) : (∑' y, K (z, y)) = conv f g (z - a) * h (b - z) := by
    simp only [K, chainTerm, displacementKernel, tsum_mul_right, conv_term_shift]
  have hall : Summable K := by
    refine (summable_prod_of_nonneg (f := K)
      (fun z => mul_nonneg (mul_nonneg (hf₀ _) (hg₀ _)) (hh₀ _))).mpr ⟨hrow, ?_⟩
    simp only [hsum]
    exact summable_conv_term_shift (summable_conv hf hg hf₀ hg₀) hh (conv_nonneg hf₀ hg₀) hh₀ a b
  change Summable K ∧ (∑' z, K z) = conv (conv f g) h (b - a)
  refine ⟨hall, ?_⟩
  rw [hall.tsum_prod' hrow]
  simp only [hsum, conv_term_shift]

private theorem chainTerm_nonneg {A B C : LatticeMatrix}
    (hA : ∀ a b, 0 ≤ A a b) (hB : ∀ a b, 0 ≤ B a b) (hC : ∀ a b, 0 ≤ C a b)
    (a b : Site dd) (z : Site dd × Site dd) : 0 ≤ chainTerm A B C a b z :=
  mul_nonneg (mul_nonneg (hA _ _) (hB _ _)) (hC _ _)

private theorem chainTerm_le {A B C F G H : LatticeMatrix}
    (hA : ∀ a b, A a b ≤ F a b) (hB : ∀ a b, B a b ≤ G a b) (hC : ∀ a b, C a b ≤ H a b)
    (hA₀ : ∀ a b, 0 ≤ A a b) (hB₀ : ∀ a b, 0 ≤ B a b) (hC₀ : ∀ a b, 0 ≤ C a b)
    (a b : Site dd) (z : Site dd × Site dd) :
    chainTerm A B C a b z ≤ chainTerm F G H a b z := by
  unfold chainTerm
  exact mul_le_mul (mul_le_mul (hA _ _) (hB _ _) (hB₀ _ _) ((hA₀ _ _).trans (hA _ _)))
    (hC _ _) (hC₀ _ _) (mul_nonneg ((hA₀ _ _).trans (hA _ _)) ((hB₀ _ _).trans (hB _ _)))

private theorem matrix_cube_eq_chain {A : LatticeMatrix} {f : Site dd → ℝ}
    (hA : ∀ a b, 0 ≤ A a b) (hle : ∀ a b, A a b ≤ f (b - a))
    (hf : Summable f) (hf₀ : ∀ x, 0 ≤ f x) (a b : Site dd) :
    let K := chainTerm A A A a b
    Summable K ∧ matrixPow A 3 a b = ∑' z, K z := by
  dsimp only
  have hr (z : Site dd) : Summable (fun y => chainTerm A A A a b (z, y)) := by
    have h : Summable (fun y => A a y * A y z) :=
      Summable.of_nonneg_of_le (fun y => mul_nonneg (hA a y) (hA y z))
        (fun y => mul_le_mul (hle a y) (hle y z) (hA y z) (hf₀ (y - a)))
        (summable_conv_term_shift hf hf hf₀ hf₀ a z)
    exact h.mul_right (A z b)
  have hs : Summable (chainTerm A A A a b) :=
    .of_nonneg_of_le (chainTerm_nonneg hA hA hA a b) (chainTerm_le hle hle hle hA hA hA a b)
      (chain_sum_translates hf hf hf hf₀ hf₀ hf₀ a b).1
  refine ⟨hs, ?_⟩
  have h₁ : matrixPow A 1 = A := funext fun x => funext fun y => latticeId_left A x y
  change matrixMul (matrixMul (matrixPow A 1) A) A a b = _
  rw [h₁]
  change (∑' z, (∑' y, A a y * A y z) * A z b) = ∑' z, chainTerm A A A a b z
  rw [hs.tsum_prod' hr]
  simp only [chainTerm, tsum_mul_right]

private theorem V_two_one_eq (p : ℝ) : V p 2 1 = conv (conv (tau p) (tau p)) J := by
  rw [V, cpow, cpow_one, Jpow_one]

private theorem conv_mono_nonneg {f f' g g' : Site dd → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hf' : Summable f') (hg' : Summable g')
    (hleF : ∀ x, f x ≤ f' x) (hleG : ∀ x, g x ≤ g' x) (x : Site dd) :
    conv f g x ≤ conv f' g' x := by
  have hsum := summable_conv_term hf' hg' (fun y => (hf y).trans (hleF y))
    (fun y => (hg y).trans (hleG y)) x
  have hle (y) := mul_le_mul (hleF (x - y)) (hleG y) (hg y) ((hf _).trans (hleF _))
  exact Summable.tsum_le_tsum hle
    (.of_nonneg_of_le (fun y => mul_nonneg (hf _) (hg y)) hle hsum) hsum

private theorem V_two_one_mono {p r : ℝ} (hpr : p ≤ r) (hr : Summable (tau r)) (x : Site dd) :
    V p 2 1 x ≤ V r 2 1 x := by
  have h₀ (s) (z) : 0 ≤ tau s z := measureReal_nonneg
  rw [V_two_one_eq, V_two_one_eq]
  exact conv_mono_nonneg (conv_nonneg (h₀ p) (h₀ p)) J_nonneg
    (summable_conv hr hr (h₀ r) (h₀ r)) J_summable
    (conv_mono_nonneg (h₀ p) (h₀ p) hr hr (tau_param_mono hpr) (tau_param_mono hpr)) (fun _ => le_rfl) x

private theorem derivative_convolutions {f : Site dd → ℝ} (hf : Summable f) (h₀ : ∀ z, 0 ≤ f z) :
    let g := conv (conv f f) J
    conv (conv g f) f = conv (cpow f 4) J ∧
      conv (conv f g) f = conv (cpow f 4) J ∧
      conv (conv f f) g = conv (cpow f 4) J := by
  dsimp only
  have hff := summable_conv hf hf h₀ h₀
  have hff₀ := conv_nonneg h₀ h₀
  have hg := summable_conv hff J_summable hff₀ J_nonneg
  have hg₀ := conv_nonneg hff₀ J_nonneg
  have moveStep {L : Site dd → ℝ} (hL : Summable L) (hL₀ : ∀ z, 0 ≤ L z) :
      conv (conv L J) f = conv (conv L f) J := by
    rw [conv_assoc hL J_summable hf hL₀ J_nonneg h₀, conv_comm J f,
      ← conv_assoc hL hf J_summable hL₀ h₀ J_nonneg]
  have hone : conv (conv (conv (conv f f) J) f) f = conv (cpow f 4) J := by
    rw [moveStep hff hff₀, moveStep (summable_conv hff hf hff₀ h₀) (conv_nonneg hff₀ h₀)]
    simp only [show cpow f 4 = conv (conv (conv f f) f) f by
      rw [cpow, cpow, cpow, cpow_one]]
  exact ⟨hone, (congrArg (fun x => conv x f) (conv_comm f _)).trans hone,
    (conv_comm _ _).trans ((conv_assoc hg hf hf hg₀ h₀ h₀).symm.trans hone)⟩

local notation "Bond" => SpreadBond dd 1

private theorem finiteConnectivity_le_tau (F : Finset Bond) (p : ℝ) (a b : Site dd) :
    finiteConnectivity F a b p ≤ tau p (b - a) := by
  rw [← connection_eq_tau, finiteConnectivity, finiteConnection_preimage, connection]
  exact measureReal_mono (fun _ h => h.mono (fun _ _ h' => h'.1) a b)

private theorem bond_has_endpoints (i : Bond) : ∃ a b : Site dd, i.val = s(a, b) :=
  Sym2.inductionOn i.val fun a b => ⟨a, b, rfl⟩

set_option maxHeartbeats 800000 in
/-- [PROVED] The finite-volume Russo derivative is bounded by the unrestricted
two-point convolution. Each unordered bond contributes its two orientations. -/
theorem finiteConnectivity_deriv_le (F : Finset Bond) (a b : Site dd) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hs : Summable (tau p)) :
    DifferentiableAt ℝ (finiteConnectivity F a b) p ∧
      deriv (finiteConnectivity F a b) p ≤ 20 * V p 2 1 (b - a) := by
  let w (i : F) := pivotalWeight (fun _ => p) (finiteConnectionEvent F a b) i
  have hd := finiteConnectivity_russo F a b hp
  have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have ht (i : F) : (spreadLaw dd 1).real
      (volumeConfig F p ⁻¹' closedPivotal (finiteConnectionEvent F a b) i) / (1 - p) = w i := by
    rw [volumeConfig_prob F hp', prob_closedPivotal_eq]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hp.2.ne')
  have hsum : deriv (finiteConnectivity F a b) p = ∑ i : F, w i := by rw [hd.deriv]; simp only [ht]
  refine ⟨hd.differentiableAt, ?_⟩
  choose x y hxy using (fun i : F => bond_has_endpoints i.val)
  have hadj (i : F) : spreadAdj 1 (x i) (y i) := by
    have h := i.val.property
    rwa [hxy i] at h
  have hne (i : F) : x i ≠ y i := (spreadGraph dd 1).ne_of_adj (hadj i)
  let e (i : F × Bool) : Site dd × Site dd := if i.2 then (y i.1, x i.1) else (x i.1, y i.1)
  have he (i : F × Bool) : s((e i).2, (e i).1) = i.1.val.val := by
    rcases i with ⟨i, b⟩
    cases b <;> simp only [e, Bool.false_eq_true, ite_false, ite_true, hxy, Sym2.eq_swap]
  have hei : Function.Injective e := by
    rintro ⟨i, r⟩ ⟨j, s⟩ h
    have hij : i = j := by
      apply Subtype.ext
      apply Subtype.ext
      rw [← he (i, r), ← he (j, s), h]
    subst j
    cases r <;> cases s
    · rfl
    · exact (hne i (congrArg Prod.fst h)).elim
    · exact (hne i (congrArg Prod.snd h)).elim
    · rfl
  have hτ (x : Site dd) : 0 ≤ tau p x := measureReal_nonneg
  let L := chainTerm (displacementKernel (tau p)) (displacementKernel J) (displacementKernel (tau p)) a b
  have hL₀ : ∀ z, 0 ≤ L z :=
    chainTerm_nonneg (fun _ _ => hτ _) (fun _ _ => J_nonneg _) (fun _ _ => hτ _) a b
  have hL := chain_sum_translates hs J_summable hs hτ J_nonneg hτ a b
  have hJy (i : F) : J (y i - x i) = 1 / 20 := by
    simp only [J, (adj_sub _ _).mp (hadj i), ite_true]
  have hJx (i : F) : J (x i - y i) = 1 / 20 := by rw [← neg_sub, J_neg, hJy]
  have hwt (i : F) : w i ≤ 20 * (L (e (i, true)) + L (e (i, false))) := by
    have hw := finite_pivotalWeight_le F i (a := a) (b := b) (hxy i) hp'
    have H (z w : Site dd) : finiteConnectivity F a z p * finiteConnectivity F w b p ≤
        tau p (z - a) * tau p (b - w) :=
      mul_le_mul (finiteConnectivity_le_tau F p a z) (finiteConnectivity_le_tau F p w b)
        measureReal_nonneg (hτ _)
    refine (hw.trans (add_le_add (H (x i) (y i)) (H (y i) (x i)))).trans_eq ?_
    simp only [L, e, chainTerm, displacementKernel, ite_true, Bool.false_eq_true, ite_false, hJy, hJx]
    ring
  rw [hsum]
  have hf : (∑ i : F, 20 * (L (e (i, true)) + L (e (i, false)))) =
      20 * ∑ i : F × Bool, L (e i) := by
    rw [Finset.mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (Finset.univ : Finset Bool) = {true, false} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton, mul_add]
  have hsumL : (∑ i : F × Bool, L (e i)) ≤ ∑' z, L z := by
    let emb : (F × Bool) ↪ (Site dd × Site dd) := ⟨e, hei⟩
    calc
      _ = ∑ z ∈ (Finset.univ : Finset (F × Bool)).map emb, L z :=
        (Finset.sum_map _ emb L).symm
      _ ≤ _ := hL.1.sum_le_tsum _ (fun z _ => hL₀ z)
  have hconv : (∑' z, L z) = V p 2 1 (b - a) := by
    rw [hL.2, V_two_one_eq, conv_assoc hs J_summable hs hτ J_nonneg hτ, conv_comm J (tau p),
      ← conv_assoc hs hs J_summable hτ hτ J_nonneg]
  exact (Finset.sum_le_sum (fun i _ => hwt i)).trans
    (hf.trans_le ((mul_le_mul_of_nonneg_left hsumL (by norm_num)).trans_eq (congrArg (20 * ·) hconv)))

set_option maxHeartbeats 1500000 in
/-- [PROVED] The deleted-triangle product rule under pointwise Russo bounds on a
neighbourhood. Susceptibility at the upper endpoint supplies the summable majorants
for differentiating the countable sum. -/
theorem deletedTriangle_deriv_of_twoPoint (u v : Site dd) {p r : ℝ} (hp : p ∈ Ioo (0 : ℝ) r)
    (hr : Summable (tau r))
    (hRusso : ∀ q ∈ Ioo (0 : ℝ) r, ∀ a b : Site dd,
      DifferentiableAt ℝ (fun t => deletedTau t u v a b) q ∧
      deriv (fun t => deletedTau t u v a b) q ≤ 20 * V q 2 1 (b - a)) :
    DifferentiableAt ℝ (deletedTriangle u v) p ∧
      deriv (deletedTriangle u v) p ≤ 3 * 20 * V p 4 1 (v - u) := by
  let T (q : ℝ) := deletedTau q u v
  let L (q : ℝ) (a b : Site dd) := deriv (fun t => T t a b) q
  let F (q : ℝ) := displacementKernel (tau q)
  let H (q : ℝ) := displacementKernel (V q 2 1)
  have hT (q : ℝ) (a b : Site dd) : 0 ≤ T q a b := measureReal_nonneg
  have hL (q : ℝ) (a b : Site dd) : 0 ≤ L q a b := (deletedTau_mono u v a b).deriv_nonneg
  have hτ (q : ℝ) (x : Site dd) : 0 ≤ tau q x := measureReal_nonneg
  have hτs (q : ℝ) (hq : q ≤ r) : Summable (tau q) :=
    .of_nonneg_of_le (hτ q) (tau_param_mono hq) hr
  have hHs (q : ℝ) (hq : q ≤ r) : Summable (V q 2 1) := by
    rw [V_two_one_eq]
    exact summable_conv (summable_conv (hτs q hq) (hτs q hq) (hτ q) (hτ q)) J_summable
      (conv_nonneg (hτ q) (hτ q)) J_nonneg
  have hH (q : ℝ) (z : Site dd) : 0 ≤ V q 2 1 z := by
    rw [V_two_one_eq]
    exact conv_nonneg (conv_nonneg (hτ q) (hτ q)) J_nonneg z
  let K (z : Site dd × Site dd) (q : ℝ) := chainTerm (T q) (T q) (T q) u v z
  let dK (z : Site dd × Site dd) (q : ℝ) :=
    chainTerm (L q) (T q) (T q) u v z + chainTerm (T q) (L q) (T q) u v z +
      chainTerm (T q) (T q) (L q) u v z
  let majorant (q : ℝ) (z : Site dd × Site dd) := 20 *
    (chainTerm (H q) (F q) (F q) u v z + chainTerm (F q) (H q) (F q) u v z +
      chainTerm (F q) (F q) (H q) u v z)
  have hMsum (q : ℝ) (hq : q ≤ r) : Summable (majorant q) := by
    have hf := hτs q hq
    have hhs := hHs q hq
    exact (((chain_sum_translates hhs hf hf (hH q) (hτ q) (hτ q) u v).1.add
      (chain_sum_translates hf hhs hf (hτ q) (hH q) (hτ q) u v).1).add
      (chain_sum_translates hf hf hhs (hτ q) (hτ q) (hH q) u v).1).mul_left _
  have hmajor {q s : ℝ} (hq : q ∈ Ioo (0 : ℝ) r) (hqs : q ≤ s) (hs : s ≤ r)
      (z : Site dd × Site dd) : ‖dK z q‖ ≤ majorant s z := by
    have ht (a b : Site dd) : T q a b ≤ F s a b :=
      (deletedTau_le_tau q u v a b).trans (tau_param_mono hqs _)
    have hl (a b : Site dd) : L q a b ≤ 20 * H s a b :=
      (hRusso q hq a b).2.trans (mul_le_mul_of_nonneg_left (V_two_one_mono hqs (hτs s hs) _) (by norm_num))
    have h1 := chainTerm_le hl ht ht (hL q) (hT q) (hT q) u v z
    have h2 := chainTerm_le ht hl ht (hT q) (hL q) (hT q) u v z
    have h3 := chainTerm_le ht ht hl (hT q) (hT q) (hL q) u v z
    have hnon : 0 ≤ dK z q := add_nonneg
      (add_nonneg (chainTerm_nonneg (hL q) (hT q) (hT q) u v z)
        (chainTerm_nonneg (hT q) (hL q) (hT q) u v z))
      (chainTerm_nonneg (hT q) (hT q) (hL q) u v z)
    rw [Real.norm_of_nonneg hnon]
    dsimp only [dK, majorant, chainTerm] at *
    linarith only [h1, h2, h3]
  have hK (z : Site dd × Site dd) (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) r) :
      HasDerivAt (K z) (dK z q) q := by
    have hd (a b : Site dd) := (hRusso q hq a b).1.hasDerivAt
    convert ((hd u z.2).mul (hd z.2 z.1)).mul (hd z.1 v) using 1
    · rfl
    · dsimp only [dK, chainTerm, T, L, Pi.mul_apply]
      ring
  have hEq (q : ℝ) (hq : q ≤ r) :
      Summable (fun z => K z q) ∧ deletedTriangle u v q = ∑' z, K z q :=
    matrix_cube_eq_chain (hT q) (deletedTau_le_tau q u v) (hτs q hq) (hτ q) u v
  have hd := hasDerivAt_tsum_of_isPreconnected (hMsum r le_rfl) isOpen_Ioo
    (convex_Ioo (0 : ℝ) r).isPreconnected hK
    (fun z q hq => hmajor hq hq.2.le le_rfl z) hp (hEq p hp.2.le).1 hp
  have hdf := hd.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq using (hEq q hq.2.le).2)
  refine ⟨hdf.differentiableAt, ?_⟩
  rw [hdf.deriv]
  have hder := Summable.tsum_le_tsum
    (fun z => (le_abs_self (dK z p)).trans (hmajor hp le_rfl hp.2.le z))
    ((hMsum p hp.2.le).of_norm_bounded (fun z => hmajor hp le_rfl hp.2.le z)) (hMsum p hp.2.le)
  refine hder.trans_eq ?_
  have hf := hτs p hp.2.le
  have hg := hHs p hp.2.le
  have h1 := chain_sum_translates hg hf hf (hH p) (hτ p) (hτ p) u v
  have h2 := chain_sum_translates hf hg hf (hτ p) (hH p) (hτ p) u v
  have h3 := chain_sum_translates hf hf hg (hτ p) (hτ p) (hH p) u v
  change (∑' z, 20 * (chainTerm (displacementKernel (V p 2 1)) (displacementKernel (tau p))
    (displacementKernel (tau p)) u v z +
    chainTerm (displacementKernel (tau p)) (displacementKernel (V p 2 1))
      (displacementKernel (tau p)) u v z +
    chainTerm (displacementKernel (tau p)) (displacementKernel (tau p))
      (displacementKernel (V p 2 1)) u v z)) = _
  rw [tsum_mul_left, (h1.1.add h2.1).tsum_add h3.1, h1.1.tsum_add h2.1, h1.2, h2.2, h3.2,
    V_two_one_eq]
  obtain ⟨h₁, h₂, h₃⟩ := derivative_convolutions hf (hτ p)
  rw [h₁, h₂, h₃, V, Jpow_one]
  ring

end Triangle

section PivotalExhaustion

local notation "Bond" => SpreadBond dd 1
local notation "Label" => SpreadWgt dd 1
local notation "P" => spreadLaw dd 1

private def volumeOpen (S : Set Bond) (i : Option Bond) (ω : Label) (p : ℝ)
    (x y : Site dd) : Prop :=
  ∃ j ∈ S, j.val = s(x, y) ∧ ((ω j : ℝ) ≤ p ∨ some j = i)

private def deletedBondSet (u v : Site dd) : Set Bond := {i | i.val ≠ s(u, v)}

private def closedPivotalEvent (S : Set Bond) (i : Bond) (a b : Site dd) (p : ℝ) :
    Set Label :=
  {ω | ¬ Relation.ReflTransGen (volumeOpen S none ω p) a b ∧
    Relation.ReflTransGen (volumeOpen S (some i) ω p) a b}

private theorem closedPivotalEvent_eq_empty {S : Set Bond} {i : Bond} (hi : i ∉ S)
    (a b : Site dd) (p : ℝ) :
    closedPivotalEvent S i a b p = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro ω hω
  exact hω.1 (hω.2.mono (by
    rintro x y ⟨j, hj, he, hp | hji⟩
    · exact ⟨j, hj, he, Or.inl hp⟩
    · exact (hi (Option.some.inj hji ▸ hj)).elim) a b)

private theorem closedPivotalEvent_finset (F : Finset Bond) (i : F) (a b : Site dd) (p : ℝ) :
    closedPivotalEvent (F : Set Bond) i.val a b p =
      volumeConfig F p ⁻¹' closedPivotal (finiteConnectionEvent F a b) i := by
  ext ω
  have hbase (x y : Site dd) :
      volumeOpen (F : Set Bond) none ω p x y ↔ bitEdge (volumeConfig F p ω) x y := by
    exact ⟨fun ⟨j, hj, he, hp⟩ =>
        ⟨⟨j, hj⟩, he, decide_eq_true (hp.resolve_right (Option.some_ne_none _))⟩,
      fun ⟨j, he, hp⟩ => ⟨j.val, j.property, he, Or.inl (of_decide_eq_true hp)⟩⟩
  have hforce (x y : Site dd) :
      volumeOpen (F : Set Bond) (some i.val) ω p x y ↔
        bitEdge (Function.update (volumeConfig F p ω) i true) x y := by
    have hbit (j : F) :
        ((ω j.val : ℝ) ≤ p ∨ some j.val = some i.val) ↔
          Function.update (volumeConfig F p ω) i true j = true := by
      by_cases hj : j = i
      · subst j
        simp
      · have hv : j.val ≠ i.val := fun h => hj (Subtype.ext h)
        simp [Function.update_of_ne hj, hv, volumeConfig, volumeConfigWith]
    exact ⟨fun ⟨j, hj, he, hp⟩ => ⟨⟨j, hj⟩, he, (hbit ⟨j, hj⟩).mp hp⟩,
      fun ⟨j, he, hp⟩ => ⟨j.val, j.property, he, (hbit j).mpr hp⟩⟩
  have hconn {R S : Site dd → Site dd → Prop} (h : ∀ x y, R x y ↔ S x y) :
      Relation.ReflTransGen R a b ↔ Relation.ReflTransGen S a b :=
    ⟨fun hR => hR.mono (fun x y => (h x y).mp) a b,
      fun hS => hS.mono (fun x y => (h x y).mpr) a b⟩
  change (¬ Relation.ReflTransGen (volumeOpen _ none ω p) a b ∧
    Relation.ReflTransGen (volumeOpen _ (some i.val) ω p) a b) ↔
    (¬ Relation.ReflTransGen (bitEdge (volumeConfig F p ω)) a b ∧
    Relation.ReflTransGen (bitEdge (Function.update (volumeConfig F p ω) i true)) a b)
  rw [hconn hbase, hconn hforce]

private def forcedReach (i : Bond) (ω : Label) (r : ℝ) (a b : Site dd) : Prop :=
  Relation.ReflTransGen (fun x y => spreadOpened ω r x y ∨ i.val = s(x, y)) a b

private def coversForcedCluster (r : ℝ) (i : Bond) (a : Site dd) (F : Finset Bond) :
    Set Label :=
  {ω | ∀ (j : Bond) (x y : Site dd), j.val = s(x, y) →
    forcedReach i ω r a x → forcedReach i ω r a y → j ∈ F}

private theorem measurable_coversForcedCluster (r : ℝ) (i : Bond) (a : Site dd)
    (F : Finset Bond) :
    MeasurableSet (coversForcedCluster r i a F) := by
  have hm (x : Site dd) : Measurable (fun ω : Label => forcedReach i ω r a x) :=
    measurable_reachable (fun u v =>
      (measurable_spreadOpened r u v).or measurable_const) a x
  apply Measurable.setOf
  exact Measurable.forall fun j : Bond => Measurable.forall fun x : Site dd =>
    Measurable.forall fun y : Site dd =>
    measurable_const.imp ((hm x).imp ((hm y).imp measurable_const))

private theorem finite_forcedCluster {ω : Label} {r : ℝ}
    (hω : ∀ x, (spreadCluster ω r x).Finite) (i : Bond) (a : Site dd) :
    {x | forcedReach i ω r a x}.Finite := by
  obtain ⟨u, v, huv⟩ := bond_has_endpoints i
  refine ((hω a).union ((hω u).union (hω v))).subset ?_
  intro z hz
  have h := hz.mono (fun x y h => h.imp id (fun he => (Sym2.eq_iff.mp (he.symm.trans huv)))) a z
  rcases reach_add_bond h with h | ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private theorem coversForcedCluster_compl_tendsto {r : ℝ} (hr : Summable (tau r))
    (i : Bond) (a : Site dd) :
    Tendsto (fun F => (P).real ((coversForcedCluster r i a F)ᶜ)) atTop (𝓝 0) := by
  have hmono : Monotone (coversForcedCluster r i a) := by
    intro F G hFG ω hω j x y hj hx hy
    exact hFG (hω j x y hj hx hy)
  have hae : ∀ᵐ ω ∂P, ω ∈ ⋃ F, coversForcedCluster r i a F := by
    filter_upwards [cluster_finite_ae hr] with ω hω
    let C : Set (Site dd) := {x | forcedReach i ω r a x}
    have hC : C.Finite := finite_forcedCluster hω i a
    let S : Set (Sym2 (Site dd)) := (fun z : Site dd × Site dd => s(z.1, z.2)) '' (C ×ˢ C)
    have hS : S.Finite := (hC.prod hC).image _
    have hB := hS.preimage (f := fun j : Bond => j.val) Subtype.val_injective.injOn
    refine mem_iUnion.mpr ⟨hB.toFinset, ?_⟩
    intro j x y hj hx hy
    rw [Set.Finite.mem_toFinset]
    exact ⟨(x, y), ⟨hx, hy⟩, hj.symm⟩
  have hU : P (⋃ F, coversForcedCluster r i a F) = 1 := by
    rw [← measure_univ (μ := P)]
    exact measure_congr (eventuallyEqSet_univ.mpr hae)
  have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU] at ht
  have hreal := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hreal
  simp_rw [measureReal_compl (measurable_coversForcedCluster r i a _), probReal_univ]
  simpa only [measureReal_def, Function.comp_apply, ENNReal.toReal_one, sub_self] using hsub

private theorem pivotal_stable_on_cover {r q : ℝ} (hqr : q ≤ r) {i : Bond}
    {a b : Site dd} {F : Finset Bond} {S : Set Bond} {ω : Label}
    (hω : ω ∈ coversForcedCluster r i a F) :
    ω ∈ closedPivotalEvent ((F : Set Bond) ∩ S) i a b q ↔
      ω ∈ closedPivotalEvent S i a b q := by
  have hcmp (force : Option Bond) (hf : force = none ∨ force = some i) :
      Relation.ReflTransGen (volumeOpen ((F : Set Bond) ∩ S) force ω q) a b ↔
      Relation.ReflTransGen (volumeOpen S force ω q) a b := by
    refine ⟨fun h => h.mono (fun x y ⟨j, hj, he, ho⟩ => ⟨j, hj.2, he, ho⟩) a b, ?_⟩
    have hstep {x y : Site dd} (h : volumeOpen S force ω q x y) :
        spreadOpened ω r x y ∨ i.val = s(x, y) := by
      obtain ⟨j, _, he, ho | hj⟩ := h
      · have hA := he ▸ j.property
        exact Or.inl ⟨hA, by
          rw [spreadWeight_eq_label ω hA, ← (Subtype.ext he : j = ⟨s(x, y), hA⟩)]
          exact ho.trans hqr⟩
      · rcases hf with rfl | rfl
        · exact (Option.some_ne_none _ hj).elim
        · exact Or.inr (Option.some.inj hj ▸ he)
    intro h
    induction h with
    | refl => exact .refl
    | @tail x y hx hy ih =>
      have hax : forcedReach i ω r a x := hx.mono (fun _ _ => hstep) a x
      have hay : forcedReach i ω r a y := hax.tail (hstep hy)
      obtain ⟨j, hj, he, ho⟩ := hy
      exact ih.tail ⟨j, ⟨hω j x y he hax hay, hj⟩, he, ho⟩
  change (¬ _ ∧ _) ↔ (¬ _ ∧ _)
  rw [hcmp none (Or.inl rfl), hcmp (some i) (Or.inr rfl)]

private def pivotalContribution (S : Set Bond) (i : Bond) (a b : Site dd) (q : ℝ) : ℝ :=
  (P).real (closedPivotalEvent S i a b q) / (1 - q)

private theorem pivotalContribution_tendstoUniformlyOn {r : ℝ} (hr1 : r < 1)
    (hr : Summable (tau r)) (S : Set Bond) (i : Bond) (a b : Site dd) :
    TendstoUniformlyOn
      (fun F : Finset Bond => pivotalContribution ((F : Set Bond) ∩ S) i a b)
      (pivotalContribution S i a b) atTop (Ioo 0 r) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [(tendsto_order.1 (coversForcedCluster_compl_tendsto hr i a)).2 _
    (mul_pos hε (sub_pos.mpr hr1))] with F hF q hq
  let C := coversForcedCluster r i a F
  let A := closedPivotalEvent ((F : Set Bond) ∩ S) i a b q
  let B := closedPivotalEvent S i a b q
  have h₁ : A ⊆ B ∪ Cᶜ := by
    intro ω hω
    by_cases h : ω ∈ C
    · exact Or.inl ((pivotal_stable_on_cover hq.2.le h).mp hω)
    · exact Or.inr h
  have h₂ : B ⊆ A ∪ Cᶜ := by
    intro ω hω
    by_cases h : ω ∈ C
    · exact Or.inl ((pivotal_stable_on_cover hq.2.le h).mpr hω)
    · exact Or.inr h
  have hAB : (P).real A ≤ (P).real B + (P).real Cᶜ :=
    (measureReal_mono h₁).trans (measureReal_union_le _ _)
  have hBA : (P).real B ≤ (P).real A + (P).real Cᶜ :=
    (measureReal_mono h₂).trans (measureReal_union_le _ _)
  have hdiff : |(P).real A - (P).real B| ≤ (P).real Cᶜ :=
    abs_le.mpr ⟨by linarith only [hBA], by linarith only [hAB]⟩
  have hq1 := sub_pos.mpr (hq.2.trans hr1)
  change dist ((P).real B / (1 - q)) ((P).real A / (1 - q)) < ε
  rw [dist_comm]
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hq1, div_lt_iff₀ hq1]
  exact (hdiff.trans_lt hF).trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hq.2.le 1) hε.le)

private theorem pivotalContribution_finset (F : Finset Bond) (i : F) (a b : Site dd)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    pivotalContribution (F : Set Bond) i.val a b q =
      pivotalWeight (fun _ => q) (finiteConnectionEvent F a b) i := by
  rw [pivotalContribution, closedPivotalEvent_finset, volumeConfig_prob F ⟨hq.1.le, hq.2.le⟩,
    prob_closedPivotal_eq, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hq.2.ne')]

private theorem pivotalContribution_bound {r : ℝ} (hr : Summable (tau r)) (hr1 : r < 1)
    (u v a b : Site dd) :
    ∃ majorant : Bond → ℝ, Summable majorant ∧
      ∀ (F : Finset Bond) (i : Bond) (q : ℝ), q ∈ Ioo 0 r →
        ‖pivotalContribution ((F : Set Bond) ∩ deletedBondSet u v) i a b q‖ ≤ majorant i := by
  choose x y hxy using (fun i : Bond => bond_has_endpoints i)
  let L := chainTerm (displacementKernel (tau r)) (displacementKernel J) (displacementKernel (tau r)) a b
  let M (i : Bond) := 20 * (L (y i, x i) + L (x i, y i))
  have hτ (z : Site dd) : 0 ≤ tau r z := measureReal_nonneg
  have hL : Summable L := (chain_sum_translates hr J_summable hr hτ J_nonneg hτ a b).1
  have hinj : Function.Injective (fun i => (x i, y i)) := by
    intro i j h
    apply Subtype.ext
    exact (hxy i).trans ((congrArg (fun z : Site dd × Site dd => s(z.1, z.2)) h).trans (hxy j).symm)
  have hswap : Function.Injective (fun i => (y i, x i)) := (Equiv.prodComm _ _).injective.comp hinj
  refine ⟨M, ((hL.comp_injective hswap).add (hL.comp_injective hinj)).mul_left 20, ?_⟩
  intro F i q hq
  have hxyAdj : spreadAdj 1 (x i) (y i) := by
    have h := i.property
    rwa [hxy i] at h
  have hJxy : J (y i - x i) = 1 / 20 := by
    simp only [J, (adj_sub _ _).mp hxyAdj, ite_true]
  have hJyx : J (x i - y i) = 1 / 20 := by
    rw [← neg_sub, J_neg, hJxy]
  have hM : M i = tau r (x i - a) * tau r (b - y i) + tau r (y i - a) * tau r (b - x i) := by
    simp only [M, L, chainTerm, displacementKernel, hJxy, hJyx]
    ring
  let H := F.filter fun j => j.val ≠ s(u, v)
  have hH : (H : Set Bond) = (F : Set Bond) ∩ deletedBondSet u v := by
    ext j
    simp [H, deletedBondSet]
  have h₀ : 0 ≤ pivotalContribution (H : Set Bond) i a b q :=
    div_nonneg measureReal_nonneg (sub_nonneg.mpr (hq.2.trans hr1).le)
  rw [← hH, hM, Real.norm_of_nonneg h₀]
  by_cases hi : i ∈ H
  · have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq.1, hq.2.trans hr1⟩
    rw [pivotalContribution_finset H ⟨i, hi⟩ a b hq']
    refine (finite_pivotalWeight_le H ⟨i, hi⟩ (a := a) (b := b) (hxy i)
      ⟨hq'.1.le, hq'.2.le⟩).trans ?_
    have hbound (z w : Site dd) : finiteConnectivity H z w q ≤ tau r (w - z) :=
      (finiteConnectivity_le_tau H q z w).trans (tau_param_mono hq.2.le _)
    exact add_le_add (mul_le_mul (hbound _ _) (hbound _ _) measureReal_nonneg (hτ _))
      (mul_le_mul (hbound _ _) (hbound _ _) measureReal_nonneg (hτ _))
  · rw [pivotalContribution, closedPivotalEvent_eq_empty hi, measureReal_empty, zero_div]
    exact add_nonneg (mul_nonneg (hτ _) (hτ _)) (mul_nonneg (hτ _) (hτ _))

/-- The infinite-volume Russo sum on the graph with the bond `{u,v}` deleted. -/
def deletedPivotalSum (u v a b : Site dd) (q : ℝ) : ℝ :=
  ∑' i : Bond, pivotalContribution (deletedBondSet u v) i a b q

private theorem finiteDeletedPivotalSum_eq_tsum (u v a b : Site dd) (F : Finset Bond) (q : ℝ) :
    finiteDeletedPivotalSum u v a b F q =
      ∑' i : Bond, pivotalContribution ((F : Set Bond) ∩ deletedBondSet u v) i a b q := by
  let H := F.filter fun j => j.val ≠ s(u, v)
  have hH : (H : Set Bond) = (F : Set Bond) ∩ deletedBondSet u v := by
    ext j
    simp [H, deletedBondSet]
  rw [← hH, tsum_eq_sum (s := H)]
  · unfold finiteDeletedPivotalSum
    change (∑ i : H, (P).real (volumeConfig H q ⁻¹'
      closedPivotal (finiteConnectionEvent H a b) i) / (1 - q)) =
      ∑ i ∈ H, pivotalContribution (H : Set Bond) i a b q
    calc
      _ = ∑ i : H, pivotalContribution (H : Set Bond) i.val a b q := by
        exact Finset.sum_congr rfl fun i _ => by
          rw [pivotalContribution, closedPivotalEvent_finset H i]
      _ = _ := Finset.sum_attach H (fun i => pivotalContribution (H : Set Bond) i a b q)
  · intro i hi
    rw [pivotalContribution, closedPivotalEvent_eq_empty hi, measureReal_empty, zero_div]

/-- [PROVED] The deleted pivotal sums converge uniformly on every parameter interval
`(0,r)` where `r < 1` and the unrestricted susceptibility at `r` is finite. -/
theorem deletedPivotalSum_tendstoUniformlyOn {r : ℝ} (hr1 : r < 1) (hr : Summable (tau r))
    (u v a b : Site dd) :
    TendstoUniformlyOn (finiteDeletedPivotalSum u v a b)
      (deletedPivotalSum u v a b) atTop (Ioo 0 r) := by
  let I := Ioo (0 : ℝ) r
  let S := deletedBondSet u v
  let f (F : Finset Bond) (i : Bond) := pivotalContribution ((F : Set Bond) ∩ S) i a b
  let g (i : Bond) := pivotalContribution S i a b
  obtain ⟨M, hM, hf⟩ := pivotalContribution_bound hr hr1 u v a b
  have hlim (i : Bond) : TendstoUniformlyOn (fun F => f F i) (g i) atTop I :=
    pivotalContribution_tendstoUniformlyOn hr1 hr S i a b
  have hg (i : Bond) (q : ℝ) (hq : q ∈ I) : ‖g i q‖ ≤ M i :=
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp ((hlim i).tendsto_at hq))
      (Eventually.of_forall fun F => hf F i q hq)
  have hF := tendstoUniformlyOn_tsum (f := fun i (z : Finset Bond × ℝ) => f z.1 i z.2)
    (s := (univ : Set (Finset Bond)) ×ˢ I) hM (fun i z hz => hf z.1 i z.2 hz.2)
  have hG := tendstoUniformlyOn_tsum hM hg
  have hs (K : Finset Bond) : TendstoUniformlyOn (fun F q => ∑ i ∈ K, f F i q)
      (fun q => ∑ i ∈ K, g i q) atTop I := by
    induction K using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (tendsto_const_nhds (x := (0 : ℝ))).tendstoUniformlyOn_const I
    | insert i K hi ih =>
      rw [show (fun F q => ∑ j ∈ insert i K, f F j q) =
          (fun F => f F i) + (fun F q => ∑ j ∈ K, f F j q) by
        funext F q
        exact Finset.sum_insert hi,
        show (fun q => ∑ j ∈ insert i K, g j q) = g i + (fun q => ∑ j ∈ K, g j q) by
          funext q
          exact Finset.sum_insert hi]
      exact (hlim i).add ih
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hδ : 0 < ε / 3 := by positivity
  have he := (Metric.tendstoUniformlyOn_iff.mp hF (ε / 3) hδ).and
    (Metric.tendstoUniformlyOn_iff.mp hG (ε / 3) hδ)
  obtain ⟨K, hKF, hKG⟩ := he.exists
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hs K) (ε / 3) hδ] with F hFK q hq
  rw [finiteDeletedPivotalSum_eq_tsum, deletedPivotalSum]
  change dist (∑' i, g i q) (∑' i, f F i q) < ε
  have h₁ := hKF (F, q) ⟨mem_univ _, hq⟩
  have h₂ := hFK q hq
  have h₃ := hKG q hq
  have htri := dist_triangle4 (∑' i, g i q) (∑ i ∈ K, g i q)
    (∑ i ∈ K, f F i q) (∑' i, f F i q)
  rw [dist_comm (∑ i ∈ K, f F i q) (∑' i, f F i q)] at htri
  dsimp only at h₁ h₂ h₃
  linarith only [htri, h₁, h₂, h₃]

/-- [PROVED] Russo's formula on the infinite deleted graph follows at each parameter
with finite unrestricted susceptibility at a strictly larger parameter below one. -/
theorem deletedTau_hasDerivAt_russo {p r : ℝ} (hp : p ∈ Ioo (0 : ℝ) r)
    (hr1 : r < 1) (hr : Summable (tau r)) (u v a b : Site dd) :
    HasDerivAt (fun q => deletedTau q u v a b) (deletedPivotalSum u v a b p) p :=
  deletedTau_hasDerivAt_of_pivotal_limit u v a b isOpen_Ioo
    (fun _ hq => ⟨hq.1, hq.2.trans hr1⟩)
    (deletedPivotalSum_tendstoUniformlyOn hr1 hr u v a b).tendstoLocallyUniformlyOn hp

end PivotalExhaustion

section LatticeResolvent

private theorem product_assoc_of_summable {A H K : LatticeMatrix} {a b : Site dd}
    (h : Summable (fun z : Site dd × Site dd => |A a z.1 * H z.1 z.2 * K z.2 b|)) :
    matrixMul (matrixMul A H) K a b = matrixMul A (matrixMul H K) a b := by
  let f (z : Site dd × Site dd) := A a z.1 * H z.1 z.2 * K z.2 b
  have hf : Summable f := h.of_abs
  have hrow (x : Site dd) : Summable (fun y => f (x, y)) :=
    hf.comp_injective (i := fun y => (x, y)) (fun _ _ hxy => congrArg Prod.snd hxy)
  have hf' : Summable (fun z => f (Equiv.prodComm _ _ z)) :=
    (Equiv.prodComm _ _).summable_iff.mpr hf
  have hcol (y : Site dd) : Summable (fun x => f (x, y)) :=
    hf.comp_injective (i := fun x => (x, y)) (fun _ _ hxy => congrArg Prod.fst hxy)
  calc
    matrixMul (matrixMul A H) K a b = ∑' y, ∑' x, f (x, y) := by
      simp only [matrixMul, f, tsum_mul_right]
    _ = ∑' z : Site dd × Site dd, f z := by
      rw [← (Equiv.prodComm _ _).tsum_eq f]
      exact (hf'.tsum_prod' hcol).symm
    _ = matrixMul A (matrixMul H K) a b := by
      rw [hf.tsum_prod' hrow]
      simp only [matrixMul, f, mul_assoc, tsum_mul_left]

private theorem green_pair_summable (a b : Site dd) :
    Summable (fun x => G (x - a) * G (b - x)) := by
  have h := cpowG_summable_term 0 (by decide) (b - a)
  simp only [zero_add, cpow_one] at h
  apply (Equiv.addLeft a).summable_iff.mp
  change Summable (fun x => G (a + x - a) * G (b - (a + x)))
  simp only [add_sub_cancel_left, sub_add_eq_sub_sub]
  simpa only [mul_comm] using h

private theorem green_pair_with_step_summable (a b : Site dd) :
    Summable (fun z : Site dd × Site dd => G (z.1 - a) * J (z.2 - z.1) * G (b - z.2)) := by
  have h₀ (x : Site dd) : 0 ≤ G x := tsum_nonneg fun n => (Jpow_bounds n x).1
  have hr (x : Site dd) : Summable (fun y => J (y - x) * G (b - y)) := by
    apply summable_of_ne_finset_zero (s := (unitSteps dd).image (x + ·))
    intro y hy
    have hn : ¬ spreadAdj 1 0 (y - x) := fun h =>
      hy (Finset.mem_image.mpr ⟨y - x, mem_unitSteps.mpr h, by abel⟩)
    simp only [J, hn, ite_false, zero_mul]
  refine (summable_prod_of_nonneg
    (f := fun z : Site dd × Site dd => G (z.1 - a) * J (z.2 - z.1) * G (b - z.2))
    (fun z => mul_nonneg (mul_nonneg (h₀ _) (J_nonneg _)) (h₀ _))).mpr ⟨?_, ?_⟩
  · intro x
    simpa only [mul_assoc] using (hr x).mul_left (G (x - a))
  · simp_rw [mul_assoc, tsum_mul_left, conv_term_shift]
    have hb (x : Site dd) : conv J G (b - x) ≤ G (b - x) := by
      rw [conv_comm, conv]
      simp_rw [mul_comm _ (J _)]
      rw [J_support_sum (fun y => G (b - x - y))]
      have h := green_equation (b - x)
      have hδ : 0 ≤ originMass (b - x) := by unfold originMass; split <;> norm_num
      simp only [adjacency] at h
      linarith only [h, hδ]
    exact .of_nonneg_of_le (fun _ => mul_nonneg (h₀ _) (conv_nonneg J_nonneg h₀ _))
      (fun x => mul_le_mul_of_nonneg_left (hb x) (h₀ _)) (green_pair_summable a b)

private theorem green_pair_with_id_summable (a b : Site dd) :
    Summable (fun z : Site dd × Site dd => G (z.1 - a) * matrixId z.1 z.2 * G (b - z.2)) := by
  have h₀ (x : Site dd) : 0 ≤ G x := tsum_nonneg fun n => (Jpow_bounds n x).1
  have hI (x y : Site dd) : 0 ≤ matrixId x y := by unfold matrixId; split <;> norm_num
  refine (summable_prod_of_nonneg
    (f := fun z : Site dd × Site dd => G (z.1 - a) * matrixId z.1 z.2 * G (b - z.2))
    (fun z => mul_nonneg (mul_nonneg (h₀ _) (hI _ _)) (h₀ _))).mpr ⟨?_, ?_⟩
  · intro x
    apply summable_of_ne_finset_zero (s := {x})
    intro y hy
    simp only [matrixId, show x ≠ y by simpa [eq_comm] using hy, ite_false, mul_zero, zero_mul]
  · simp_rw [mul_assoc, tsum_mul_left]
    have hrow (x : Site dd) : (∑' y, matrixId x y * G (b - y)) = G (b - x) :=
      latticeId_left (fun y z => G (z - y)) x b
    simpa only [hrow] using green_pair_summable a b

private theorem correction_columns {u v : Site dd} (x y : Site dd) (hu : y ≠ u) (hv : y ≠ v) :
    punctureCorrection walkQ u v x y = 0 := by
  have hn : ¬ (x = y ∧ (x = u ∨ x = v)) := fun ⟨h, hx⟩ => hx.elim (hu ∘ (h.symm.trans ·))
    (hv ∘ (h.symm.trans ·))
  have he : s(x, y) ≠ s(u, v) := fun h => (Sym2.eq_iff.mp h).elim
    (fun hp => hv hp.2) (fun hp => hu hp.2)
  simp only [punctureCorrection, hn, he, ite_false]

private theorem matrixMul_correction_left {u v : Site dd} (huv : u ≠ v) (A : LatticeMatrix)
    (a b : Site dd) :
    matrixMul (punctureCorrection walkQ u v) A a b =
      punctureAction walkQ u v (fun x => A x b) a := by
  rw [matrixMul, tsum_eq_sum (s := {u, v})]
  · simp [Finset.sum_insert, huv, punctureAction]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp only [correction_columns a x hx.1 hx.2, zero_mul]

/-- [PROVED] The deleted kernel satisfies the finite-rank resolvent identity
`B_e = B - B C_e B_e` on lattice entries. Absolute summability of the product
through the full finite-range inverse justifies its reassociation. -/
theorem punctured_resolvent_identity {u v : Site dd} (huv : spreadAdj 1 u v) :
    let K := puncturedWalkKernel u v walkQ
    K = fullWalkKernel - matrixMul fullWalkKernel (matrixMul (punctureCorrection walkQ u v) K) := by
  dsimp only
  let K := puncturedWalkKernel u v walkQ
  let H := fullWalkInverse walkQ
  let C := punctureCorrection walkQ u v
  let B := fullWalkKernel
  have hn : u ≠ v := (spreadGraph dd 1).ne_of_adj huv
  have hα : 0 < alpha := by norm_num [alpha]
  have hα' : alpha ≤ 1 := by norm_num [alpha]
  have h₀ (x : Site dd) : 0 ≤ G x := tsum_nonneg fun n => (Jpow_bounds n x).1
  have hB (x y : Site dd) : 0 ≤ B x y := mul_nonneg hα.le (h₀ _)
  have hBl (x y : Site dd) : B x y ≤ G (y - x) := mul_le_of_le_one_left (h₀ _) hα'
  have hK (x y : Site dd) : 0 ≤ K x y := (puncturedWalkKernel_le_full u v x y).2.1
  have hKl (x y : Site dd) : K x y ≤ G (y - x) :=
    (puncturedWalkKernel_le_full u v x y).2.2.trans (hBl x y)
  have hHl (x y : Site dd) : |H x y| ≤ 2 * (matrixId x y + J (y - x)) := by
    change |fullWalkInverse (1 / 19) x y| ≤ _
    rw [fullWalkInverse_apply, abs_div, abs_of_pos hα]
    have hI : 0 ≤ matrixId x y := by unfold matrixId; split <;> norm_num
    have h := abs_sub (matrixId x y) (J (y - x))
    rw [abs_of_nonneg hI, abs_of_nonneg (J_nonneg _)] at h
    apply (div_le_iff₀ hα).mpr
    nlinarith only [h, show alpha = (18 / 19 : ℝ) by rfl, add_nonneg hI (J_nonneg (y - x))]
  have hsum (a b : Site dd) : Summable (fun z : Site dd × Site dd => |B a z.1 * H z.1 z.2 * K z.2 b|) := by
    refine .of_nonneg_of_le (fun _ => abs_nonneg _) ?_
      (((green_pair_with_id_summable a b).add (green_pair_with_step_summable a b)).mul_left 2)
    intro z
    rw [abs_mul, abs_mul, abs_of_nonneg (hB _ _), abs_of_nonneg (hK _ _)]
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul (hBl a z.1) (hHl z.1 z.2) (abs_nonneg _) (h₀ _)) (hK z.2 b)
    have hk := mul_le_mul_of_nonneg_left (hKl z.2 b)
      (mul_nonneg (h₀ (z.1 - a)) ((abs_nonneg _).trans (hHl z.1 z.2)))
    exact (hb.trans hk).trans_eq (by ring)
  have hHC (x b : Site dd) : matrixMul H K x b = matrixId x b - matrixMul C K x b := by
    have hHsum : Summable (fun z => H x z * K z b) := by
      apply summable_of_ne_finset_zero (s := insert x ((unitSteps dd).image (x + ·)))
      intro z hz
      have hxz : x ≠ z := fun he => hz (he ▸ Finset.mem_insert_self _ _)
      have hJ : ¬ spreadAdj 1 0 (z - x) := fun he =>
        hz (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z - x, mem_unitSteps.mpr he, by abel⟩))
      change fullWalkInverse (1 / 19) x z * K z b = 0
      simp only [fullWalkInverse_apply, matrixId, hxz, J, hJ, ite_false, sub_zero, zero_div, zero_mul]
    have hCsum : Summable (fun z => C x z * K z b) :=
      summable_of_ne_finset_zero (s := {u, v}) fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp only [C, correction_columns x z hz.1 hz.2, zero_mul]
    have he := congrFun (congrFun (puncturedWalk_inverse_proved huv).1 x) b
    change (∑' z, (H x z + C x z) * K z b) = matrixId x b at he
    simp_rw [add_mul] at he
    rw [hHsum.tsum_add hCsum] at he
    exact eq_sub_of_add_eq he
  have hBHC (a b : Site dd) :
      matrixMul B (matrixMul H K) a b = B a b - matrixMul B (matrixMul C K) a b := by
    have hId : Summable (fun x => B a x * matrixId x b) :=
      summable_of_ne_finset_zero (s := {b}) fun x hx => by
        simp only [matrixId, show x ≠ b by simpa using hx, ite_false, mul_zero]
    have hCorr : Summable (fun x => B a x * matrixMul C K x b) :=
      summable_of_ne_finset_zero (s := {u, v}) fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [show matrixMul C K x b = punctureAction (1 / 19) u v (fun z => K z b) x from
          matrixMul_correction_left hn K x b, punctureAction_values hn]
        simp only [endpointEmbed, LinearMap.coe_mk, AddHom.coe_mk, hx.1, hx.2, ite_false, mul_zero]
    unfold matrixMul at ⊢
    change (∑' x, B a x * matrixMul H K x b) = B a b - ∑' x, B a x * matrixMul C K x b
    simp_rw [hHC, mul_sub]
    rw [hId.tsum_sub hCorr]
    exact congrArg (fun t => t - ∑' x, B a x * matrixMul C K x b) (latticeId_right B a b)
  funext a b
  change K a b = B a b - matrixMul B (matrixMul C K) a b
  have hBH : matrixMul B H = matrixId := fullWalk_inverse_proved.1
  calc
    K a b = matrixMul (matrixMul B H) K a b := by rw [hBH, latticeId_left]
    _ = matrixMul B (matrixMul H K) a b := product_assoc_of_summable (hsum a b)
    _ = _ := hBHC a b

private theorem punctured_diagonal_reflection (u v : Site dd) (q : ℝ) :
    puncturedWalkKernel u v q u u = puncturedWalkKernel u v q v v := by
  let r (x : Site dd) := u + v - x
  have hr : Function.Involutive r := fun x => sub_sub_cancel _ _
  have hu : r u = v := by dsimp [r]; abel
  have hv : r v = u := by dsimp [r]; abel
  have hadj {a b : Site dd} (h : spreadAdj 1 a b) : spreadAdj 1 (r a) (r b) := by
    rw [adj_sub] at h ⊢
    rw [show r b - r a = -(b - a) by dsimp [r]; abel]
    exact unitStep_neg h
  have hdel {a b : Site dd} (h : s(a, b) ≠ s(u, v)) : s(r a, r b) ≠ s(u, v) := by
    intro he
    apply h
    have hh := congrArg (Sym2.map r) he
    change s(r (r a), r (r b)) = s(r u, r v) at hh
    rw [hr a, hr b, hu, hv, show s(v, u) = s(u, v) from Sym2.eq_swap] at hh
    exact hh
  have hm (n : ℕ) {a b : Site dd} :
      MapsTo (fun (w : Fin (n + 1) → Site dd) i => r (w i))
        (puncturedWalks u v a b n) (puncturedWalks u v (r a) (r b) n) := by
    rintro w ⟨hstart, hend, hstep, hnb⟩
    exact ⟨congrArg r hstart, congrArg r hend,
      fun i => ⟨hadj (hstep i).1, hdel (hstep i).2⟩,
      fun i j k hij hjk he => hnb i j k hij hjk (hr.injective he)⟩
  unfold puncturedWalkKernel
  apply tsum_congr
  intro n
  have hon : Set.BijOn (fun (w : Fin (n + 1) → Site dd) i => r (w i))
      (puncturedWalks u v u u n) (puncturedWalks u v v v n) := by
    refine ⟨by simpa only [hu] using hm n (a := u) (b := u), ?_, ?_⟩
    · intro w _ w' _ h
      funext i
      exact hr.injective (congrFun h i)
    · intro w hw
      exact ⟨fun i => r (w i), by simpa only [hv] using hm n hw, funext fun i => hr (w i)⟩
  rw [hon.ncard_eq]

private theorem punctured_resolvent_entries {u v : Site dd} (huv : spreadAdj 1 u v)
    (a b : Site dd) :
    let K := puncturedWalkKernel u v walkQ
    let B := fullWalkKernel
    K a b = B a b -
      (B a u * ((-K u b + 19 * K v b) / 360) + B a v * ((19 * K u b - K v b) / 360)) := by
  dsimp only
  let K := puncturedWalkKernel u v walkQ
  let B := fullWalkKernel
  let C := punctureCorrection walkQ u v
  have h := congrFun (congrFun (punctured_resolvent_identity huv) a) b
  change K a b = B a b - matrixMul B (matrixMul C K) a b at h
  change K a b = B a b -
    (B a u * ((-K u b + 19 * K v b) / 360) + B a v * ((19 * K u b - K v b) / 360))
  rw [h]
  have hn : u ≠ v := (spreadGraph dd 1).ne_of_adj huv
  have hC (z) :
      matrixMul C K z b = (endpointEmbed u v ![(-K u b + 19 * K v b) / 360,
        (19 * K u b - K v b) / 360]) z := by
    rw [show matrixMul C K z b = punctureAction (1 / 19) u v (fun x => K x b) z from
      matrixMul_correction_left hn K z b, punctureAction_values hn]
  rw [matrixMul, tsum_eq_sum (s := {u, v})]
  · simp only [Finset.sum_insert, hn, Finset.mem_singleton, not_false_eq_true,
      Finset.sum_singleton, hC, endpointEmbed, LinearMap.coe_mk, AddHom.coe_mk, eq_self,
      Ne.symm hn, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one]
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    simp only [hC, endpointEmbed, LinearMap.coe_mk, AddHom.coe_mk, hz.1, hz.2, ite_false, mul_zero]

/-- [PROVED] The deleted resolvent maps each endpoint parity vector to its full
resolvent image divided by the corresponding scalar denominator. -/
theorem punctured_resolvent_parity_column {u v : Site dd} (huv : spreadAdj 1 u v) {σ : ℝ}
    (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    let K := puncturedWalkKernel u v walkQ
    let B := fullWalkKernel
    let c := σ * walkQ / (1 + σ * walkQ)
    let h := 1 + c * parityForm B σ u v
    h ≠ 0 ∧ ∀ x, K x u + σ * K x v = (B x u + σ * B x v) / h := by
  dsimp only
  let K := puncturedWalkKernel u v walkQ
  let B := fullWalkKernel
  let c := σ * walkQ / (1 + σ * walkQ)
  let f (x : Site dd) := B x u + σ * B x v
  let g (x : Site dd) := K x u + σ * K x v
  have hBd : B u u = B v v := by simp only [B, fullWalkKernel, sub_self]
  have hBs : B v u = B u v := by
    have hneg (z : Site dd) : G (-z) = G z := G_invariant (AddEquiv.neg _) J_neg z
    simp only [B, fullWalkKernel, ← neg_sub v u, hneg]
  have hKd : K u u = K v v := punctured_diagonal_reflection _ _ _
  have hKs : K v u = K u v := puncturedWalkKernel_symm _ _ _ _ _
  have hf : parityForm B σ u v = f u := by
    change parityForm B σ u v = B u u + σ * B u v
    rw [parityForm, ← hBd, hBs]
    ring
  let h := 1 + c * f u
  have he (x : Site dd) : g x = f x - c * f x * g u := by
    have hu : K x u = B x u -
      (B x u * ((-K u u + 19 * K v u) / 360) + B x v * ((19 * K u u - K v u) / 360)) :=
      punctured_resolvent_entries huv x u
    have hv : K x v = B x v -
      (B x u * ((-K u v + 19 * K v v) / 360) + B x v * ((19 * K u v - K v v) / 360)) :=
      punctured_resolvent_entries huv x v
    simp only [mem_insert_iff, mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl
    all_goals
      dsimp only [f, g, c]
      simp only [hKd, hKs] at hu hv ⊢
      norm_num [walkQ]
      first | linear_combination hu - hv | linear_combination hu + hv
  have h0 : h ≠ 0 := by
    have he' : h * g u = f u := by dsimp only [h]; linear_combination he u
    intro hz
    rw [hz, zero_mul] at he'
    simp only [h, ← he', mul_zero, add_zero, one_ne_zero] at hz
  rw [hf]
  refine ⟨h0, fun x => (eq_div_iff h0).mpr ?_⟩
  change g x * h = f x
  dsimp only [h]
  linear_combination (1 + c * f u) * he x - c * f x * he u

private def parityColumn (A : LatticeMatrix) (u v : Site dd) (σ : ℝ) (x : Site dd) : ℝ :=
  A x u + σ * A x v

private theorem pair_path_sum (A : LatticeMatrix) (u v : Site dd) (σ ρ : ℝ)
    (hs : ∀ a b, Summable (fun x => A a x * A x b))
    (hA : ∀ a b, A a b = A b a) :
    (∑' x, parityColumn A u v σ x * parityColumn A u v ρ x) =
      matrixPow A 2 u u + ρ * matrixPow A 2 u v + σ * matrixPow A 2 v u +
        σ * ρ * matrixPow A 2 v v := by
  have hpt (x : Site dd) : parityColumn A u v σ x * parityColumn A u v ρ x =
      A u x * A x u + ρ * (A u x * A x v) + σ * (A v x * A x u) + (σ * ρ) * (A v x * A x v) := by
    rw [parityColumn, parityColumn, hA u x, hA v x]
    ring
  simp_rw [hpt]
  rw [((hs u u).add ((hs u v).mul_left ρ) |>.add ((hs v u).mul_left σ)).tsum_add
      ((hs v v).mul_left (σ * ρ)), ((hs u u).add ((hs u v).mul_left ρ)).tsum_add
      ((hs v u).mul_left σ), (hs u u).tsum_add ((hs u v).mul_left ρ)]
  have h₁ : matrixPow A 1 = A := funext fun a => funext fun b => latticeId_left A a b
  have h₂ (a b : Site dd) : matrixPow A 2 a b = ∑' x, A a x * A x b := by
    change matrixMul (matrixPow A 1) A a b = _
    rw [h₁]
    rfl
  simp only [tsum_mul_left, h₂]

private theorem green_chain_summable (a b : Site dd) :
    Summable (chainTerm (displacementKernel G) (displacementKernel G) (displacementKernel G) a b) := by
  have h₀ (x : Site dd) : 0 ≤ G x := tsum_nonneg fun n => (Jpow_bounds n x).1
  refine (summable_prod_of_nonneg (chainTerm_nonneg (fun _ _ => h₀ _) (fun _ _ => h₀ _)
    (fun _ _ => h₀ _) a b)).mpr ⟨?_, ?_⟩
  · intro x
    exact (green_pair_summable a x).mul_right (G (b - x))
  · simp only [chainTerm, tsum_mul_right, conv_term_shift]
    have hs := cpowG_summable_term 1 (by decide) (b - a)
    have he : cpow G 2 = conv G G := by rw [cpow, cpow_one]
    rw [he] at hs
    apply (Equiv.addLeft a).summable_iff.mp
    change Summable (fun x => conv G G (a + x - a) * G (b - (a + x)))
    simp only [add_sub_cancel_left, sub_add_eq_sub_sub]
    have hr := (⟨fun x => b - a - x, fun x => b - a - x,
      fun x => sub_sub_cancel _ _, fun x => sub_sub_cancel _ _⟩ : Site dd ≃ Site dd).summable_iff.mpr hs
    change Summable (fun x => conv G G (b - a - (b - a - x)) * G (b - a - x)) at hr
    simpa only [sub_sub_cancel] using hr

private theorem matrix_cube_eq_chain_green (A : LatticeMatrix)
    (h₀ : ∀ a b, 0 ≤ A a b) (hle : ∀ a b, A a b ≤ G (b - a)) (a b : Site dd) :
    Summable (chainTerm A A A a b) ∧ matrixPow A 3 a b = ∑' z, chainTerm A A A a b z := by
  have hs : Summable (chainTerm A A A a b) :=
    .of_nonneg_of_le (chainTerm_nonneg h₀ h₀ h₀ a b) (chainTerm_le hle hle hle h₀ h₀ h₀ a b)
      (green_chain_summable a b)
  have h₁ : matrixPow A 1 = A := funext fun x => funext fun y => latticeId_left A x y
  have hr (z : Site dd) : Summable (fun y => chainTerm A A A a b (z, y)) :=
    hs.comp_injective (i := fun y => (z, y)) (fun _ _ e => congrArg Prod.snd e)
  refine ⟨hs, ?_⟩
  change matrixMul (matrixMul (matrixPow A 1) A) A a b = _
  rw [h₁, hs.tsum_prod' hr]
  simp only [matrixMul, chainTerm, tsum_mul_right]

private theorem cube_path_sum (A : LatticeMatrix) (u v : Site dd) (σ : ℝ) (hσ : σ ^ 2 = 1)
    (hA : ∀ a b, A a b = A b a) (h₀ : ∀ a b, 0 ≤ A a b) (hle : ∀ a b, A a b ≤ G (b - a)) :
    Summable (fun z : Site dd × Site dd => parityColumn A u v σ z.2 * A z.2 z.1 * parityColumn A u v σ z.1) ∧
      (∑' z : Site dd × Site dd, parityColumn A u v σ z.2 * A z.2 z.1 * parityColumn A u v σ z.1) =
        2 * parityForm (matrixPow A 3) σ u v := by
  let hs (a b) := (matrix_cube_eq_chain_green A h₀ hle a b).1
  let hpow (a b) := (matrix_cube_eq_chain_green A h₀ hle a b).2
  have hpt (z : Site dd × Site dd) :
      parityColumn A u v σ z.2 * A z.2 z.1 * parityColumn A u v σ z.1 =
        chainTerm A A A u u z + σ * chainTerm A A A u v z +
          σ * chainTerm A A A v u z + chainTerm A A A v v z := by
    rw [parityColumn, parityColumn, ← hA u z.2, ← hA v z.2]
    unfold chainTerm
    linear_combination A v z.2 * A z.2 z.1 * A z.1 v * hσ
  simp_rw [hpt]
  have h₁ := hs u u
  have h₂ := (hs u v).mul_left σ
  have h₃ := (hs v u).mul_left σ
  have h₄ := hs v v
  refine ⟨((h₁.add h₂).add h₃).add h₄, ?_⟩
  rw [((h₁.add h₂).add h₃).tsum_add h₄, (h₁.add h₂).tsum_add h₃, h₁.tsum_add h₂,
    tsum_mul_left, tsum_mul_left, ← hpow, ← hpow, ← hpow, ← hpow]
  unfold parityForm
  ring

private theorem parity_pair_abs_summable (A : LatticeMatrix) (u v : Site dd) (σ ρ : ℝ)
    (h₀ : ∀ a b, 0 ≤ A a b) (hs : ∀ a b, Summable (fun x => A x a * A x b)) :
    Summable (fun x => ‖parityColumn A u v σ x * parityColumn A u v ρ x‖) := by
  have ha := ((hs u u).add ((hs u v).mul_left |ρ|)).add
    ((((hs v u).mul_left |σ|)).add ((hs v v).mul_left (|σ| * |ρ|)))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ha
  intro x
  have hb (s : ℝ) : |parityColumn A u v s x| ≤ A x u + |s| * A x v := by
    simpa only [parityColumn, abs_mul, abs_of_nonneg (h₀ x u), abs_of_nonneg (h₀ x v)] using
      abs_add_le (A x u) (s * A x v)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hb σ) (hb ρ) (abs_nonneg _)
    (add_nonneg (h₀ x u) (mul_nonneg (abs_nonneg _) (h₀ x v)))).trans_eq (by ring)

private theorem cube_coefficients (E F₂ F₃ c h : ℝ)
    (he : 2 * E = (2 * F₃ - (c / h * (2 * F₂) ^ 2) / 2) / h ^ 2) :
    E = F₃ / h ^ 2 - c * F₂ ^ 2 / h ^ 3 := by
  have hE := (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr ((mul_comm E 2).trans he)
  rw [hE]
  simp only [div_eq_mul_inv]
  ring

/-- [PROVED] The deleted cube in an endpoint parity sector is the full cube
divided by the squared denominator, with the rank-one term involving the square
of the full second moment. -/
theorem punctured_resolvent_parity_cube {u v : Site dd} (huv : spreadAdj 1 u v) {σ : ℝ}
    (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    let c := σ * walkQ / (1 + σ * walkQ)
    let F n := parityForm (matrixPow fullWalkKernel n) σ u v
    let h := 1 + c * F 1
    parityForm (matrixPow (puncturedWalkKernel u v walkQ) 3) σ u v =
      F 3 / h ^ 2 - c * F 2 ^ 2 / h ^ 3 := by
  dsimp only
  let B := fullWalkKernel
  let K := puncturedWalkKernel u v walkQ
  let f (ρ : ℝ) := parityColumn B u v ρ
  let g (ρ : ℝ) := parityColumn K u v ρ
  let c (ρ : ℝ) := ρ * walkQ / (1 + ρ * walkQ)
  let h (ρ : ℝ) := 1 + c ρ * parityForm B ρ u v
  let F (ρ : ℝ) (n : ℕ) := parityForm (matrixPow B n) ρ u v
  have h₁ : matrixPow B 1 = B := funext fun x => funext fun y => latticeId_left B x y
  have hB (x y : Site dd) : 0 ≤ B x y := by
    exact mul_nonneg (by norm_num [alpha]) (tsum_nonneg fun n => (Jpow_bounds n _).1)
  have hG (x : Site dd) : 0 ≤ G x := tsum_nonneg fun n => (Jpow_bounds n x).1
  have hBl (x y : Site dd) : B x y ≤ G (y - x) := mul_le_of_le_one_left (hG _) (by norm_num [alpha])
  have hK (x y : Site dd) : 0 ≤ K x y := (puncturedWalkKernel_le_full u v x y).2.1
  have hKl (x y : Site dd) : K x y ≤ G (y - x) :=
    (puncturedWalkKernel_le_full u v x y).2.2.trans (hBl x y)
  have hBs (x y : Site dd) : B x y = B y x := by
    have hneg (z : Site dd) : G (-z) = G z := G_invariant (AddEquiv.neg _) J_neg z
    simp only [B, fullWalkKernel, ← neg_sub x y, hneg]
  have hKs (x y : Site dd) : K x y = K y x := puncturedWalkKernel_symm _ _ _ _ _
  have hmem {ρ : ℝ} (hρ : ρ ∈ ({-1, 1} : Set ℝ)) : h ρ ≠ 0 ∧ ∀ x, g ρ x = f ρ x / h ρ :=
    punctured_resolvent_parity_column huv hρ
  obtain ⟨h0, hg⟩ := hmem hσ
  obtain ⟨h0p, hgp⟩ := hmem (show 1 ∈ ({-1, 1} : Set ℝ) by simp)
  obtain ⟨h0m, hgm⟩ := hmem (show -1 ∈ ({-1, 1} : Set ℝ) by simp)
  have hs : σ ^ 2 = 1 := by
    rcases (show σ = -1 ∨ σ = 1 by simpa using hσ) with rfl | rfl <;> norm_num
  have hp (a b : Site dd) : Summable (fun x => B a x * B x b) :=
    .of_nonneg_of_le (fun _ => mul_nonneg (hB _ _) (hB _ _))
      (fun x => mul_le_mul (hBl a x) (hBl x b) (hB _ _) (hG _)) (green_pair_summable a b)
  have hneg2 (x : Site dd) : cpow G 2 (-x) = cpow G 2 x :=
    cpow_invariant (AddEquiv.neg _) (G_invariant (AddEquiv.neg _) J_neg) 2 x
  have hpair (ρ : ℝ) :
      (∑' x, f σ x * f ρ x) =
        (1 + σ * ρ) * matrixPow B 2 u u + (σ + ρ) * matrixPow B 2 u v := by
    rw [pair_path_sum B u v σ ρ hp hBs]
    simp only [B, fullWalk_power, sub_self, ← neg_sub v u, hneg2]
    ring
  have hpairA (ρ : ℝ) : Summable (fun x => ‖f σ x * f ρ x‖) :=
    parity_pair_abs_summable B u v σ ρ hB (fun a b => by simp_rw [hBs _ a]; exact hp a b)
  have hterms (x y : Site dd) : K x y = B x y -
      (c 1 * f 1 x * g 1 y + c (-1) * f (-1) x * g (-1) y) / 2 := by
    have hxy : K x y = B x y -
        (B x u * ((-K u y + 19 * K v y) / 360) + B x v * ((19 * K u y - K v y) / 360)) :=
      punctured_resolvent_entries huv x y
    rw [hxy]
    norm_num [f, g, parityColumn, c, walkQ, hKs y u, hKs y v]
    ring
  obtain ⟨hcsB, hcubeB⟩ := cube_path_sum B u v σ hs hBs hB hBl
  obtain ⟨_, hcubeK⟩ := cube_path_sum K u v σ hs hKs hK hKl
  let L (ρ : ℝ) (z : Site dd × Site dd) := (f σ z.2 * f ρ z.2) * (f σ z.1 * f ρ z.1)
  have hL (ρ : ℝ) : Summable (L ρ) :=
    (summable_mul_of_summable_norm (hpairA ρ) (hpairA ρ)).congr (fun z => mul_comm _ _)
  have hLsum (ρ : ℝ) : (∑' z, L ρ z) = (∑' x, f σ x * f ρ x) ^ 2 := by
    rw [pow_two, tsum_mul_tsum_of_summable_norm (hpairA ρ) (hpairA ρ)]
    exact tsum_congr fun z => mul_comm _ _
  have h1 (z : Site dd × Site dd) : g σ z.2 * K z.2 z.1 * g σ z.1 =
      (f σ z.2 * B z.2 z.1 * f σ z.1 - ((c 1 / h 1) * L 1 z + (c (-1) / h (-1)) * L (-1) z) / 2) /
        h σ ^ 2 := by
    rw [hg, hg, hterms, hgp, hgm]
    dsimp only [L]
    field_simp
  rw [h₁]
  change parityForm (matrixPow K 3) σ u v = F σ 3 / h σ ^ 2 - c σ * F σ 2 ^ 2 / h σ ^ 3
  have hEq : 2 * parityForm (matrixPow K 3) σ u v =
      (2 * F σ 3 - ((c 1 / h 1) * (∑' z, L 1 z) + (c (-1) / h (-1)) * (∑' z, L (-1) z)) / 2) /
        h σ ^ 2 := by
    change (∑' z : Site dd × Site dd, g σ z.2 * K z.2 z.1 * g σ z.1) = _ at hcubeK
    rw [← hcubeK]
    simp_rw [h1, div_eq_mul_inv]
    rw [tsum_mul_right]
    have hL1 := (hL 1).mul_left (c 1 * (h 1)⁻¹)
    have hLm := (hL (-1)).mul_left (c (-1) * (h (-1))⁻¹)
    rw [hcsB.tsum_sub ((hL1.add hLm).mul_right (2 : ℝ)⁻¹),
      tsum_mul_right, hL1.tsum_add hLm, tsum_mul_left, tsum_mul_left, hcubeB]
  have he : ∀ ρ ∈ ({-1, 1} : Set ℝ),
      (∑' x, f ρ x * f ρ x) = 2 * F ρ 2 := by
    intro ρ hρ
    have hsρ : ρ ^ 2 = 1 := by
      rcases (show ρ = -1 ∨ ρ = 1 by simpa using hρ) with rfl | rfl <;> norm_num
    rw [pair_path_sum B u v ρ ρ hp hBs]
    dsimp only [F, parityForm]
    linear_combination matrixPow B 2 v v * hsρ
  have hoff : (∑' x, f 1 x * f (-1) x) = 0 := by
    have hh := pair_path_sum B u v 1 (-1) hp hBs
    rw [show (∑' x, f 1 x * f (-1) x) = _ from hh]
    simp only [B, fullWalk_power, sub_self, ← neg_sub v u, hneg2]
    ring
  rw [hLsum, hLsum] at hEq
  rcases (show σ = -1 ∨ σ = 1 by simpa using hσ) with rfl | rfl
  · have hoff' : (∑' x, f (-1) x * f 1 x) = 0 := by simpa only [mul_comm] using hoff
    rw [hoff', he (-1) (by simp)] at hEq
    apply cube_coefficients
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add] using hEq
  · rw [hoff, he 1 (by simp)] at hEq
    apply cube_coefficients
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using hEq

/-- [PROVED] The punctured-resolvent statement in Section 3, including the two
inverses, the parity cube and its recovery of the off-diagonal entry. -/
theorem claim11_proved : claim11 := by
  intro u v huv
  dsimp only
  have hinv := puncturedWalk_inverse_proved huv
  refine ⟨fullWalk_inverse_proved, hinv.symm, ?_, ?_⟩
  · intro σ hσ
    exact ⟨fun _ h₁ h₃ => fullWalk_parity_power huv σ h₁ h₃, punctured_resolvent_parity_cube huv hσ⟩
  · apply parityForm_offDiagonal
    let K := puncturedWalkKernel u v walkQ
    have h₀ (x y : Site dd) : 0 ≤ K x y := (puncturedWalkKernel_le_full u v x y).2.1
    have hle (x y : Site dd) : K x y ≤ G (y - x) :=
      (puncturedWalkKernel_le_full u v x y).2.2.trans
        (mul_le_of_le_one_left (tsum_nonneg fun n => (Jpow_bounds n _).1) (by norm_num [alpha]))
    change matrixPow K 3 u v = matrixPow K 3 v u
    rw [(matrix_cube_eq_chain_green K h₀ hle u v).2, (matrix_cube_eq_chain_green K h₀ hle v u).2,
      ← (Equiv.prodComm _ _).tsum_eq (chainTerm K K K v u)]
    apply tsum_congr
    intro z
    have hK (x y : Site dd) : K x y = K y x := puncturedWalkKernel_symm _ _ _ _ _
    change K u z.2 * K z.2 z.1 * K z.1 v = K v z.1 * K z.1 z.2 * K z.2 u
    rw [hK v z.1, hK z.1 z.2, hK z.2 u]
    ring

end LatticeResolvent

/-- [PROVED] Continuity of susceptibility in `claim07`, together with the subcritical
starting point, implies summability throughout the interval to the right of `pTwo`. -/
theorem summable_tau_of_claim07 (h07 : claim07) {p : ℝ} (hp : p ∈ Ico pTwo pc) :
    Summable (tau p) := by
  have hp0 : 0 < pTwo := by norm_num [pTwo]
  have hc : ContinuousOn chi (Icc pTwo p) := fun q hq =>
    (h07 0 eOne eOne_adj q ⟨hp0.trans_le hq.1, hq.2.trans_lt hp.2⟩).1.continuousAt.continuousWithinAt
  by_contra hn
  have hz : chi p = 0 := tsum_eq_zero_of_not_summable hn
  have hstart := chi_one_le pTwo_subcritical_proved.1
  obtain ⟨q, _, hq⟩ := intermediate_value_Icc' hp.1 hc
    (show (1 / 2 : ℝ) ∈ Icc (chi p) (chi pTwo) from ⟨by linarith, by linarith⟩)
  have hs : Summable (tau q) := by
    by_contra ht
    have : chi q = 0 := tsum_eq_zero_of_not_summable ht
    linarith
  linarith [chi_one_le hs]

/-- [PROVED] The three exact test-point comparisons, with the return-integral ceiling
supplied by the numerical certificate. -/
theorem exitLengthTests_of_certificate (cert : NumericCertificate) {Γ₂ δ : ℝ}
    (htest : (Γ₂, δ) ∈ ({(5 / 4, 787 / 100000), (13 / 10, 79 / 10000),
      (7 / 5, 793 / 100000)} : Set (ℝ × ℝ))) :
    pTwo + δ / 20 < 54 / 1000 ∧
    100 / 15359 < ((1054 / 1000)⁻¹ ^ 2 - 63 / 1000) * δ -
      (3 / 2) * (alpha * Γ₂) ^ 4 * returnIntegral * δ ^ 2 :=
  exitLengthTests_proved cert.edge_int htest

private theorem increment_le_of_hasDerivAt {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, ∃ d ≤ C, HasDerivAt f d t) :
    f b ≤ f a + C * (b - a) := by
  have hd (t) (ht : t ∈ Icc a b) :
      ∃ d ≤ 0, HasDerivAt (fun x => f x - C * x) d t := by
    obtain ⟨d, hle, hder⟩ := hf t ht
    have hC : HasDerivAt (fun x => C * x) C t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul C
    exact ⟨d - C, sub_nonpos.mpr hle, hder.sub hC⟩
  have hm : AntitoneOn (fun x => f x - C * x) (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht => let ⟨_, _, h⟩ := hd t ht; h.continuousAt.continuousWithinAt)
      (fun t ht => let ⟨_, _, h⟩ := hd t (interior_subset ht); h.differentiableAt.differentiableWithinAt)
      (fun t ht => let ⟨_, hle, h⟩ := hd t (interior_subset ht); h.deriv.symm ▸ hle)
  have := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp at this
  linarith

section Sharpness

open private cubeBonds labelInfo labelInfo_union measurableSet_labelInfo spreadLaw_real_inter
  markEvent markEvent_info markEvent_real from MSF.Highdim.ProofForestLower
open private uniformConfig uniformConfig_probability measurable_uniformConfig configEdge configEdge_mono
  reachesExterior reachesExterior_mono measurable_reachesExterior escapeEvent escapeEvent_upper
  unreachedSlice measurable_unreachedSlice unreachedSlice_stable unreached_partition unreachedSlice_disjoint
  cutIndex cutIndex_injective from MSF.Highdim.ProofWeakEscape
open private connectedIn edgesBetween from MSF.Highdim.StatementsA
open private finite_referenceExits from MSF.Highdim.ProofReferenceExits
open private clusterLabels from MSF.Highdim.ProofSoftFarHit
open private last_departure from MSF.Highdim.ProofLocal
open private incidentEdge from MSF.Highdim.ProofPropPoint

attribute [local instance] MSF.Highdim.weakEscapeIncidentFintype

local notation "Bond" => SpreadBond dd 1
local notation "Label" => SpreadWgt dd 1
local notation "P" => spreadLaw dd 1
local notation "Sites" => Site dd

private def insideEvent (W : Set Sites) (p : ℝ) (a b : Sites) : Set Label :=
  {ω | connectedIn W (spreadOpened ω p) a b}

private theorem insideEvent_measurable (W : Set Sites) (p : ℝ) (a b : Sites) :
    MeasurableSet (insideEvent W p a b) :=
  (measurable_const.and (measurable_const.and (measurable_reachable
    (fun x y => measurable_const.and (measurable_const.and (measurable_spreadOpened p x y))) a b))).setOf

private theorem insideEvent_info (W : Set Sites) (p : ℝ) (a b : Sites) :
    MeasurableSet[labelInfo (cubeBonds 1 W)] (insideEvent W p a b) := by
  refine measurableSet_labelInfo (insideEvent_measurable W p a b) ?_
  rintro ω η hEq ⟨ha, hb, h⟩
  refine ⟨ha, hb, h.mono ?_ a b⟩
  rintro x y ⟨hx, hy, hxy, ho⟩
  have he : (⟨s(x, y), hxy⟩ : Bond) ∈ cubeBonds 1 W := by
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx
    · exact hy
  exact ⟨hx, hy, hxy, by rwa [spreadWeight_eq_label η hxy, ← hEq he, ← spreadWeight_eq_label ω hxy]⟩

private abbrev Cut (W : Finset Sites) :=
  edgesBetween 1 (W : Set Sites) (W : Set Sites)ᶜ

private def cutMass (W : Finset Sites) (p : ℝ) : ℝ :=
  ∑' e : Cut W, (P).real (insideEvent W p 0 e.val.1)

private theorem cutMass_mono (W : Finset Sites) : Monotone (cutMass W) := by
  let cutFintype : Fintype (Cut W) := (finite_referenceExits 1 W).fintype
  intro p q hpq
  simp only [cutMass, tsum_fintype]
  refine Finset.sum_le_sum fun e _ => measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨ha, hb, h⟩
  exact ⟨ha, hb, h.mono (fun _ _ ⟨hx, hy, hxy, ho⟩ => ⟨hx, hy, hxy, ho.trans hpq⟩) _ _⟩

private def armEvent (D : Finset Sites) (p : ℝ) : Set Label :=
  {ω | reachesExterior D (spreadOpened ω p) 0}

private def armProb (D : Finset Sites) (p : ℝ) : ℝ := (P).real (armEvent D p)

private theorem configEdge_homogeneous {D : Finset Sites} (p : ℝ) (ω : Label) {x y : Sites}
    (hx : x ∈ D) :
    configEdge (uniformConfig (fun _ : IncidentBond 1 D => p) ω) x y ↔
      spreadOpened ω p x y := by
  constructor
  · rintro ⟨i, hi, hbit⟩
    have hxy : spreadAdj 1 x y := by
      have h := i.val.property
      rwa [hi] at h
    refine ⟨hxy, ?_⟩
    rw [spreadWeight_eq_label ω hxy, ← (Subtype.ext hi : i.val = ⟨s(x,y), hxy⟩)]
    exact of_decide_eq_true hbit
  · rintro ⟨hxy, h⟩
    exact ⟨incidentEdge hx hxy, rfl, decide_eq_true (by rwa [spreadWeight_eq_label ω hxy] at h)⟩

private theorem armEvent_eq (D : Finset Sites) (p : ℝ) :
    armEvent D p = uniformConfig (fun _ : IncidentBond 1 D => p) ⁻¹' escapeEvent 1 D {0} := by
  ext ω
  change reachesExterior D (spreadOpened ω p) 0 ↔
    ∃ x ∈ ({0} : Finset Sites), reachesExterior D (configEdge (uniformConfig _ ω)) x
  simp only [Finset.mem_singleton, exists_eq_left]
  exact ⟨reachesExterior_mono (fun _ _ hx => (configEdge_homogeneous p ω hx).mpr),
    reachesExterior_mono (fun _ _ hx => (configEdge_homogeneous p ω hx).mp)⟩

private theorem armProb_mono (D : Finset Sites) : Monotone (armProb D) := by
  intro p q hpq
  exact measureReal_mono (fun _ h => reachesExterior_mono (fun _ _ _ h' =>
    ⟨h'.1, h'.2.trans hpq⟩) h)

private theorem homogeneousSlice_info {D W : Finset Sites} (hWD : W ⊆ D) (p : ℝ) :
    MeasurableSet[labelInfo (cubeBonds 1 (W : Set Sites))ᶜ]
      (unreachedSlice D (fun ω : Label => spreadOpened ω p) W) := by
  refine measurableSet_labelInfo (measurable_unreachedSlice (measurable_spreadOpened p)) ?_
  intro ω η hEq hω
  apply unreachedSlice_stable hWD hω
  intro x y hout
  refine and_congr_right fun hxy => ?_
  have he : (⟨s(x, y), hxy⟩ : Bond) ∉ cubeBonds 1 (W : Set Sites) := by
    intro h
    exact hout.elim (fun hn => hn (h x (Sym2.mem_mk_left ..)))
      (fun hn => hn (h y (Sym2.mem_mk_right ..)))
  rw [spreadWeight_eq_label ω hxy, spreadWeight_eq_label η hxy, hEq he]

private theorem insideEvent_pivotal {D W : Finset Sites} (hWD : W ⊆ D) (h0 : (0 : Sites) ∈ W)
    (p : ℝ) (e : Cut W) {ω : Label}
    (hω : ω ∈ unreachedSlice D (fun η : Label => spreadOpened η p) W)
    (hConn : ω ∈ insideEvent (W : Set Sites) p 0 e.val.1) :
    uniformConfig (fun _ : IncidentBond 1 D => p) ω ∈
      closedPivotal (escapeEvent 1 D {0}) (cutIndex hWD e) := by
  let σ := uniformConfig (fun _ : IncidentBond 1 D => p) ω
  let i := cutIndex hWD e
  let σ' := Function.update σ i true
  have hσ : σ ≤ σ' := by
    intro j
    by_cases hj : j = i
    · simp [σ', hj]
    · simp [σ', Function.update_of_ne hj]
  refine ⟨fun h => ((hω 0).mpr (show ω ∈ armEvent D p by rwa [armEvent_eq])) h0, ?_⟩
  have hPrefix : Relation.ReflTransGen (fun x y => x ∈ D ∧ configEdge σ' x y) 0 e.val.1 :=
    hConn.2.2.mono (fun _ _ ⟨hx, _, hxy⟩ =>
      ⟨hWD hx, configEdge_mono hσ ((configEdge_homogeneous p ω (hWD hx)).mpr hxy)⟩) _ _
  have hBond : configEdge σ' e.val.1 e.val.2 := ⟨i, rfl, Function.update_self i true σ⟩
  obtain ⟨z, hz, hSuffix⟩ := reachesExterior_mono
    (fun _ _ hx he => configEdge_mono hσ ((configEdge_homogeneous p ω hx).mpr he))
    ((hω e.val.2).mp e.property.2.1)
  exact ⟨0, Finset.mem_singleton_self _, z, hz,
    (hPrefix.tail ⟨hWD e.property.1, hBond⟩).trans hSuffix⟩

private theorem arm_derivative_ge {D : Finset Sites} (h0 : (0 : Sites) ∈ D) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hMass : ∀ W : Finset Sites, (0 : Sites) ∈ W → W ⊆ D → 1 ≤ cutMass W p) :
    ∃ d : ℝ, 1 - armProb D p ≤ d ∧ HasDerivAt (armProb D) d p := by
  let U : Finset Sites := {0}
  let A := escapeEvent 1 D U
  let σ (q : ℝ) := uniformConfig (fun _ : IncidentBond 1 D => q)
  let E (i : IncidentBond 1 D) := σ p ⁻¹' closedPivotal A i
  let d := ∑ i : IncidentBond 1 D, (P).real (E i) / (1 - p)
  have hder := hasDerivAt_configProb (escapeEvent_upper (R := 1) (D := D) (U := U))
    (p := fun q _ => q) (r := fun _ => 1) (s := p) (fun _ => hasDerivAt_id' p)
  have hEq : (fun q => configProb (fun _ : IncidentBond 1 D => q) A) =ᶠ[𝓝 p] armProb D := by
    filter_upwards [Icc_mem_nhds hp.1 hp.2] with q hq
    rw [armProb, armEvent_eq, uniformConfig_probability _ (fun _ => hq)]
  refine ⟨d, ?_, (hder.congr_of_eventuallyEq hEq.symm).congr_deriv ?_⟩
  · let S := D.powerset.filter (U ⊆ ·)
    let F (W : Finset Sites) := unreachedSlice D (fun ω : Label => spreadOpened ω p) W
    have hF (W : Finset Sites) : MeasurableSet (F W) :=
      measurable_unreachedSlice (measurable_spreadOpened p)
    have hSS (W : Finset Sites) (hW : W ∈ S) :
        (P).real (F W) ≤ ∑ i : IncidentBond 1 D, (P).real (F W ∩ E i) := by
      obtain ⟨hWD, hUW⟩ := Finset.mem_filter.mp hW
      have hWD := Finset.mem_powerset.mp hWD
      have h0W := hUW (Finset.mem_singleton_self 0)
      let cutFintype : Fintype (Cut W) := (finite_referenceExits 1 W).fintype
      have hm := mul_le_mul_of_nonneg_right (hMass W h0W hWD) (show 0 ≤ (P).real (F W) from measureReal_nonneg)
      rw [one_mul, cutMass, tsum_fintype, Finset.sum_mul] at hm
      refine hm.trans (Finset.sum_le_sum_of_injOn (cutIndex hWD)
        (cutIndex_injective hWD).injOn (fun _ _ => Finset.mem_univ _) ?_ ?_)
      · intro e _
        rw [mul_comm, ← spreadLaw_real_inter disjoint_compl_left
          (homogeneousSlice_info hWD p) (insideEvent_info W p 0 e.val.1)]
        exact measureReal_mono fun ω hω => ⟨hω.1, insideEvent_pivotal hWD h0W p e hω.1 hω.2⟩
      · exact fun _ _ _ => measureReal_nonneg
    have hFsum : ∑ W ∈ S, (P).real (F W) = 1 - armProb D p := by
      have hUD : U ⊆ D := fun x hx => (Finset.mem_singleton.mp hx).symm ▸ h0
      have hA : MeasurableSet (armEvent D p) :=
        (measurable_reachesExterior (measurable_spreadOpened p) 0).setOf
      rw [← measureReal_biUnion_finset (unreachedSlice_disjoint S) (fun W _ => hF W),
        unreached_partition hUD, ← probReal_univ (μ := P), armProb,
        ← measureReal_compl hA]
      congr 1
      ext ω
      simp [U, armEvent]
    have hE (i : IncidentBond 1 D) : ∑ W ∈ S, (P).real (F W ∩ E i) ≤ (P).real (E i) := by
      rw [← measureReal_biUnion_finset
        (fun W hW V hV hne => (unreachedSlice_disjoint S hW hV hne).mono inter_subset_left inter_subset_left)
        (fun W _ => (hF W).inter ((measurable_uniformConfig _)
          (closedPivotal A i).toFinite.measurableSet))]
      exact measureReal_mono (iUnion_subset fun _ => iUnion_subset fun _ => inter_subset_right)
    rw [← hFsum]
    calc
      _ ≤ ∑ W ∈ S, ∑ i : IncidentBond 1 D, (P).real (F W ∩ E i) := Finset.sum_le_sum hSS
      _ = ∑ i : IncidentBond 1 D, ∑ W ∈ S, (P).real (F W ∩ E i) := Finset.sum_comm
      _ ≤ ∑ i : IncidentBond 1 D, (P).real (E i) := Finset.sum_le_sum fun i _ => hE i
      _ ≤ d := Finset.sum_le_sum fun i _ =>
        (le_div_iff₀ (sub_pos.mpr hp.2)).mpr
          (mul_le_of_le_one_right measureReal_nonneg (sub_le_self _ hp.1.le))
  · simp only [one_mul, d, E, σ]
    exact Finset.sum_congr rfl fun i _ => by
      rw [uniformConfig_probability _ (fun _ => ⟨hp.1.le, hp.2.le⟩), prob_closedPivotal_eq,
        mul_div_cancel_left₀ _ (sub_ne_zero.mpr hp.2.ne')]

private theorem reachesExterior_iff {D : Finset Sites} {edge : Sites → Sites → Prop} {a : Sites} :
    reachesExterior D edge a ↔ ∃ z ∉ D, Relation.ReflTransGen edge a z := by
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz, h.mono (fun _ _ => And.right) a z⟩
  · rintro ⟨z, hz, h⟩
    have hpath {y : Sites} (hy : Relation.ReflTransGen edge a y) :
        reachesExterior D edge a ∨ Relation.ReflTransGen (fun x z => x ∈ D ∧ edge x z) a y := by
      induction hy with
      | refl => exact Or.inr .refl
      | @tail x y _ hs ih =>
        rcases ih with h | h
        · exact Or.inl h
        · by_cases hx : x ∈ D
          · exact Or.inr (h.tail ⟨hx, hs⟩)
          · exact Or.inl ⟨x, hx, h⟩
    rcases hpath h with h | h
    · exact h
    · exact ⟨z, hz, h⟩

private theorem armProb_tendsto_zero {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) pc) :
    Tendsto (fun D => armProb D q) atTop (𝓝 0) := by
  have hmono : Antitone (fun D => armEvent D q) := by
    intro D D' hD ω hω
    obtain ⟨z, hz, h⟩ := reachesExterior_iff.mp hω
    exact reachesExterior_iff.mpr ⟨z, fun hz' => hz (hD hz'), h⟩
  have hInter : (⋂ D, armEvent D q) = {ω | (spreadCluster ω q (0 : Sites)).Infinite} := by
    ext ω
    rw [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h hfin
      obtain ⟨z, hz, hz'⟩ := reachesExterior_iff.mp (h hfin.toFinset)
      exact hz (hfin.mem_toFinset.mpr hz')
    · intro h D
      obtain ⟨z, hz, hz'⟩ := h.exists_notMem_finset D
      exact reachesExterior_iff.mpr ⟨z, hz', hz⟩
  have hzero : (P) {ω | (spreadCluster ω q (0 : Sites)).Infinite} = 0 := by
    by_contra hn
    have hq1 : q ≤ 1 := hq.2.le.trans (spreadPc dd 1).property.2
    have h := sInf_le (s := {p : unitInterval | 0 < (P) {ω |
        (spreadCluster ω (p : ℝ) (0 : Sites)).Infinite}})
      (a := ⟨q, hq.1.le, hq1⟩) (bot_lt_iff_ne_bot.mpr hn)
    exact hq.2.not_ge h
  have hmeas (D : Finset Sites) : MeasurableSet (armEvent D q) :=
    (measurable_reachesExterior (measurable_spreadOpened q) 0).setOf
  have h := tendsto_measure_iInter_atTop (μ := P) (fun D => (hmeas D).nullMeasurableSet) hmono
    ⟨∅, measure_ne_top _ _⟩
  rw [hInter, hzero] at h
  simpa only [armProb, measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

private theorem exists_small_cut {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) :
    ∃ W : Finset Sites, (0 : Sites) ∈ W ∧ p * cutMass W p < 1 := by
  by_contra! hCut
  let q := (p + pc) / 2
  have hpq : p < q := by dsimp [q]; linarith [hp.2]
  have hq : q ∈ Ioo (0 : ℝ) pc := ⟨hp.1.trans hpq, by dsimp [q]; linarith [hp.2]⟩
  have hq1 : q < 1 := hq.2.trans_le (spreadPc dd 1).property.2
  have hsmall : ∀ᶠ D in atTop, armProb D q < min (1 / 2) ((q - p) / 2) :=
    (tendsto_order.1 (armProb_tendsto_zero hq)).2 _ (lt_min (by norm_num) (by linarith))
  obtain ⟨D, hD, hsmall⟩ := ((eventually_ge_atTop ({0} : Finset Sites)).and hsmall).exists
  have h0 : (0 : Sites) ∈ D := hD (Finset.mem_singleton_self _)
  have ht (t : ℝ) (ht : t ∈ Icc p q) : ∃ d ≤ -(1 / 2), HasDerivAt (fun s => -armProb D s) d t := by
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans_le ht.1, ht.2.trans_lt hq1⟩
    have hM (W : Finset Sites) (hW : (0 : Sites) ∈ W) (_ : W ⊆ D) : 1 ≤ cutMass W t := by
      have hc : 0 ≤ cutMass W p := tsum_nonneg fun _ => measureReal_nonneg
      have hp1 : p ≤ 1 := (hpq.trans hq1).le
      exact (hCut W hW).trans ((mul_le_of_le_one_left hc hp1).trans (cutMass_mono W ht.1))
    obtain ⟨d, hle, hder⟩ := arm_derivative_ge h0 ht' hM
    have hb := (armProb_mono D ht.2).trans_lt (hsmall.trans_le (min_le_left _ _))
    exact ⟨-d, by linarith only [hle, hb], hder.neg⟩
  have hb := increment_le_of_hasDerivAt hpq.le ht
  have h₀ : 0 ≤ armProb D p := measureReal_nonneg
  have hδ := hsmall.trans_le (min_le_right _ _)
  linarith only [hb, h₀, hδ]

private def insideCluster (W : Finset Sites) (p : ℝ) (ω : Label) : Set Sites :=
  {x | ω ∈ insideEvent (W : Set Sites) p 0 x}

private def insideClusterSlice (W C : Finset Sites) (p : ℝ) : Set Label :=
  {ω | insideCluster W p ω = (C : Set Sites)}

private theorem insideClusterSlice_measurable (W C : Finset Sites) (p : ℝ) :
    MeasurableSet (insideClusterSlice W C p) := by
  have h (x : Sites) : Measurable (fun ω : Label => x ∈ insideCluster W p ω) :=
    (insideEvent_measurable W p 0 x).mem
  simp only [insideClusterSlice, Set.ext_iff]
  exact (Measurable.forall fun x => (h x).iff measurable_const).setOf

private theorem insideClusterSlice_info (W C : Finset Sites) (p : ℝ) :
    MeasurableSet[labelInfo (clusterLabels 1 W C)] (insideClusterSlice W C p) := by
  refine measurableSet_labelInfo (insideClusterSlice_measurable W C p) ?_
  intro ω η hEq hω
  change insideCluster W p ω = (C : Set Sites) at hω
  let step (ξ : Label) (x y : Sites) := x ∈ W ∧ y ∈ W ∧ spreadOpened ξ p x y
  have hs {x y : Sites} (hxC : x ∈ C) (hx : x ∈ W) (hy : y ∈ W) :
      spreadOpened ω p x y ↔ spreadOpened η p x y := by
    refine and_congr_right fun hxy => ?_
    have he : (⟨s(x, y), hxy⟩ : Bond) ∈ clusterLabels 1 W C := by
      refine ⟨?_, x, Sym2.mem_mk_left x y, hxC⟩
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hx
      · exact hy
    rw [spreadWeight_eq_label ω hxy, spreadWeight_eq_label η hxy, hEq he]
  have hF {x : Sites} (h0 : (0 : Sites) ∈ W) (h : Relation.ReflTransGen (step ω) 0 x) :
      Relation.ReflTransGen (step η) 0 x := by
    induction h with
    | refl => exact .refl
    | @tail x y hpath hxy ih =>
      have hx : x ∈ insideCluster W p ω := ⟨h0, hxy.1, hpath⟩
      have hxC : x ∈ (C : Set Sites) := hω ▸ hx
      exact ih.tail ⟨hxy.1, hxy.2.1, (hs hxC hxy.1 hxy.2.1).mp hxy.2.2⟩
  have hB {x : Sites} (h0 : (0 : Sites) ∈ W) (h : Relation.ReflTransGen (step η) 0 x) :
      Relation.ReflTransGen (step ω) 0 x := by
    induction h with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      have hx : x ∈ insideCluster W p ω := ⟨h0, hxy.1, ih⟩
      have hxC : x ∈ (C : Set Sites) := hω ▸ hx
      exact ih.tail ⟨hxy.1, hxy.2.1, (hs hxC hxy.1 hxy.2.1).mpr hxy.2.2⟩
  change insideCluster W p η = (C : Set Sites)
  rw [← (show insideCluster W p ω = (C : Set Sites) from hω)]
  exact Set.ext fun _ => ⟨fun ⟨h0, hx, h⟩ => ⟨h0, hx, hB h0 h⟩,
    fun ⟨h0, hx, h⟩ => ⟨h0, hx, hF h0 h⟩⟩

private theorem homogeneousExit_slice_le {W C : Finset Sites} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {x y z : Sites} (hx : x ∈ C) (hy : y ∉ W) (hxy : spreadAdj 1 x y) :
    (P).real (insideClusterSlice W C p ∩
      ({ω | spreadOpened ω p x y} ∩ insideEvent (C : Set Sites)ᶜ p y z)) ≤
      (P).real (insideClusterSlice W C p) * p * tau p (z - y) := by
  let e : Bond := ⟨s(x, y), hxy⟩
  let V := markEvent ({e} : Finset Bond) ⟨p, hp⟩
  let E := clusterLabels 1 W C
  let F := cubeBonds 1 (C : Set Sites)ᶜ
  let B := insideEvent (C : Set Sites)ᶜ p y z
  have hOpen : {ω | spreadOpened ω p x y} = V := by
    ext ω
    simp [V, markEvent, spreadOpened, hxy, spreadWeight_eq_label ω hxy, e]
    rfl
  have hEF : Disjoint E F := Set.disjoint_left.mpr fun _ he hf => by
    obtain ⟨a, hae, haC⟩ := he.2
    exact (hf a hae) haC
  have heE : e ∉ E := fun he => hy (he.1 y (Sym2.mem_mk_right x y))
  have heF : e ∉ F := fun he => (he x (Sym2.mem_mk_left x y)) hx
  have hV : MeasurableSet[labelInfo ({e} : Set Bond)] V := by
    rw [← Finset.coe_singleton]
    exact markEvent_info {e} ⟨p, hp⟩
  have hB : MeasurableSet[labelInfo F] B := insideEvent_info _ _ _ _
  have hVB : MeasurableSet[labelInfo ({e} ∪ F)] (V ∩ B) := by
    rw [labelInfo_union]
    exact ((le_sup_left : labelInfo ({e} : Set Bond) ≤ _) _ hV).inter
      ((le_sup_right : labelInfo F ≤ _) _ hB)
  have hProb : (P).real V = p := by
    change (P).real (markEvent {e} ⟨p, hp⟩) = p
    rw [markEvent_real]
    simp
  have hDis : Disjoint E ({e} ∪ F) := disjoint_union_right.mpr
    ⟨Set.disjoint_singleton_right.mpr heE, hEF⟩
  rw [hOpen, spreadLaw_real_inter hDis (insideClusterSlice_info W C p) hVB,
    spreadLaw_real_inter (Set.disjoint_singleton_left.mpr heF) hV hB, hProb, ← mul_assoc,
    ← connection_eq_tau]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun _ h => h.2.2.mono
    (fun _ _ h' => h'.2.2) y z)) (mul_nonneg measureReal_nonneg hp.1)

private theorem homogeneous_first_exit {W : Finset Sites} (h0 : (0 : Sites) ∈ W) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) {z : Sites} (hz : z ∉ W) :
    tau p z ≤ ∑' e : Cut W, (P).real (insideEvent W p 0 e.val.1) * p * tau p (z - e.val.2) := by
  let cutFintype : Fintype (Cut W) := (finite_referenceExits 1 W).fintype
  let slices (e : Cut W) := W.powerset.filter fun C => e.val.1 ∈ C
  let crossing (e : Cut W) (C : Finset Sites) := insideClusterSlice W C p ∩
    ({ω | spreadOpened ω p e.val.1 e.val.2} ∩ insideEvent (C : Set Sites)ᶜ p e.val.2 z)
  let B (e : Cut W) := ⋃ C ∈ slices e, crossing e C
  have hCover : {ω | z ∈ spreadCluster ω p (0 : Sites)} ⊆ ⋃ e : Cut W, B e := by
    intro ω hω
    let K := insideCluster W p ω
    have hK : K ⊆ (W : Set Sites) := fun _ h => h.2.1
    have h0K : (0 : Sites) ∈ K := ⟨h0, h0, .refl⟩
    have hzK : z ∉ K := fun h => hz (hK h)
    obtain ⟨x, hx, y, hy, hxy, hs⟩ := last_departure (Q := univ) (S := K)
      (hω.mono (fun u v he => ⟨mem_univ _, mem_univ _, he⟩) _ _) h0K ⟨mem_univ _, hzK⟩
    have hyW : y ∉ W := fun hyW => hy.2 ⟨h0, hyW, hx.1.2.2.tail ⟨hK hx.1, hyW, hxy⟩⟩
    let e : Cut W := ⟨(x, y), hK hx.1, hyW, hxy.1⟩
    let C := W.filter (· ∈ K)
    have hC : (C : Set Sites) = K := Set.ext fun w => Finset.mem_filter.trans
      ⟨And.right, fun h => ⟨hK h, h⟩⟩
    have hxC : x ∈ (C : Set Sites) := hC.symm ▸ hx.1
    have hSlice : C ∈ slices e := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hxC⟩
    refine mem_iUnion.mpr ⟨e, mem_iUnion₂.mpr ⟨C, hSlice, hC.symm, hxy, ?_⟩⟩
    change connectedIn (C : Set Sites)ᶜ (spreadOpened ω p) y z
    rw [hC]
    exact ⟨hy.2, hzK, hs.mono (fun _ _ he => ⟨he.1.2, he.2.1.2, he.2.2⟩) _ _⟩
  rw [tsum_fintype]
  refine (measureReal_mono hCover).trans ((measureReal_iUnion_fintype_le B).trans ?_)
  refine Finset.sum_le_sum fun e _ => ?_
  have hMass : ∑ C ∈ slices e, (P).real (insideClusterSlice W C p) ≤
      (P).real (insideEvent W p 0 e.val.1) := by
    have hDis : (↑(slices e) : Set (Finset Sites)).PairwiseDisjoint
        (fun C => insideClusterSlice W C p) := by
      intro C _ D _ hne
      refine Set.disjoint_left.mpr fun ω hC hD => hne (Finset.coe_injective ?_)
      exact (show insideCluster W p ω = (C : Set Sites) from hC).symm.trans hD
    rw [← measureReal_biUnion_finset hDis (fun C _ => insideClusterSlice_measurable W C p)]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    obtain ⟨C, hC, hSlice⟩ := mem_iUnion₂.mp hω
    change e.val.1 ∈ insideCluster W p ω
    rw [show insideCluster W p ω = (C : Set Sites) from hSlice]
    exact (Finset.mem_filter.mp hC).2
  calc
    (P).real (B e) ≤ ∑ C ∈ slices e, (P).real (crossing e C) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ C ∈ slices e, (P).real (insideClusterSlice W C p) * p * tau p (z - e.val.2) :=
      Finset.sum_le_sum fun C hC => homogeneousExit_slice_le hp (Finset.mem_filter.mp hC).2
        e.property.2.1 e.property.2.2
    _ = (∑ C ∈ slices e, (P).real (insideClusterSlice W C p)) * p * tau p (z - e.val.2) := by
      simp only [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMass hp.1) measureReal_nonneg

private theorem summable_of_small_cut {W : Finset Sites} (h0 : (0 : Sites) ∈ W) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hm : p * cutMass W p < 1) : Summable (tau p) := by
  let cutFintype : Fintype (Cut W) := (finite_referenceExits 1 W).fintype
  let w (e : Cut W) := (P).real (insideEvent W p 0 e.val.1) * p
  let mass : ℝ := ∑ e, w e
  have hw (e : Cut W) : 0 ≤ w e := mul_nonneg measureReal_nonneg hp.1
  have hmass₀ : 0 ≤ mass := Finset.sum_nonneg fun e _ => hw e
  have hmass₁ : mass < 1 := by
    rw [show mass = p * cutMass W p by
      simp only [mass, w, cutMass, tsum_fintype, ← Finset.sum_mul, mul_comm p]]
    exact hm
  let g (x : Sites) : ℝ := if x ∈ W then 1 else 0
  let T (f : Sites → ℝ) (x : Sites) := ∑ e : Cut W, w e * f (x - e.val.2)
  have hτ (x : Sites) : 0 ≤ tau p x := measureReal_nonneg
  have hτ₁ (x : Sites) : tau p x ≤ 1 := measureReal_le_one
  have hrec (x : Sites) : tau p x ≤ g x + T (tau p) x := by
    by_cases hx : x ∈ W
    · have h : 0 ≤ T (tau p) x := Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (hτ _)
      simp only [g, hx, ite_true]
      linarith only [h, hτ₁ x]
    · simpa only [g, hx, ite_false, zero_add, T, w, tsum_fintype] using
        homogeneous_first_exit h0 hp hx
  let b : ℕ → Sites → ℝ := Nat.rec (fun _ => 0) (fun _ f x => g x + T f x)
  have hb (n : ℕ) (x : Sites) : b (n + 1) x = g x + T (b n) x := rfl
  have hgb : Summable g := summable_of_ne_finset_zero (s := W) fun x hx => by simp [g, hx]
  have hgt : (∑' x, g x) = W.card := by
    rw [tsum_eq_sum (s := W)]
    · simp [g]
    · intro x hx
      simp [g, hx]
  have hT (f : Sites → ℝ) (hs : Summable f) : Summable (T f) ∧
      (∑' x, T f x) = mass * (∑' x, f x) := by
    have h (e : Cut W) : Summable (fun x => w e * f (x - e.val.2)) :=
      ((Equiv.subRight e.val.2).summable_iff.mpr hs).mul_left _
    refine ⟨summable_sum (s := Finset.univ) (fun e _ => h e), ?_⟩
    change (∑' x : Sites, ∑ e : Cut W, w e * f (x - e.val.2)) =
      (∑ e : Cut W, w e) * (∑' x, f x)
    rw [Summable.tsum_finsetSum (fun e _ => h e), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [tsum_mul_left]
    exact congrArg (w e * ·) ((Equiv.subRight e.val.2).tsum_eq f)
  let lim : ℝ := W.card / (1 - mass)
  have hlim₀ : 0 ≤ lim := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hmass₁.le)
  have hlim : (W.card : ℝ) + mass * lim = lim := by
    have h := (eq_div_iff (sub_ne_zero.mpr hmass₁.ne')).mp (rfl : lim = W.card / (1 - mass))
    linarith only [h]
  have hsum (n : ℕ) : Summable (b n) ∧ (∑' x, b n x) ≤ lim := by
    induction n with
    | zero => exact ⟨summable_zero, by simpa [b] using hlim₀⟩
    | succ n ih =>
      obtain ⟨hs, he⟩ := hT (b n) ih.1
      refine ⟨hgb.add hs, ?_⟩
      simp only [hb, hgb.tsum_add hs, hgt, he]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih.2 hmass₀)).trans_eq hlim
  have hbound (n : ℕ) (x : Sites) : tau p x ≤ b n x + mass ^ n := by
    induction n generalizing x with
    | zero => simpa [b] using hτ₁ x
    | succ n ih =>
      calc
        _ ≤ g x + T (tau p) x := hrec x
        _ ≤ g x + ∑ e : Cut W, w e * (b n (x - e.val.2) + mass ^ n) :=
          add_le_add le_rfl (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ih _) (hw e))
        _ = _ := by
          simp only [hb, T, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, pow_succ, mass]
          ring
  have hb₀ (n : ℕ) (x : Sites) : 0 ≤ b n x := by
    induction n generalizing x with
    | zero => exact le_rfl
    | succ n ih =>
      rw [hb]
      apply add_nonneg
      · simp only [g]
        split <;> norm_num
      · exact Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (ih _)
  refine summable_of_sum_le hτ (c := lim) fun K => ?_
  have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (show |mass| < 1 by
    rwa [abs_of_nonneg hmass₀])
  have ht : Tendsto (fun n : ℕ => lim + K.card * mass ^ n) atTop (𝓝 lim) := by
    simpa only [mul_zero, add_zero] using (hpow.const_mul (K.card : ℝ)).const_add lim
  apply ge_of_tendsto ht
  apply Eventually.of_forall
  intro n
  calc
    _ ≤ ∑ x ∈ K, (b n x + mass ^ n) := Finset.sum_le_sum fun x _ => hbound n x
    _ = (∑ x ∈ K, b n x) + K.card * mass ^ n := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add (((hsum n).1.sum_le_tsum K (fun x _ => hb₀ n x)).trans (hsum n).2) le_rfl

/-- [PROVED] The susceptibility is finite throughout the subcritical regime.
This is the finite-cut argument of Duminil-Copin–Tassion, arXiv:1502.03051v1,
Theorem 1.1 and Lemma 2.1, specialized to the nearest-neighbour lattice. -/
theorem subcritical_tau_summable {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) : Summable (tau p) := by
  obtain ⟨W, hW, hsmall⟩ := exists_small_cut hp
  exact summable_of_small_cut hW ⟨hp.1.le, hp.2.le.trans (spreadPc dd 1).property.2⟩ hsmall

end Sharpness

/-- [PROVED] The deleted two-point increment is bounded by the unrestricted
Russo convolution evaluated at the upper parameter. The finite inequalities
pass to the limit at the two endpoints of the parameter interval. -/
theorem deletedTau_increment_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
    (hτ : Summable (tau q)) (u v a b : Site dd) :
    deletedTau q u v a b ≤ deletedTau p u v a b + 20 * V q 2 1 (b - a) * (q - p) := by
  let F' (F : Finset (SpreadBond dd 1)) := F.filter fun i => i.val ≠ s(u, v)
  let K := 20 * V q 2 1 (b - a)
  have hFin (F : Finset (SpreadBond dd 1)) :
      finiteConnectivity (F' F) a b q ≤ finiteConnectivity (F' F) a b p + K * (q - p) := by
    apply increment_le_of_hasDerivAt hpq
    intro r hr
    have hτr : Summable (tau r) := .of_nonneg_of_le (fun _ => measureReal_nonneg)
      (tau_param_mono hr.2) hτ
    obtain ⟨hd, hle⟩ := finiteConnectivity_deriv_le (F' F) a b
      ⟨hp.trans_le hr.1, hr.2.trans_lt hq⟩ hτr
    exact ⟨_, hle.trans (mul_le_mul_of_nonneg_left (V_two_one_mono hr.2 hτ _) (by norm_num)),
      hd.hasDerivAt⟩
  exact le_of_tendsto_of_tendsto (finiteConnectivity_tendsto_deletedTau u v a b q)
    ((finiteConnectivity_tendsto_deletedTau u v a b p).add_const (K * (q - p))) (Eventually.of_forall hFin)

set_option maxHeartbeats 1000000 in
/-- [PROVED] The deleted triangle increments are bounded by three differentiated
products with the unrestricted upper-parameter two-point kernel on each line. -/
theorem deletedTriangle_increment_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
    (hτ : Summable (tau q)) (u v : Site dd) :
    deletedTriangle u v q ≤ deletedTriangle u v p + (q - p) * (3 * 20 * V q 4 1 (v - u)) := by
  let A := deletedTau q u v
  let B := deletedTau p u v
  let Δ := A - B
  let f := tau q
  let g := V q 2 1
  let F := displacementKernel f
  let H := displacementKernel g
  let k := (q - p) * 20
  let L₁ := chainTerm H F F u v
  let L₂ := chainTerm F H F u v
  let L₃ := chainTerm F F H u v
  have hA (a b : Site dd) : 0 ≤ A a b := measureReal_nonneg
  have hB (a b : Site dd) : 0 ≤ B a b := measureReal_nonneg
  have hAB (a b : Site dd) : B a b ≤ A a b := deletedTau_mono _ _ _ _ hpq
  have hA' (a b : Site dd) : A a b ≤ F a b := deletedTau_le_tau _ _ _ _ _
  have hB' (a b : Site dd) : B a b ≤ F a b := (hAB a b).trans (hA' a b)
  have hf (x : Site dd) : 0 ≤ f x := measureReal_nonneg
  have hg (x : Site dd) : 0 ≤ g x := by
    change 0 ≤ V q 2 1 x
    rw [V_two_one_eq]
    exact conv_nonneg (conv_nonneg hf hf) J_nonneg x
  have hgs : Summable g := by
    change Summable (V q 2 1)
    rw [V_two_one_eq]
    exact summable_conv (summable_conv hτ hτ hf hf) J_summable (conv_nonneg hf hf) J_nonneg
  have hΔ (a b : Site dd) : 0 ≤ Δ a b := sub_nonneg.mpr (hAB a b)
  have hkin (a b : Site dd) : Δ a b ≤ k * H a b := by
    have hh := deletedTau_increment_le hp hpq hq hτ u v a b
    change A a b - B a b ≤ (q - p) * 20 * g (b - a)
    change A a b ≤ B a b + 20 * g (b - a) * (q - p) at hh
    linarith only [hh]
  obtain ⟨hAs, hAeq⟩ := matrix_cube_eq_chain hA hA' hτ hf u v
  obtain ⟨hBs, hBeq⟩ := matrix_cube_eq_chain hB hB' hτ hf u v
  obtain ⟨h₁, he₁⟩ := chain_sum_translates hgs hτ hτ hg hf hf u v
  obtain ⟨h₂, he₂⟩ := chain_sum_translates hτ hgs hτ hf hg hf u v
  obtain ⟨h₃, he₃⟩ := chain_sum_translates hτ hτ hgs hf hf hg u v
  have hstep (z : Site dd × Site dd) :
      chainTerm A A A u v z - chainTerm B B B u v z ≤ k * L₁ z + k * L₂ z + k * L₃ z := by
    have ht₁ := chainTerm_le hkin hA' hA' hΔ hA hA u v z
    have ht₂ := chainTerm_le hB' hkin hA' hB hΔ hA u v z
    have ht₃ := chainTerm_le hB' hB' hkin hB hB hΔ u v z
    dsimp only [L₁, L₂, L₃, chainTerm, Δ, Pi.sub_apply] at *
    linarith only [ht₁, ht₂, ht₃]
  have H := Summable.tsum_le_tsum hstep (hAs.sub hBs)
    (((h₁.mul_left k).add (h₂.mul_left k)).add (h₃.mul_left k))
  rw [hAs.tsum_sub hBs, ← hAeq, ← hBeq,
    ((h₁.mul_left k).add (h₂.mul_left k)).tsum_add (h₃.mul_left k),
    (h₁.mul_left k).tsum_add (h₂.mul_left k), tsum_mul_left, tsum_mul_left, tsum_mul_left,
    he₁, he₂, he₃] at H
  have he := derivative_convolutions hτ hf
  dsimp only [g] at H
  rw [V_two_one_eq] at H
  rw [he.1, he.2.1, he.2.2] at H
  simp only [deletedTriangle, V, Jpow_one]
  dsimp only [k] at H
  linarith only [H]

/-- [PROVED] At a differentiability point the left difference quotients give
the pointwise Russo bound on the deleted graph. The convolution is evaluated
at the fixed upper parameter in all of these quotients. -/
theorem deletedTau_deriv_le {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hτ : Summable (tau p))
    (u v a b : Site dd) (hdiff : DifferentiableAt ℝ (fun q => deletedTau q u v a b) p) :
    deriv (fun q => deletedTau q u v a b) p ≤ 20 * V p 2 1 (b - a) := by
  have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp hdiff.hasDerivAt).1
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsLT hp.1] with r hr
  rw [slope_comm, slope_def_field, div_le_iff₀ (sub_pos.mpr hr.2)]
  have h := deletedTau_increment_le hr.1 hr.2.le hp.2 hτ u v a b
  linarith only [h]

private theorem deletedTau_diagonal (p : ℝ) (u a b : Site dd) :
    deletedTau p u u a b = tau p (b - a) := by
  rw [← connection_eq_tau, deletedTau, connection]
  congr 1
  ext ω
  refine ⟨fun h => h.mono (fun _ _ h => h.1) a b, fun h => h.mono ?_ a b⟩
  intro x y he
  refine ⟨he, fun hxy => (spreadGraph dd 1).ne_of_adj he.1 ?_⟩
  rcases Sym2.eq_iff.mp hxy with h | h <;> exact h.1.trans h.2.symm

/-- [PROVED] The susceptibility derivative is the sum of the closed pivotal
probabilities over all targets and bonds, divided by `1 - p`. A diagonal pair
in the deleted sum leaves every nearest-neighbour bond present. -/
theorem susceptibility_russo_exhaustion {p r : ℝ} (hp : p ∈ Ioo (0 : ℝ) r)
    (hr1 : r < 1) (hr : Summable (tau r)) :
    HasDerivAt chi (∑' x : Site dd, deletedPivotalSum 0 0 0 x p) p := by
  have hτ (q : ℝ) (hq : q ≤ r) : Summable (tau q) :=
    .of_nonneg_of_le (fun _ => measureReal_nonneg) (tau_param_mono hq) hr
  have hV : Summable (V r 2 1) := by
    rw [V_two_one_eq]
    have h₀ (x : Site dd) : 0 ≤ tau r x := measureReal_nonneg
    exact summable_conv (summable_conv hr hr h₀ h₀) J_summable (conv_nonneg h₀ h₀) J_nonneg
  have hd (x : Site dd) (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) r) :
      HasDerivAt (fun t => tau t x) (deletedPivotalSum 0 0 0 x q) q :=
    (deletedTau_hasDerivAt_russo hq hr1 hr 0 0 0 x).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by
        simpa only [sub_zero] using (deletedTau_diagonal t 0 0 x).symm)
  have hb (x : Site dd) (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) r) :
      ‖deletedPivotalSum 0 0 0 x q‖ ≤ 20 * V r 2 1 x := by
    have hD := deletedTau_hasDerivAt_russo hq hr1 hr 0 0 0 x
    rw [← hD.deriv, Real.norm_of_nonneg ((deletedTau_mono 0 0 0 x).deriv_nonneg)]
    have h := deletedTau_deriv_le ⟨hq.1, hq.2.trans hr1⟩ (hτ q hq.2.le) 0 0 0 x
      hD.differentiableAt
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (V_two_one_mono hq.2.le hr _) (by norm_num))
  exact hasDerivAt_tsum_of_isPreconnected (hV.mul_left 20) isOpen_Ioo
    (convex_Ioo (0 : ℝ) r).isPreconnected hd hb hp (hτ p hp.2.le) hp

/-- [PROVED] The infinite-volume susceptibility Russo identity holds at every
positive subcritical parameter. -/
theorem subcritical_susceptibility_russo {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) :
    HasDerivAt chi (∑' x : Site dd, deletedPivotalSum 0 0 0 x p) p := by
  let r := (p + pc) / 2
  have hr : r ∈ Ioo (0 : ℝ) pc := ⟨by dsimp [r]; linarith [hp.1, hp.2],
    by dsimp [r]; linarith [hp.2]⟩
  have hpr : p < r := by dsimp [r]; linarith [hp.2]
  exact susceptibility_russo_exhaustion ⟨hp.1, hpr⟩
    (hr.2.trans_le (spreadPc dd 1).property.2) (subcritical_tau_summable hr)

/-- [PROVED] Finite susceptibility throughout the subcritical regime suffices for
the deleted-triangle estimate, including the two-point derivative in Russo's formula. -/
theorem claim08_of_subcritical_summability
    (hτ : ∀ p ∈ Ioo (0 : ℝ) pc, Summable (tau p)) : claim08 := by
  refine ⟨return_integrable_proved, ?_⟩
  intro u v huv a b g hsub hIR p hp
  have hpp := hsub hp
  have hpc : pc ≤ 1 := (spreadPc dd 1).property.2
  have hradius (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) pc) :
      ∃ r ∈ Ioo (0 : ℝ) pc, q < r := by
    use (q + pc) / 2
    exact ⟨⟨by linarith [hq.1, hq.2], by linarith [hq.2]⟩, by linarith [hq.2]⟩
  have hRusso (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) pc) (x y : Site dd) :
      DifferentiableAt ℝ (fun t => deletedTau t u v x y) q ∧
      deriv (fun t => deletedTau t u v x y) q ≤ 20 * V q 2 1 (y - x) := by
    obtain ⟨r, hr, hqr⟩ := hradius q hq
    have hd := (deletedTau_hasDerivAt_russo ⟨hq.1, hqr⟩ (hr.2.trans_le hpc) (hτ r hr) u v x y).differentiableAt
    exact ⟨hd, deletedTau_deriv_le ⟨hq.1, hq.2.trans_le hpc⟩ (hτ q hq) u v x y hd⟩
  obtain ⟨r, hr, hpr'⟩ := hradius p hpp
  have hpr : p ∈ Ioo (0 : ℝ) r := ⟨hpp.1, hpr'⟩
  obtain ⟨hdiff, hder⟩ := deletedTriangle_deriv_of_twoPoint u v hpr (hτ r hr) (fun q hq =>
    hRusso q ⟨hq.1, hq.2.trans hr.2⟩)
  have hpos (k : Frequency) (_ : k ∈ torusBox) := tau_fourier_nonneg (hτ p hpp) k
  have hle := mul_le_mul_of_nonneg_left
    (V_four_two_le_return (hτ p hpp) (tau_even p) hpos (hIR p hp)) (show 0 ≤ (3 * 20 : ℝ) by norm_num)
  exact ⟨hRusso p hpp, hpos, hdiff, hder,
    congrArg (fun x : ℝ => 3 * 20 * x) (V_four_one_eq_two (hτ p hpp) huv),
    by simpa only [mul_assoc] using hle⟩

/-- [PROVED] The deleted-triangle derivative estimate in Section 3, with
subcritical summability supplied by the finite-cut argument. -/
theorem claim08_proved : claim08 :=
  claim08_of_subcritical_summability (fun _ hp => subcritical_tau_summable hp)

/-- [PROVED] The return-integral certificate gives the numerical ceiling for
the deleted-triangle derivative at a bootstrap ceiling `alpha * Γ₂`. -/
theorem deletedTriangle_deriv_le_certificate (cert : NumericCertificate)
    {u v : Site dd} (huv : spreadAdj 1 u v) {a b Γ₂ p : ℝ} (hsub : Icc a b ⊆ Ioo 0 pc)
    (hIR : ∀ q ∈ Icc a b, InfraredBound q (alpha * Γ₂)) (hp : p ∈ Icc a b) :
    deriv (deletedTriangle u v) p ≤ 3 * 20 * (alpha * Γ₂) ^ 4 * (405 / 1000) := by
  obtain ⟨_, _, _, hder, heq, hle⟩ := claim08_proved.2 u v huv a b (alpha * Γ₂) hsub hIR p hp
  exact (hder.trans (heq.trans_le hle)).trans (mul_le_mul_of_nonneg_left cert.edge_int.le (by positivity))

/-- [PROVED] The reciprocal bound follows by integrating `claim07` with the linear
triangle increment and the certified triangle bound at the starting parameter. -/
theorem reciprocal_le_of_triangle_increment (h07 : claim07) {u v : Site dd}
    (huv : spreadAdj 1 u v) (cert : NumericCertificate) {p B : ℝ}
    (hp : p ∈ Ico pTwo pc) (hmax : p ≤ 54 / 1000) (hstart : 15359 / 100 < chi pTwo)
    (htri : ∀ t ∈ Icc pTwo p, deletedTriangle u v t ≤ deletedTriangle u v pTwo + B * (t - pTwo)) :
    0 < 1 / chi p ∧
    1 / chi p ≤ 100 / 15359 -
      20 * (((1054 / 1000)⁻¹ ^ 2 - 63 / 1000) * (p - pTwo) - B * (p - pTwo) ^ 2 / 2) := by
  let M : ℝ := (1054 / 1000)⁻¹ ^ 2 - 63 / 1000
  let F (t : ℝ) := 1 / chi t + 20 * (M * (t - pTwo) - B * (t - pTwo) ^ 2 / 2)
  have hp0 : 0 < pTwo := by norm_num [pTwo]
  have hχ (t : ℝ) (ht : t ∈ Icc pTwo p) : 0 < chi t :=
    zero_lt_one.trans_le (chi_one_le (summable_tau_of_claim07 h07 ⟨ht.1, ht.2.trans_lt hp.2⟩))
  have hd (t : ℝ) (ht : t ∈ Icc pTwo p) : ∃ d ≤ 0, HasDerivAt F d t := by
    obtain ⟨hder, hineq⟩ := h07 u v huv t ⟨hp0.trans_le ht.1, ht.2.trans_lt hp.2⟩
    have hF : HasDerivAt F
        (-deriv chi t / chi t ^ 2 + 20 * (M - B * (t - pTwo))) t := by
      have hR := hder.hasDerivAt.inv (hχ t ht).ne'
      have hL := (hasDerivAt_id' t).sub_const pTwo
      have hP := ((hL.const_mul M).sub (((hL.pow 2).const_mul B).div_const 2)).const_mul 20
      convert hR.add hP using 1
      · funext x
        simp [F, one_div]
      · ring
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have hm : (1054 / 1000 : ℝ)⁻¹ ^ 2 ≤ (1 + t)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (inv_anti₀ hpos (by linarith [ht.2])) 2
    have hT := htri t ht
    have hT₀ := cert.edge_T u v huv
    refine ⟨_, ?_, hF⟩
    have hM : M - B * (t - pTwo) ≤ (1 + t)⁻¹ ^ 2 - deletedTriangle u v t := by
      dsimp only [M]
      linarith only [hm, hT, hT₀]
    have hbound := (mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 20)).trans hineq
    rw [neg_div]
    linarith only [hbound]
  have hm := increment_le_of_hasDerivAt (f := F) hp.1 hd
  have hinit : 1 / chi pTwo ≤ 100 / 15359 := by
    rw [show (100 / 15359 : ℝ) = 1 / (15359 / 100) by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) hstart.le
  refine ⟨one_div_pos.mpr (hχ p (right_mem_Icc.mpr hp.1)), ?_⟩
  dsimp only [F] at hm
  simp only [sub_self, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero] at hm
  dsimp only [M] at hm
  linarith only [hm, hinit]

/-- [PROVED] The reciprocal-susceptibility bound and the three strict exit lengths
follow from `claim07`, the deleted-triangle increment estimate and the certified
starting and return-integral enclosures. -/
theorem claim10_of_claim07 (h07 : claim07) (cert : NumericCertificate) : claim10 := by
  intro p Γ hp hstart hIR
  dsimp only
  have integrate (t g : ℝ) (ht : t ∈ Icc pTwo p) (htop : t ≤ 54 / 1000)
      (hg : ∀ q ∈ Icc pTwo t, InfraredBound q g) :
      0 < 1 / chi t ∧
      1 / chi t ≤ 100 / 15359 -
        20 * (((1054 / 1000)⁻¹ ^ 2 - 63 / 1000) * (t - pTwo) -
          (3 * 20 * g ^ 4 * returnIntegral) * (t - pTwo) ^ 2 / 2) := by
    refine reciprocal_le_of_triangle_increment h07 eOne_adj cert
      ⟨ht.1, ht.2.trans_lt hp.2⟩ htop hstart ?_
    intro r hr
    have hrPc : r < pc := (hr.2.trans ht.2).trans_lt hp.2
    have hpc : pc ≤ 1 := (spreadPc dd 1).property.2
    have hτ := summable_tau_of_claim07 h07 ⟨hr.1, hrPc⟩
    have hdiff := deletedTriangle_increment_le (show 0 < pTwo by norm_num [pTwo])
      hr.1 (hrPc.trans_le hpc) hτ 0 eOne
    have hFourier := V_four_two_le_return hτ (tau_even r)
      (fun k _ => tau_fourier_nonneg hτ k) (hg r hr)
    have hV := (V_four_one_eq_two hτ eOne_adj).trans_le hFourier
    have hB := mul_le_mul_of_nonneg_left hV (by norm_num : (0 : ℝ) ≤ 3 * 20)
    have hle : (r - pTwo) * (3 * 20 * V r 4 1 (eOne - 0)) ≤
        (3 * 20 * g ^ 4 * returnIntegral) * (r - pTwo) := calc
      _ ≤ (r - pTwo) * (3 * 20 * (g ^ 4 * returnIntegral)) :=
        mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hr.1)
      _ = _ := by ring
    exact hdiff.trans (add_le_add le_rfl hle)
  have strictLength {cap δ : ℝ} (hcap : Γ ≤ cap) (hδ : 0 ≤ δ)
      (htest : (cap, δ) ∈ ({(5 / 4, 787 / 100000), (13 / 10, 79 / 10000),
        (7 / 5, 793 / 100000)} : Set (ℝ × ℝ))) : 20 * (p - pTwo) < δ := by
    by_contra! h
    obtain ⟨htop, hneg⟩ := exitLengthTests_of_certificate cert htest
    let t := pTwo + δ / 20
    have ht : t ∈ Icc pTwo p := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have hg (q) (hq : q ∈ Icc pTwo t) : InfraredBound q (alpha * cap) :=
      infraredBound_mono (hIR q ⟨hq.1, hq.2.trans ht.2⟩)
        (mul_le_mul_of_nonneg_left hcap (by norm_num [alpha]))
    obtain ⟨hpos, hle⟩ := integrate t (alpha * cap) ht htop.le hg
    rw [show t - pTwo = δ / 20 by dsimp [t]; ring] at hle
    linarith only [hpos, hle, hneg]
  refine ⟨?_, fun h => strictLength h (by norm_num) (by simp),
    fun h => strictLength h (by norm_num) (by simp), fun h => strictLength h (by norm_num) (by simp)⟩
  intro h
  rw [show pTwo + (p - pTwo) = p by ring] at h ⊢
  exact integrate p (alpha * Γ) (right_mem_Icc.mpr hp.1) h hIR

end MSF10
