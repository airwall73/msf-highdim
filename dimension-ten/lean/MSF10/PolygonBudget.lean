import MSF10.Defs

/-! Return-walk estimates for the polygon budget in Section 4 of the companion note. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Interval Topology

namespace MSF10.PolygonBudget

private def periodBox : Set ℝ := Ioc (-Real.pi) Real.pi

private def periodMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict periodBox

private theorem periodMeasure_apply (f : ℝ → ℂ) :
    (∫ t, f t ∂periodMeasure) = (2 * Real.pi)⁻¹ • ∫ t in -Real.pi..Real.pi, f t := by
  rw [periodMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  rfl

private theorem periodMeasure_apply_real (f : ℝ → ℝ) :
    (∫ t, f t ∂periodMeasure) = (2 * Real.pi)⁻¹ * ∫ t in -Real.pi..Real.pi, f t := by
  rw [periodMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  rfl

private instance : IsProbabilityMeasure periodMeasure := by
  constructor
  rw [periodMeasure, Measure.smul_apply, Measure.restrict_apply_univ, periodBox, Real.volume_Ioc]
  change (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal (Real.pi - -Real.pi) = 1
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

private def boxMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => periodMeasure

private instance (d : ℕ) : IsProbabilityMeasure (boxMeasure d) := by
  unfold boxMeasure
  infer_instance

private theorem continuous_integrable_period {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) : Integrable f periodMeasure :=
  hf.integrableOn_Ioc.smul_measure (ENNReal.inv_ne_top.mpr (by positivity))

private theorem continuous_integrable_box {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin d → ℝ) → E} (hf : Continuous f) : Integrable f (boxMeasure d) := by
  let box : Set (Fin d → ℝ) := univ.pi fun _ => Icc (-Real.pi) Real.pi
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := (hbox.image hf).isBounded.exists_norm_le
  have hmeasure : boxMeasure d box = 1 := by
    change boxMeasure d (univ.pi fun _ => Icc (-Real.pi) Real.pi) = 1
    rw [boxMeasure, Measure.pi_pi]
    have h : periodMeasure (Icc (-Real.pi) Real.pi) = 1 := by
      calc
        _ = periodMeasure univ := by
          rw [periodMeasure, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
            Measure.smul_apply, Measure.restrict_apply_univ, periodBox, inter_eq_right.mpr Ioc_subset_Icc_self]
        _ = 1 := measure_univ
    simp [h]
  have hmem : ∀ᵐ t ∂boxMeasure d, t ∈ box :=
    ae_iff.mpr ((measure_compl hbox.measurableSet (measure_ne_top _ _)).trans
      (by rw [hmeasure, measure_univ, tsub_self]))
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [hmem] with t ht using hC _ (mem_image_of_mem f ht)

private def coordinateCharacter (a : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((a : ℂ) * t * Complex.I)

private theorem continuous_coordinateCharacter (a : ℤ) : Continuous (coordinateCharacter a) := by
  unfold coordinateCharacter
  fun_prop

private theorem coordinateCharacter_add (a b : ℤ) (t : ℝ) :
    coordinateCharacter (a + b) t = coordinateCharacter a t * coordinateCharacter b t := by
  rw [coordinateCharacter, coordinateCharacter, coordinateCharacter, Int.cast_add, add_mul, add_mul,
    Complex.exp_add]

private theorem coordinateCharacter_zero (t : ℝ) : coordinateCharacter 0 t = 1 := by
  simp [coordinateCharacter]

private theorem coordinateCharacter_sum (t : ℝ) :
    coordinateCharacter 1 t + coordinateCharacter (-1) t = ((2 * Real.cos t : ℝ) : ℂ) := by
  simp only [coordinateCharacter, Int.cast_one, Int.cast_neg, one_mul, neg_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos]
  rw [Complex.cos, ← neg_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]

private theorem coordinateCharacter_integral (a : ℤ) :
    (∫ t, coordinateCharacter a t ∂periodMeasure) = if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · subst a
    simp [coordinateCharacter_zero]
  rw [ite_eq_right ha, periodMeasure_apply]
  simp only [coordinateCharacter, mul_right_comm (a : ℂ)]
  rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr ha) Complex.I_ne_zero)]
  have he (t : ℝ) : Complex.exp ((a : ℂ) * Complex.I * (t + 2 * Real.pi : ℝ)) =
      Complex.exp ((a : ℂ) * Complex.I * t) := by
    push_cast
    rw [mul_add, Complex.exp_add,
      show (a : ℂ) * Complex.I * (2 * Real.pi) = (a : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hπ : Complex.exp ((a : ℂ) * Complex.I * Real.pi) =
      Complex.exp ((a : ℂ) * Complex.I * (-Real.pi : ℝ)) := by
    simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using he (-Real.pi)
  rw [hπ, sub_self, zero_div, smul_zero]

private def latticeCharacter {d : ℕ} (x : Fin d → ℤ) (t : Fin d → ℝ) : ℂ :=
  ∏ i, coordinateCharacter (x i) (t i)

private theorem continuous_latticeCharacter {d : ℕ} (x : Fin d → ℤ) :
    Continuous (latticeCharacter x) := by
  unfold latticeCharacter
  exact continuous_finset_prod _ fun i _ => (continuous_coordinateCharacter (x i)).comp (continuous_apply i)

private theorem latticeCharacter_add {d : ℕ} (x y : Fin d → ℤ) (t : Fin d → ℝ) :
    latticeCharacter (x + y) t = latticeCharacter x t * latticeCharacter y t := by
  simp only [latticeCharacter, Pi.add_apply, coordinateCharacter_add, Finset.prod_mul_distrib]

private theorem latticeCharacter_single {d : ℕ} (i : Fin d) (a : ℤ) (t : Fin d → ℝ) :
    latticeCharacter (Pi.single i a) t = coordinateCharacter a (t i) := by
  classical
  rw [latticeCharacter, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, coordinateCharacter_zero]
  · simp

private theorem latticeCharacter_integral {d : ℕ} (x : Fin d → ℤ) :
    (∫ t, latticeCharacter x t ∂boxMeasure d) = if x = 0 then 1 else 0 := by
  classical
  simp only [latticeCharacter, boxMeasure, integral_fintype_prod_eq_prod]
  simp_rw [coordinateCharacter_integral]
  split_ifs with h
  · subst x
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      contrapose! h
      exact funext h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private def walkSymbol {d : ℕ} (t : Fin d → ℝ) : ℝ := ∑ i, 2 * Real.cos (t i)

private theorem continuous_walkSymbol {d : ℕ} : Continuous (walkSymbol (d := d)) := by
  unfold walkSymbol
  fun_prop

private def walkIntegrand {d : ℕ} (m : ℕ) (x : Fin d → ℤ) (t : Fin d → ℝ) : ℂ :=
  (walkSymbol t : ℂ)^m * latticeCharacter x t

/-- The Fourier coefficient of the unnormalized nearest-neighbour symbol raised to a power. -/
def walkCoefficient {d : ℕ} (m : ℕ) (x : Fin d → ℤ) : ℂ :=
  ∫ t, walkIntegrand m x t ∂boxMeasure d

/-- [PROVED] The zeroth coefficient is the point mass at the origin. -/
theorem walkCoefficient_zero {d : ℕ} (x : Fin d → ℤ) :
    walkCoefficient 0 x = if x = 0 then 1 else 0 := by
  simpa [walkCoefficient, walkIntegrand] using latticeCharacter_integral x

/-- [PROVED] Multiplication by the walk symbol sums the previous coefficients over the neighbours. -/
theorem walkCoefficient_succ {d : ℕ} (m : ℕ) (x : Fin d → ℤ) :
    walkCoefficient (m + 1) x = ∑ i, (walkCoefficient m (x + Pi.single i 1) +
      walkCoefficient m (x + Pi.single i (-1))) := by
  let f (i : Fin d) (a : ℤ) (t : Fin d → ℝ) :=
    (walkSymbol t : ℂ)^m * (latticeCharacter x t * coordinateCharacter a (t i))
  have hf (i : Fin d) (a : ℤ) : Integrable (f i a) (boxMeasure d) := by
    apply continuous_integrable_box
    unfold f
    exact ((Complex.continuous_ofReal.comp continuous_walkSymbol).pow m).mul
      ((continuous_latticeCharacter x).mul ((continuous_coordinateCharacter a).comp (continuous_apply i)))
  have hsingle (i : Fin d) (a : ℤ) : walkCoefficient m (x + Pi.single i a) = ∫ t, f i a t ∂boxMeasure d := by
    simp only [walkCoefficient, walkIntegrand, latticeCharacter_add, latticeCharacter_single, f]
  calc
    walkCoefficient (m + 1) x = ∫ t, ∑ i, (f i 1 t + f i (-1) t) ∂boxMeasure d := by
      unfold walkCoefficient
      apply integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [f, walkIntegrand]
      simp_rw [← mul_add, coordinateCharacter_sum, ← mul_assoc, ← Finset.mul_sum, ← Complex.ofReal_sum]
      change (walkSymbol t : ℂ)^(m+1) * latticeCharacter x t =
        (walkSymbol t : ℂ)^m * latticeCharacter x t * walkSymbol t
      rw [pow_succ]
      ring
    _ = ∑ i, ∫ t, (f i 1 t + f i (-1) t) ∂boxMeasure d :=
      integral_finsetSum _ (fun i _ => (hf i 1).add (hf i (-1)))
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [hsingle, hsingle, integral_add (hf i 1) (hf i (-1))]

/-- The origin coefficient of the unnormalized walk symbol. -/
def walkMoment (d m : ℕ) : ℝ := ∫ t, walkSymbol t ^ m ∂boxMeasure d

/-- [PROVED] At the origin, the Fourier coefficient is the real symbol moment. -/
theorem walkCoefficient_origin (d m : ℕ) : (walkCoefficient m (0 : Fin d → ℤ)).re = walkMoment d m := by
  simp only [walkCoefficient, walkIntegrand, latticeCharacter, Pi.zero_apply, coordinateCharacter_zero,
    Finset.prod_const_one, mul_one]
  have hc : Integrable (fun t => (walkSymbol t : ℂ)^m) (boxMeasure d) :=
    continuous_integrable_box ((Complex.continuous_ofReal.comp continuous_walkSymbol).pow m)
  simpa only [RCLike.re_eq_complex_re, ← Complex.ofReal_pow, Complex.ofReal_re, walkMoment] using
    (integral_re hc).symm

private theorem coordinateCharacter_pow (a : ℤ) (t : ℝ) (n : ℕ) :
    coordinateCharacter a t ^ n = coordinateCharacter ((n : ℤ) * a) t := by
  induction n with
  | zero => simp [coordinateCharacter_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← coordinateCharacter_add]
    push_cast
    rw [add_mul, one_mul]

private theorem line_moment (m : ℕ) :
    (∫ t, (2 * Real.cos t)^m ∂periodMeasure) =
      if m % 2 = 0 then (m.choose (m / 2) : ℝ) else 0 := by
  have hi (i : ℕ) : Integrable (fun t => coordinateCharacter ((i : ℤ) - (m - i : ℕ)) t)
      periodMeasure :=
    continuous_integrable_period (continuous_coordinateCharacter _)
  have h (t : ℝ) : ((2 * Real.cos t : ℝ) : ℂ)^m =
      ∑ i ∈ Finset.range (m + 1), coordinateCharacter ((i : ℤ) - (m - i : ℕ)) t * (m.choose i : ℂ) := by
    rw [← coordinateCharacter_sum, add_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [coordinateCharacter_pow, coordinateCharacter_pow, ← coordinateCharacter_add]
    simp [sub_eq_add_neg]
  have he : (∫ t, ((2 * Real.cos t : ℝ) : ℂ)^m ∂periodMeasure) =
      if m % 2 = 0 then (m.choose (m / 2) : ℂ) else 0 := by
    simp_rw [h]
    rw [integral_finset_sum _ (fun i _ => (hi i).mul_const _)]
    simp_rw [integral_mul_const, coordinateCharacter_integral, ite_mul, zero_mul, one_mul]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm, Finset.sum_eq_single (m / 2)]
      · rw [if_pos (by omega)]
      · intro i hi hne
        have hil := Finset.mem_range.mp hi
        rw [if_neg (by omega)]
      · intro ha
        exact (ha (Finset.mem_range.mpr (by omega))).elim
    · rw [if_neg hm, Finset.sum_eq_zero]
      intro i hi
      have hil := Finset.mem_range.mp hi
      rw [if_neg (by omega)]
  have hc : Integrable (fun t => ((2 * Real.cos t : ℝ) : ℂ)^m) periodMeasure := by
    exact continuous_integrable_period (by fun_prop)
  have hre : (∫ t, (2 * Real.cos t)^m ∂periodMeasure) =
      (∫ t, ((2 * Real.cos t : ℝ) : ℂ)^m ∂periodMeasure).re := by
    simpa only [RCLike.re_eq_complex_re, ← Complex.ofReal_pow, Complex.ofReal_re] using integral_re hc
  rw [hre, he]
  split <;> simp

private theorem walkMoment_succ (d m : ℕ) :
    walkMoment (d + 1) m = ∑ i ∈ Finset.range (m + 1),
      (if i % 2 = 0 then (i.choose (i / 2) : ℝ) else 0) * walkMoment d (m - i) * m.choose i := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have hm : MeasurePreserving e (boxMeasure (d + 1)) (periodMeasure.prod (boxMeasure d)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => periodMeasure) 0
  have he (t : Fin (d + 1) → ℝ) : walkSymbol t = 2 * Real.cos (e t).1 + walkSymbol (e t).2 := by
    rw [walkSymbol, Fin.sum_univ_succ]
    rfl
  unfold walkMoment
  simp_rw [he, add_pow]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_mul_const]
    rw [hm.integral_comp e.measurableEmbedding
      (fun u : ℝ × (Fin d → ℝ) => (2 * Real.cos u.1)^i * walkSymbol u.2^(m-i)),
      integral_prod_mul (fun t : ℝ => (2 * Real.cos t)^i) (fun t : Fin d → ℝ => walkSymbol t^(m-i)),
      line_moment]
  · intro i _
    exact continuous_integrable_box
      (((continuous_const.mul (Real.continuous_cos.comp (continuous_apply 0))).pow i).mul
        ((continuous_walkSymbol.comp (continuous_pi fun j => continuous_apply j.succ)).pow _)
        |>.mul continuous_const)

private theorem sum_range_even (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (2 * n + 1), (if i % 2 = 0 then f i else 0)) =
      ∑ i ∈ Finset.range (n + 1), f (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [Finset.sum_range_succ]
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]

private theorem central_choose_split (i n : ℕ) (hi : i ≤ n) :
    (2 * i).choose i * (2 * (n - i)).choose (n - i) * (2 * n).choose (2 * i) =
      (2 * n).choose n * (n.choose i)^2 := by
  have h₁ := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := 2 * i) (by omega)
  have h₂ := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
  have h₃ := Nat.choose_mul_factorial_mul_factorial (n := 2 * i) (k := i) (by omega)
  have h₄ := Nat.choose_mul_factorial_mul_factorial (n := 2 * (n - i)) (k := n - i) (by omega)
  have h₅ := Nat.choose_mul_factorial_mul_factorial hi
  rw [show 2 * n - 2 * i = 2 * (n - i) by omega] at h₁
  rw [show 2 * n - n = n by omega] at h₂
  rw [show 2 * i - i = i by omega] at h₃
  rw [show 2 * (n - i) - (n - i) = n - i by omega] at h₄
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (i.factorial * (n - i).factorial)^2 by positivity)
  calc
    _ = (2 * n).choose (2 * i) *
          ((2 * i).choose i * i.factorial * i.factorial) *
          ((2 * (n - i)).choose (n - i) * (n - i).factorial * (n - i).factorial) := by ring
    _ = (2 * n).factorial := by rw [h₃, h₄, h₁]
    _ = (2 * n).choose n * (n.choose i * i.factorial * (n - i).factorial)^2 := by
      rw [h₅, pow_two, ← mul_assoc, h₂]
    _ = _ := by ring

/-- The sums of squared multinomial coefficients, indexed by dimension and half-length. -/
def returnMultinomial : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | d + 1, n => ∑ i ∈ Finset.range (n + 1), (n.choose i)^2 * returnMultinomial d (n - i)

/-- [PROVED] The return-walk coefficients are the central binomial coefficient times the
squared-multinomial recurrence. -/
theorem walkMoment_even (d n : ℕ) :
    walkMoment d (2 * n) = ((2 * n).choose n * returnMultinomial d n : ℕ) := by
  induction d generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst n
      simp [walkMoment, returnMultinomial]
    · simp [walkMoment, walkSymbol, returnMultinomial, hn, show 2 * n ≠ 0 by omega]
  | succ d ih =>
    rw [walkMoment_succ]
    simp_rw [ite_mul, zero_mul, sum_range_even, show ∀ i : ℕ, 2 * i / 2 = i by omega,
      show ∀ i : ℕ, 2 * n - 2 * i = 2 * (n - i) by omega, ih]
    push_cast [returnMultinomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h := central_choose_split i n (by have := Finset.mem_range.mp hi; omega)
    have he : ((2 * i).choose i : ℝ) * (↑((2 * (n - i)).choose (n - i)) : ℝ) *
        (↑((2 * n).choose (2 * i)) : ℝ) = (↑((2 * n).choose n) : ℝ) * (↑(n.choose i) : ℝ)^2 := by
      exact_mod_cast h
    linear_combination (returnMultinomial d (n - i) : ℝ) * he

/-- [PROVED] At odd lengths the return coefficient vanishes. -/
theorem walkMoment_odd (d m : ℕ) (hm : m % 2 ≠ 0) : walkMoment d m = 0 := by
  induction d generalizing m with
  | zero => simp [walkMoment, walkSymbol, show m ≠ 0 by omega]
  | succ d ih =>
    rw [walkMoment_succ, Finset.sum_eq_zero]
    intro i hi
    have hil := Finset.mem_range.mp hi
    split_ifs with h
    · rw [ih _ (by omega), mul_zero, zero_mul]
    · simp

private def heatFactor (b t : ℝ) : ℝ := Real.exp (b * (Real.cos t - 1))

private theorem heatFactor_neg_cos (b : ℝ) :
    (∫ t, Real.exp (b * (-Real.cos t - 1)) ∂periodMeasure) = ∫ t, heatFactor b t ∂periodMeasure := by
  rw [periodMeasure_apply_real, periodMeasure_apply_real]
  congr 1
  calc
    _ = ∫ t in -Real.pi..Real.pi, heatFactor b (t + Real.pi) := by simp [heatFactor, Real.cos_add_pi]
    _ = ∫ t in 0..(0 + 2 * Real.pi), heatFactor b t := by
      rw [intervalIntegral.integral_comp_add_right]
      congr 1 <;> ring
    _ = _ := by
      have hp : Function.Periodic (heatFactor b) (2 * Real.pi) := by
        intro t
        simp [heatFactor, Real.cos_add_two_pi]
      simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hp.intervalIntegral_add_eq 0 (-Real.pi)

private theorem heatFactor_le_gaussian {b : ℝ} (hb : 0 < b) :
    (∫ t, heatFactor b t ∂periodMeasure) ≤
      (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / (b * (2 / Real.pi^2))) := by
  rw [periodMeasure_apply_real, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hg := integrable_exp_neg_mul_sq (show 0 < b * (2 / Real.pi^2) by positivity)
  rw [← integral_gaussian]
  calc
    _ ≤ ∫ t in periodBox, Real.exp (-(b * (2 / Real.pi^2)) * t^2) := by
      have hcont : Continuous (heatFactor b) := by unfold heatFactor; fun_prop
      have hi : IntegrableOn (heatFactor b) periodBox volume := hcont.integrableOn_Ioc
      refine setIntegral_mono_on hi hg.integrableOn measurableSet_Ioc ?_
      intro t ht
      have hc := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨ht.1.le, ht.2⟩)
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hc hb.le])
    _ ≤ _ := setIntegral_le_integral hg (Eventually.of_forall fun _ => (Real.exp_pos _).le)

private theorem pow_symbol_le_heat (n : ℕ) (t : Fin 10 → ℝ) :
    (walkSymbol t / 20)^(2 * n) ≤
      (∏ i, heatFactor (2 * (n : ℝ) / 10) (t i)) +
      ∏ i, Real.exp ((2 * (n : ℝ) / 10) * (-Real.cos (t i) - 1)) := by
  let a := walkSymbol t / 20
  have hp (s : ℝ) (hs : 0 ≤ s) : s^(2 * n) ≤ Real.exp (2 * (n : ℝ) * (s - 1)) := by
    have hle : s ≤ Real.exp (s - 1) := by linarith [Real.add_one_le_exp (s - 1)]
    simpa only [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat] using pow_le_pow_left₀ hs hle (2 * n)
  have hpos : (∏ i, heatFactor (2 * (n : ℝ) / 10) (t i)) =
      Real.exp (2 * (n : ℝ) * (a - 1)) := by
    simp only [heatFactor, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, a, walkSymbol]
    congr 1
    push_cast
    ring
  have hneg : (∏ i, Real.exp ((2 * (n : ℝ) / 10) * (-Real.cos (t i) - 1))) =
      Real.exp (2 * (n : ℝ) * (-a - 1)) := by
    simp only [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, a, walkSymbol]
    congr 1
    push_cast
    ring
  rw [hpos, hneg]
  by_cases ha : 0 ≤ a
  · exact (hp a ha).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [← (even_two.mul_right n).neg_pow a]
    exact (hp (-a) (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- [PROVED] The Fourier Gaussian estimate for the return at time `2 * n`.
The coefficient is the tenth power of the one-coordinate Gaussian integral. -/
theorem walkMoment_gaussian_bound (n : ℕ) (hn : 0 < n) :
    walkMoment 10 (2 * n) / (20 : ℝ)^(2 * n) ≤
      2 * (10 * Real.pi / 16)^5 / (n : ℝ)^5 := by
  let b : ℝ := 2 * (n : ℝ) / 10
  have hpos : 0 < b := by positivity
  have hc : Continuous (heatFactor b) := by unfold heatFactor; fun_prop
  have hn' : 0 < (n : ℝ) := by positivity
  have hcast : (walkMoment 10 (2 * n) / (20 : ℝ)^(2 * n)) =
      ∫ t, (walkSymbol t / 20)^(2 * n) ∂boxMeasure 10 := by
    simp [walkMoment, div_pow, integral_div]
  rw [hcast]
  calc
    _ ≤ ∫ t, (∏ i, heatFactor b (t i)) + ∏ i, Real.exp (b * (-Real.cos (t i) - 1)) ∂boxMeasure 10 := by
      apply integral_mono (continuous_integrable_box ((continuous_walkSymbol.div_const _).pow _))
        _ (pow_symbol_le_heat n)
      exact continuous_integrable_box ((continuous_finset_prod _ fun i _ =>
        hc.comp (continuous_apply i)).add (continuous_finset_prod _ fun i _ => by fun_prop))
    _ = 2 * (∫ t, heatFactor b t ∂periodMeasure)^10 := by
      rw [integral_add]
      · simp only [boxMeasure]
        rw [integral_fintype_prod_eq_prod (f := fun _ t => heatFactor b t),
          integral_fintype_prod_eq_prod (f := fun _ t => Real.exp (b * (-Real.cos t - 1)))]
        simp only [heatFactor_neg_cos, Finset.prod_const, Finset.card_univ, Fintype.card_fin, two_mul]
      · exact continuous_integrable_box (continuous_finset_prod _ fun i _ => hc.comp (continuous_apply i))
      · exact continuous_integrable_box (continuous_finset_prod _ fun _ _ => by fun_prop)
    _ ≤ 2 * ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / (b * (2 / Real.pi^2))))^10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le)
        (heatFactor_le_gaussian hpos) _) (by norm_num)
    _ = _ := by
      rw [show 10 = 2 * 5 by decide, pow_mul, mul_pow _ _ 2, Real.sq_sqrt (by positivity)]
      have h : ((2 * Real.pi)⁻¹)^2 * (Real.pi / (b * (2 / Real.pi^2))) = (10 * Real.pi / 16) / n := by
        dsimp [b]
        field_simp
        <;> ring
      rw [h, div_pow]
      ring

/-- [PROVED] The rational return-tail bound obtained by rounding the Gaussian constant up. -/
theorem walkMoment_tail_bound (n : ℕ) (hn : 0 < n) :
    walkMoment 10 (2 * n) / (20 : ℝ)^(2 * n) ≤ 59 / (n : ℝ)^5 := by
  refine (walkMoment_gaussian_bound n hn).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hpi : Real.pi ≤ 22 / 7 := by linarith [Real.pi_lt_d20]
  calc
    _ ≤ 2 * (10 * (22 / 7 : ℝ) / 16)^5 := by gcongr
    _ ≤ _ := by norm_num

private def powerSecant (a : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  a n * ∑ i ∈ Finset.range n, t ^ i

private theorem powerSecant_eq (a : ℕ → ℝ) {t : ℝ} (ht : t < 1) (n : ℕ) :
    powerSecant a t n = (a n * t^n - a n) / (t - 1) := by
  apply (eq_div_iff (sub_ne_zero.mpr ht.ne)).mpr
  rw [powerSecant, mul_assoc, geom_sum_mul, mul_sub, mul_one]

private theorem powerSecant_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hs : Summable a)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    Summable (powerSecant a t) ∧
      (∑' n, powerSecant a t n) = slope (fun r : ℝ => ∑' n, a n * r^n) 1 t := by
  have ht : Summable fun n => a n * t^n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (ha n) (pow_nonneg ht₀ n))
      (fun n => mul_le_of_le_one_right (ha n) (pow_le_one₀ ht₀ ht₁.le)) hs
  refine ⟨((ht.sub hs).div_const _).congr (fun n => (powerSecant_eq a ht₁ n).symm), ?_⟩
  simp_rw [powerSecant_eq a ht₁, tsum_div_const, ht.tsum_sub hs, slope_def_field, one_pow, mul_one]

private theorem powerSecant_tendsto (a : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun t => powerSecant a t n) (𝓝[<] (1 : ℝ)) (𝓝 ((n : ℝ) * a n)) := by
  have hc : Continuous (fun t => powerSecant a t n) := by unfold powerSecant; fun_prop
  have h : Tendsto (fun t => powerSecant a t n) (𝓝[<] (1 : ℝ)) (𝓝 (powerSecant a 1 n)) :=
    hc.continuousAt.continuousWithinAt
  simpa [powerSecant, mul_comm] using h

private theorem near_one : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 ≤ t ∧ t < 1 :=
  ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).mono (fun _ h => h.le)
    |>.and self_mem_nhdsWithin

/-- [PROVED] A summable first moment gives the left derivative of a nonnegative power series. -/
theorem powerSeries_left_derivative {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hs : Summable a)
    (hm : Summable (fun n : ℕ => (n : ℝ) * a n)) :
    HasDerivWithinAt (fun t : ℝ => ∑' n, a n * t^n) (∑' n : ℕ, (n : ℝ) * a n) (Iio 1) 1 := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mpr
  refine (tendsto_tsum_of_dominated_convergence hm (powerSecant_tendsto a) ?_).congr' ?_
  · filter_upwards [near_one] with t ht n
    rw [powerSecant, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha n)
      (Finset.sum_nonneg fun i _ => pow_nonneg ht.1 i)), mul_comm (n : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (ha n)
    calc
      ∑ i ∈ Finset.range n, t^i ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => pow_le_one₀ ht.1 ht.2.le
      _ = n := by simp
  · exact near_one.mono fun t ht => (powerSecant_summable ha hs ht.1 ht.2).2

/-- [PROVED] A finite endpoint derivative also bounds all partial sums of the first moment.
Together with the power-series derivative formula this identifies the endpoint moment. -/
theorem powerSeries_moment_of_left_derivative {a : ℕ → ℝ} {D : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hs : Summable a)
    (hD : HasDerivWithinAt (fun t : ℝ => ∑' n, a n * t^n) D (Iio 1) 1) :
    Summable (fun n : ℕ => (n : ℝ) * a n) ∧ (∑' n : ℕ, (n : ℝ) * a n) = D := by
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hD
  have hm : Summable (fun n : ℕ => (n : ℝ) * a n) := by
    apply summable_of_sum_range_le (fun n => mul_nonneg (Nat.cast_nonneg _) (ha n)) (c := D)
    intro k
    apply le_of_tendsto_of_tendsto (tendsto_finsetSum _ (fun n _ => powerSecant_tendsto a n)) hlim
    filter_upwards [near_one] with t ht
    obtain ⟨hts, hval⟩ := powerSecant_summable ha hs ht.1 ht.2
    rw [← hval]
    exact hts.sum_le_tsum _ fun n _ => mul_nonneg (ha n) (Finset.sum_nonneg fun i _ => pow_nonneg ht.1 i)
  refine ⟨hm, tendsto_nhds_unique ?_ hlim⟩
  exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (powerSeries_left_derivative ha hs hm)

/-- The simple-walk return probability at time `2 * n` in dimension ten. -/
def evenReturn (n : ℕ) : ℝ := walkMoment 10 (2 * n) / (20 : ℝ)^(2 * n)

private def chooseFast (n i : ℕ) : ℕ := n.descFactorial i / i.factorial

private theorem chooseFast_eq (n i : ℕ) : chooseFast n i = n.choose i :=
  (Nat.choose_eq_descFactorial_div_factorial n i).symm

private theorem sum_range_list (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private def nextFold (n k c : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => c^2 * a + nextFold n (k+1) (c * (n-k) / (k+1)) as

private theorem nextFold_eq (n k : ℕ) (l : List ℕ) :
    nextFold n k (n.choose k) l = ∑ i ∈ Finset.range l.length, (n.choose (k+i))^2 * l[i]! := by
  induction l generalizing k with
  | nil => simp [nextFold]
  | cons a l ih =>
    rw [nextFold, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega), ih, List.length_cons,
      Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      simp [Nat.add_comm, Nat.add_left_comm]

private def nextMultinomialRow (limit : ℕ) (prev : List ℕ) : List ℕ :=
  (List.range (limit + 1)).map fun n => nextFold n 0 1 ((prev.take (n+1)).reverse)

private def multinomialTable (limit : ℕ) : ℕ → List ℕ
  | 0 => (List.range (limit + 1)).map fun n => if n = 0 then 1 else 0
  | d + 1 => nextMultinomialRow limit (multinomialTable limit d)

private theorem multinomialTable_length (limit d : ℕ) : (multinomialTable limit d).length = limit + 1 := by
  cases d <;> simp [multinomialTable, nextMultinomialRow]

private theorem multinomialTable_get (limit d n : ℕ) (hn : n ≤ limit) :
    (multinomialTable limit d)[n]! = returnMultinomial d n := by
  induction d generalizing n with
  | zero =>
    rw [getElem!_pos _ _ (by rw [multinomialTable_length]; omega)]
    simp [multinomialTable, returnMultinomial]
  | succ d ih =>
    have hlen : ((multinomialTable limit d).take (n+1)).length = n+1 := by
      simp [multinomialTable_length, min_eq_left (show n+1 ≤ limit+1 by omega)]
    have hrow := nextFold_eq n 0 (((multinomialTable limit d).take (n+1)).reverse)
    rw [Nat.choose_zero_right, List.length_reverse, hlen] at hrow
    let next := nextMultinomialRow limit (multinomialTable limit d)
    have hn' : n < next.length := by simp [next, nextMultinomialRow]; omega
    change next[n]! = _
    rw [getElem!_pos next n hn']
    simp only [next, nextMultinomialRow, List.getElem_map, List.getElem_range, hrow, returnMultinomial]
    apply Finset.sum_congr rfl
    intro i hi
    have hil := Finset.mem_range.mp hi
    have hi' : i < (((multinomialTable limit d).take (n+1)).reverse).length := by simp [hlen, hil]
    rw [zero_add, getElem!_pos ((multinomialTable limit d).take (n+1)).reverse i hi',
      List.getElem_reverse, List.getElem_take]
    have he : ((multinomialTable limit d).take (n+1)).length - 1 - i = n - i := by
      rw [hlen]
      omega
    simp only [he]
    rw [← getElem!_pos (multinomialTable limit d) (n-i) (by rw [multinomialTable_length]; omega),
      ih (n-i) (by omega)]

private def momentNumerator (weight : ℕ → ℕ) : ℕ :=
  let counts := multinomialTable 160 10
  ((List.range 161).map fun n =>
    weight n * (chooseFast (2*n) n * counts[n]!) * 400^(160-n)).sum

private theorem partial_moment_eq (weight : ℕ → ℕ) :
    (∑ n ∈ Finset.range 161, (weight n : ℝ) * evenReturn n) =
      (momentNumerator weight : ℝ) / 400^160 := by
  rw [momentNumerator, sum_range_list, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n ≤ 160 := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  rw [multinomialTable_get 160 10 n hn', chooseFast_eq, evenReturn, walkMoment_even]
  push_cast
  rw [pow_mul, show (20 : ℝ)^2 = 400 by norm_num,
    show (400 : ℝ)^160 = 400^(160-n) * 400^n by rw [← pow_add]; congr 1; omega]
  field_simp

/- The interpreter supplies candidate rows. Each row equality is checked by reduction of the
same recurrence that is used in the proof of the return formula. -/
private def row1 : List Nat := eval% multinomialTable 160 1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row_eq_1 : multinomialTable 160 1 = row1 := by
  rfl

private def row2 : List Nat := eval% nextMultinomialRow 160 row1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row_eq_2 : multinomialTable 160 2 = row2 := by
  rw [multinomialTable, row_eq_1]
  rfl

private def row3 : List Nat := eval% nextMultinomialRow 160 row2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row_eq_3 : multinomialTable 160 3 = row3 := by
  rw [multinomialTable, row_eq_2]
  rfl

private def row4 : List Nat := eval% nextMultinomialRow 160 row3
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row_eq_4 : multinomialTable 160 4 = row4 := by
  rw [multinomialTable, row_eq_3]
  rfl

private def row5 : List Nat := eval% nextMultinomialRow 160 row4
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row_eq_5 : multinomialTable 160 5 = row5 := by
  rw [multinomialTable, row_eq_4]
  rfl

private def row6 : List Nat := eval% nextMultinomialRow 160 row5
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row_eq_6 : multinomialTable 160 6 = row6 := by
  rw [multinomialTable, row_eq_5]
  rfl

private def row7 : List Nat := eval% nextMultinomialRow 160 row6
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row_eq_7 : multinomialTable 160 7 = row7 := by
  rw [multinomialTable, row_eq_6]
  rfl

private def row8 : List Nat := eval% nextMultinomialRow 160 row7
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row_eq_8 : multinomialTable 160 8 = row8 := by
  rw [multinomialTable, row_eq_7]
  rfl

private def row9 : List Nat := eval% nextMultinomialRow 160 row8
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row_eq_9 : multinomialTable 160 9 = row9 := by
  rw [multinomialTable, row_eq_8]
  rfl

private def row10 : List Nat := eval% nextMultinomialRow 160 row9
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row_eq_10 : multinomialTable 160 10 = row10 := by
  rw [multinomialTable, row_eq_9]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem mass_numerator_bounds :
    10595437476492 * 400^160 <= momentNumerator (fun _ => 1) * 10^13 ∧
      momentNumerator (fun _ => 1) * 10^13 <= 10595437476493 * 400^160 := by
  rw [momentNumerator, row_eq_10]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem first_numerator_bound :
    momentNumerator (fun n => 2 * n) * 10^13 <= 1460636320326 * 400^160 := by
  rw [momentNumerator, row_eq_10]
  decide +kernel

private theorem partial_mass_bounds :
    (10595437476492 : ℝ)/10^13 ≤ (∑ n ∈ Finset.range 161, evenReturn n) ∧
      (∑ n ∈ Finset.range 161, evenReturn n) ≤ 10595437476493/10^13 := by
  have he := partial_moment_eq (fun _ => 1)
  simp only [Nat.cast_one, one_mul] at he
  rw [he]
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast mass_numerator_bounds.1
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast mass_numerator_bounds.2

private theorem partial_first_bound :
    (∑ n ∈ Finset.range 161, (2 * (n : ℝ)) * evenReturn n) ≤ 1460636320326/10^13 := by
  have h : (∑ n ∈ Finset.range 161, ((2 * n : ℕ) : ℝ) * evenReturn n) ≤ 1460636320326/10^13 := by
    rw [partial_moment_eq]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hn : ((momentNumerator (fun n => 2 * n) * 10^13 : ℕ) : ℝ) ≤ ↑(1460636320326 * 400^160 : ℕ) :=
      Nat.cast_le.mpr first_numerator_bound
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hn
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

private theorem power_tail_bound (k : ℕ) (hk : 1 < k) :
    (∑' n : ℕ, 1 / ((n + 161 : ℕ) : ℝ)^k) ≤ 1 / ((k - 1 : ℝ) * 160^(k-1)) := by
  let f (t : ℝ) := t ^ (-(k : ℝ))
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have ha : AntitoneOn f (Ici (160 : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [mem_Ici.mp hx]) hxy (by linarith)
  have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -(k : ℝ) < -1) (by norm_num : (0 : ℝ) < 160)
  have h := ha.tsum_comp_add_le_integral 160 hi (fun t ht => Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)
  change (∑' n : ℕ, f ((n + 160 + 1 : ℕ) : ℝ)) ≤ ∫ t in Ioi (160 : ℝ), f t at h
  have hval : (∫ t in Ioi (160 : ℝ), f t) = 1 / ((k - 1 : ℝ) * 160^(k-1)) := by
    unfold f
    rw [integral_Ioi_rpow_of_lt (by linarith : -(k : ℝ) < -1) (by norm_num : (0 : ℝ) < 160),
      show -(k : ℝ) + 1 = -((k - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, ← neg_sub, div_neg, neg_div, neg_neg]
    simp [div_eq_mul_inv, mul_comm]
  rw [hval] at h
  convert h using 1
  apply tsum_congr
  intro n
  simp [f, Real.rpow_neg (show (0 : ℝ) ≤ ((n + 160 + 1 : ℕ) : ℝ) by positivity),
    Real.rpow_natCast, one_div, show n + 160 + 1 = n + 161 by omega]

private theorem evenReturn_nonneg (n : ℕ) : 0 ≤ evenReturn n := by
  rw [evenReturn, walkMoment_even]
  positivity

private theorem evenReturn_tail (n : ℕ) :
    evenReturn (n + 161) ≤ 59 * (1 / ((n + 161 : ℕ) : ℝ)^5) := by
  simpa [evenReturn, div_eq_mul_inv] using walkMoment_tail_bound (n + 161) (by omega)

private theorem evenReturn_first_tail (n : ℕ) :
    (2 * ((n + 161 : ℕ) : ℝ)) * evenReturn (n + 161) ≤ 118 * (1 / ((n + 161 : ℕ) : ℝ)^4) := by
  have h := mul_le_mul_of_nonneg_left (evenReturn_tail n) (show (0 : ℝ) ≤ 2 * ((n + 161 : ℕ) : ℝ) by positivity)
  refine h.trans_eq ?_
  field_simp
  <;> ring

/-- [PROVED] The dimension-ten even return probabilities are summable. -/
theorem evenReturn_summable : Summable evenReturn := by
  apply (summable_nat_add_iff 161).mp
  exact Summable.of_nonneg_of_le (fun _ => evenReturn_nonneg _) evenReturn_tail
    (((summable_nat_add_iff 161).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 5))).mul_left _)

/-- [PROVED] The dimension-ten even return probabilities have a finite first moment. -/
theorem evenReturn_first_summable : Summable (fun n : ℕ => (2 * (n : ℝ)) * evenReturn n) := by
  apply (summable_nat_add_iff 161).mp
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (evenReturn_nonneg _)) evenReturn_first_tail
    (((summable_nat_add_iff 161).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4))).mul_left _)

/-- [PROVED] The return moments use the finite prefix through time 320 and the integrated
Gaussian bounds on the two tails. -/
theorem returnMoment_bounds :
    Summable evenReturn ∧ Summable (fun n : ℕ => (2 * (n : ℝ)) * evenReturn n) ∧
    (10595437476492 : ℝ)/10^13 ≤ (∑' n, evenReturn n) ∧
    (∑' n, evenReturn n) ≤ 10595437476493/10^13 + 59/(4 * 160^4) ∧
    (∑' n : ℕ, (2 * (n : ℝ)) * evenReturn n) ≤ 1460636320326/10^13 + 118/(3 * 160^3) := by
  have htail {k : ℕ} (hk : 1 < k) (f : ℕ → ℝ) (hf : Summable f) (C : ℝ) (hC : 0 ≤ C)
      (hle : ∀ n : ℕ, f (n + 161) ≤ C * (1 / ((n + 161 : ℕ) : ℝ)^k)) :
      (∑' n, f (n + 161)) ≤ C * (1 / ((k - 1 : ℝ) * 160^(k-1))) := by
    have hs := ((summable_nat_add_iff 161).mpr (Real.summable_one_div_nat_pow.mpr hk)).mul_left C
    exact (((summable_nat_add_iff 161).mpr hf).tsum_le_tsum hle hs).trans
      (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (power_tail_bound k hk) hC)
  refine ⟨evenReturn_summable, evenReturn_first_summable,
    partial_mass_bounds.1.trans (evenReturn_summable.sum_le_tsum _ (fun n _ => evenReturn_nonneg n)), ?_, ?_⟩
  · rw [← evenReturn_summable.sum_add_tsum_nat_add 161]
    have h := htail (k := 5) (by decide) evenReturn evenReturn_summable 59 (by norm_num) evenReturn_tail
    linarith [partial_mass_bounds.2]
  · rw [← evenReturn_first_summable.sum_add_tsum_nat_add 161]
    have h := htail (k := 4) (by decide) _ evenReturn_first_summable 118 (by norm_num) evenReturn_first_tail
    linarith [partial_first_bound]

/-! ## Short closed-walk enumeration -/

namespace ShortWalks

/-- A signed direction encoded by its coordinate and the sign bit. -/
abbrev StepCode := Fin dd × Bool

/-- Apply a signed direction to a list of coordinate entries. -/
def moveList (p : List ℤ) (step : StepCode) : List ℤ :=
  p.modify step.1.val (fun a => a + if step.2 then 1 else -1)

/-- The simplicity or cyclic nonbacktracking test for a completed word. -/
def fastGeometry (simple : Bool) (w : List StepCode) : Bool :=
  if simple then decide (w.dropLast.scanl moveList (List.replicate dd 0)).Nodup
  else decide ((w.getLast?.toList ++ w).IsChain (fun a b => a ≠ (b.1, !b.2)))

/-- The corresponding test for a proper prefix of a word. -/
def fastPrefix (simple : Bool) (w : List StepCode) : Bool :=
  if simple then decide (w.scanl moveList (List.replicate dd 0)).Nodup
  else decide (w.IsChain (fun a b => a ≠ (b.1, !b.2)))

/-- Update the sum of absolute coordinate entries after one signed step. -/
def moveNorm (p : List ℤ) (s : StepCode) (norm : ℕ) : ℕ :=
  let a := p[s.1.val]!
  norm - a.natAbs + (a + if s.2 then 1 else -1).natAbs

/-- Count extensions using one representative for the first visit to a coordinate. -/
def countShortFast (simple : Bool) : ℕ → ℕ → List StepCode → List ℤ → ℕ → ℕ
  | 0, _, w, _, r => if r == 0 && fastGeometry simple w then 1 else 0
  | n+1, u, w, p, r =>
    if fastPrefix simple w = false ∨ n+1 < r then 0 else
      ((List.finRange dd).map fun i => if i.val < u then
          countShortFast simple n u (w ++ [(i, true)]) (moveList p (i, true)) (moveNorm p (i, true) r) +
            countShortFast simple n u (w ++ [(i, false)]) (moveList p (i, false)) (moveNorm p (i, false) r)
        else 0).sum +
      if h : u < dd then
        let a : StepCode := (⟨u,h⟩, true)
        2 * (dd-u) * countShortFast simple n (u+1) (w ++ [a]) (moveList p a) (moveNorm p a r)
      else 0

/-- Run the finite signed-coordinate enumeration from the origin. -/
def shortCount (simple : Bool) (n : ℕ) : ℕ :=
  countShortFast simple n 0 [] (List.replicate dd 0) 0

/- Integer encoding for the finite signed-coordinate search. -/

private def pack (base : ℤ) : List ℤ → ℤ
  | [] => 0
  | z :: zs => z + base * pack base zs

private def codeDirection (base : ℤ) (s : StepCode) : ℤ :=
  (if s.2 then 1 else -1) * base ^ s.1.val

private def packedVertices (w : List StepCode) : List ℤ :=
  (w.map (codeDirection (2 * (w.length : ℤ) + 1))).scanl (· + ·) 0

private def packedGeometry (simple : Bool) (w : List StepCode) : Bool :=
  if simple then decide (packedVertices w.dropLast).Nodup
  else fastGeometry false w

private def packedPrefix (simple : Bool) (w : List StepCode) : Bool :=
  if simple then decide (packedVertices w).Nodup
  else fastPrefix false w

private def packedDistance (base offset p : ℤ) (r : ℕ) (s : StepCode) : ℕ :=
  let a := (p / base ^ s.1.val) % base - offset
  r - a.natAbs + (a + if s.2 then 1 else -1).natAbs

/- Normalize the scalar state before branching so reduction can reuse it at each child. -/
private def withNat (r : ℕ) (f : ℕ → α) : α :=
  match r with
  | 0 => f 0
  | r + 1 => f (r + 1)

private def withInt (p : ℤ) (f : ℤ → α) : α :=
  match p with
  | .ofNat r => withNat r (fun r => f (.ofNat r))
  | .negSucc r => withNat r (fun r => f (.negSucc r))

private theorem withNat_eq (r : ℕ) (f : ℕ → α) : withNat r f = f r := by cases r <;> rfl

private theorem withInt_eq (p : ℤ) (f : ℤ → α) : withInt p f = f p := by cases p <;> simp [withInt, withNat_eq]

private def packedCompletions (simple : Bool) (base offset : ℤ) : ℕ → ℕ → List StepCode → ℤ → ℕ → ℕ
  | 0, _, w, _, r => if r == 0 && packedGeometry simple w then 1 else 0
  | n+1, u, w, p, r =>
    withNat r fun r =>
      if packedPrefix simple w = false ∨ n+1 < r then 0 else
        withInt p fun p =>
          ((List.finRange dd).map fun i => if i.val < u then
              packedCompletions simple base offset n u (w ++ [(i, true)])
                (p + codeDirection base (i, true)) (packedDistance base offset p r (i, true)) +
              packedCompletions simple base offset n u (w ++ [(i, false)])
                (p + codeDirection base (i, false)) (packedDistance base offset p r (i, false))
            else 0).sum +
          if h : u < dd then
            let a : StepCode := (⟨u,h⟩, true)
            2 * (dd-u) * packedCompletions simple base offset n (u+1) (w ++ [a])
              (p + codeDirection base a) (packedDistance base offset p r a)
          else 0

private def packedCount (simple : Bool) (n : ℕ) : ℕ :=
  let offset : ℤ := n + 1
  let base : ℤ := 2 * offset + 1
  packedCompletions simple base offset n 0 [] (pack base (List.replicate dd offset)) 0

private def coordinateBounds (m : ℕ) (p : List ℤ) : Prop :=
  p.length = dd ∧ ∀ a ∈ p, -(m : ℤ) ≤ a ∧ a ≤ (m : ℤ)

private theorem pack_inj {base : ℤ} {m : ℕ} (hb : 2 * (m : ℤ) < base)
    {p q : List ℤ} (hlen : p.length = q.length)
    (hp : ∀ a ∈ p, -(m : ℤ) ≤ a ∧ a ≤ (m : ℤ))
    (hq : ∀ a ∈ q, -(m : ℤ) ≤ a ∧ a ≤ (m : ℤ))
    (he : pack base p = pack base q) : p = q := by
  induction p generalizing q with
  | nil => simpa using hlen.symm
  | cons a p ih =>
    rcases q with _ | ⟨b, q⟩
    · simp at hlen
    have ha := hp a (by simp)
    have hc := hq b (by simp)
    simp only [pack] at he
    have hpos : 0 ≤ base := by
      have hm : (0 : ℤ) ≤ m := by positivity
      omega
    have h (u v : ℤ) (h : u < v) : base ≤ base * (v-u) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ v-u by omega) hpos
    have hb' : pack base p = pack base q := by
      rcases lt_trichotomy (pack base p) (pack base q) with hlt | heq | hgt
      · have hb := h _ _ hlt
        rw [mul_sub] at hb
        omega
      · exact heq
      · have hb := h _ _ hgt
        rw [mul_sub] at hb
        omega
    have hab : a = b := by rw [hb'] at he; omega
    exact congrArg₂ List.cons hab (ih (by simpa using hlen) (fun z hz => hp z (List.mem_cons_of_mem _ hz))
      (fun z hz => hq z (List.mem_cons_of_mem _ hz)) hb')

private theorem pack_modify (base : ℤ) (p : List ℤ) (i : ℕ) (h : i < p.length) (b : ℤ) :
    pack base (p.modify i (· + b)) = pack base p + b * base^i := by
  induction p generalizing i with
  | nil => simp at h
  | cons a p ih =>
    cases i with
    | zero => simp [pack, add_assoc, add_comm, add_left_comm]
    | succ i =>
      rw [List.modify_succ_cons, pack, pack, ih i (by simpa using h), pow_succ]
      ring

private theorem pack_origin (base : ℤ) (m : ℕ) :
    pack base (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, pack, ih]

private theorem scan_pack (base : ℤ) (w : List StepCode) (p : List ℤ) (hp : p.length = dd) :
    (w.scanl moveList p).map (pack base) =
      (w.map fun s => (if s.2 then 1 else -1) * base ^ s.1.val).scanl (· + ·) (pack base p) := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    have hlt : s.1.val < p.length := by rw [hp]; exact s.1.isLt
    simp only [List.scanl_cons, List.map_cons]
    rw [ih _ (by simp [moveList, hp]), moveList, pack_modify base p s.1.val hlt]

private theorem move_coordinateBounds {m : ℕ} {p : List ℤ} (hp : coordinateBounds m p)
    (s : StepCode) : coordinateBounds (m + 1) (moveList p s) := by
  refine ⟨by simp [moveList, hp.1], ?_⟩
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have hi' : i < p.length := by simpa [moveList] using hi
  have hb := hp.2 p[i] (List.getElem_mem (l := p) hi')
  simp only [moveList, List.getElem_modify]
  have hsign : -(1 : ℤ) ≤ (if s.2 then 1 else -1) ∧ (if s.2 then (1 : ℤ) else -1) ≤ 1 := by
    split <;> decide
  split <;> push_cast <;> omega

private theorem scan_coordinateBounds (w : List StepCode) {m : ℕ} {p : List ℤ} (hp : coordinateBounds m p) :
    ∀ q ∈ w.scanl moveList p, coordinateBounds (m + w.length) q := by
  induction w generalizing p m with
  | nil => simpa using hp
  | cons s w ih =>
    intro q hq
    rw [List.scanl_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · refine ⟨hp.1, fun a ha => ?_⟩
      have hb := hp.2 a ha
      push_cast
      omega
    · simpa only [List.length_cons, show m + 1 + w.length = m + (w.length + 1) by omega] using
        ih (move_coordinateBounds hp s) q hq

private theorem nodup_map_iff_of_local_inj {α β : Type*} (f : α → β) (l : List α)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup ↔ l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons, List.nodup_cons,
      ih (fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    constructor
    · rintro ⟨hn, hl⟩
      exact ⟨fun ha => hn (List.mem_map_of_mem ha), hl⟩
    · rintro ⟨hn, hl⟩
      refine ⟨fun ha => ?_, hl⟩
      obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
      exact hn ((hf a (by simp) b (List.mem_cons_of_mem _ hb) he.symm).symm ▸ hb)

/-- [PROVED] The vertex encoding preserves the distinctness test for the full input word. -/
private theorem packedVertices_nodup (w : List StepCode) :
    (packedVertices w).Nodup ↔ (w.scanl moveList (List.replicate dd 0)).Nodup := by
  let base : ℤ := 2 * (w.length : ℤ) + 1
  let path := w.scanl moveList (List.replicate dd 0)
  have hp : coordinateBounds 0 (List.replicate dd 0) := by
    simp [coordinateBounds]
  have h (p) (hp' : p ∈ path) : coordinateBounds w.length p := by
    simpa only [Nat.zero_add] using scan_coordinateBounds w hp p hp'
  have hmap : path.map (pack base) = packedVertices w := by
    change path.map (pack base) =
      (w.map fun s => (if s.2 then 1 else -1) * base ^ s.1.val).scanl (· + ·) 0
    simpa only [pack_origin, path] using scan_pack base w (List.replicate dd 0) (by simp)
  rw [← hmap]
  exact nodup_map_iff_of_local_inj _ _ fun p hp' q hq' he =>
    pack_inj (by dsimp [base]; omega) ((h p hp').1.trans (h q hq').1.symm)
      (h p hp').2 (h q hq').2 he

private def shifted (offset : ℤ) (p : List ℤ) : List ℤ := p.map (· + offset)

private theorem pack_shifted_modify (base offset : ℤ) (p : List ℤ) (i : ℕ) (h : i < p.length) (b : ℤ) :
    pack base (shifted offset (p.modify i (· + b))) =
      pack base (shifted offset p) + b * base^i := by
  induction p generalizing i with
  | nil => simp at h
  | cons a p ih =>
    cases i with
    | zero => simp [shifted, pack, add_assoc, add_comm, add_left_comm]
    | succ i =>
      simp only [shifted, List.modify_succ_cons, List.map_cons, pack, pow_succ]
      have he := ih i (by simpa using h)
      unfold shifted at he
      rw [he]
      ring

private theorem digit_pack (base : ℤ) (hb : 0 < base) (p : List ℤ)
    (hp : ∀ a ∈ p, 0 ≤ a ∧ a < base) (i : ℕ) (hi : i < p.length) :
    (pack base p / base^i) % base = p[i] := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a p ih =>
    have ha := hp a (by simp)
    cases i with
    | zero =>
      simp only [pow_zero, Int.ediv_one, pack, Int.add_mul_emod_self_left, List.getElem_cons_zero]
      exact Int.emod_eq_of_lt ha.1 ha.2
    | succ i =>
      rw [pack, pow_succ', ← Int.ediv_ediv_of_nonneg hb.le, Int.add_mul_ediv_left _ _ hb.ne',
        Int.ediv_eq_zero_of_lt ha.1 ha.2, zero_add]
      exact ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)) i (by simpa using hi)

private theorem packedGeometry_eq (simple : Bool) (w : List StepCode) :
    packedGeometry simple w = fastGeometry simple w := by
  cases simple <;> simp [packedGeometry, fastGeometry, packedVertices_nodup]

private theorem packedPrefix_eq (simple : Bool) (w : List StepCode) :
    packedPrefix simple w = fastPrefix simple w := by
  cases simple <;> simp [packedPrefix, fastPrefix, packedVertices_nodup]

private theorem packed_correct (simple : Bool) (base offset : ℤ) (n u r m : ℕ) (w : List StepCode)
    (p : List ℤ) (hp : coordinateBounds m p)
    (ho : ((m+n : ℕ) : ℤ) ≤ offset) (hb : 2*offset < base) :
    packedCompletions simple base offset n u w (pack base (shifted offset p)) r =
      countShortFast simple n u w p r := by
  induction n generalizing u r m w p with
  | zero => simp only [packedCompletions, countShortFast, packedGeometry_eq]
  | succ n ih =>
    simp only [packedCompletions, withNat_eq, withInt_eq, countShortFast, packedPrefix_eq]
    have hpos : 0 < base := by
      have hm : (0 : ℤ) ≤ ((m+n+1 : ℕ) : ℤ) := by positivity
      omega
    have hp' : ∀ z ∈ shifted offset p, 0 ≤ z ∧ z < base := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      have h := hp.2 a ha
      have hm : (m : ℤ) ≤ offset := by push_cast at ho; omega
      omega
    have h (s : StepCode) (k : ℕ) :
        packedCompletions simple base offset n k (w ++ [s])
          (pack base (shifted offset p) + codeDirection base s)
          (packedDistance base offset (pack base (shifted offset p)) r s) =
          countShortFast simple n k (w ++ [s]) (moveList p s) (moveNorm p s r) := by
      have hs : s.1.val < p.length := by rw [hp.1]; exact s.1.isLt
      have hs' : s.1.val < (shifted offset p).length := by simpa [shifted] using hs
      have hd : packedDistance base offset (pack base (shifted offset p)) r s = moveNorm p s r := by
        unfold packedDistance moveNorm
        rw [digit_pack base hpos _ hp' s.1.val hs']
        simp only [shifted, List.getElem_map, add_sub_cancel_right, getElem!_pos p s.1.val hs]
      have hmove : pack base (shifted offset (moveList p s)) =
          pack base (shifted offset p) + codeDirection base s :=
        pack_shifted_modify _ _ _ _ hs _
      rw [← hmove, hd]
      exact ih k (moveNorm p s r) (m+1) (w ++ [s]) (moveList p s)
        (move_coordinateBounds hp s) (by push_cast at ho ⊢; omega)
    simp only [h]

private theorem packedCount_eq (simple : Bool) (n : ℕ) : packedCount simple n = shortCount simple n := by
  unfold packedCount shortCount
  let offset : ℤ := n + 1
  let base : ℤ := 2 * offset + 1
  have he : List.replicate dd offset = shifted offset (List.replicate dd 0) := by
    simp [shifted]
  change packedCompletions simple base offset n 0 [] (pack base (List.replicate dd offset)) 0 = _
  rw [he]
  apply packed_correct (m := 0)
  · simp [coordinateBounds]
  · dsimp [offset]
    push_cast
    omega
  · dsimp [base]
    omega


/- Track the previous vertices while branching, so each extension needs only one membership test. -/

private def originCode (base offset : ℤ) := pack base (List.replicate dd offset)

private def pathCode (base offset : ℤ) (w : List StepCode) :=
  (w.map (codeDirection base)).scanl (· + ·) (originCode base offset)

private def endpointCode (base offset : ℤ) (w : List StepCode) :=
  (w.map (codeDirection base)).foldl (· + ·) (originCode base offset)

private def previousCodes (base offset : ℤ) (w : List StepCode) :=
  (pathCode base offset w).dropLast.reverse

private theorem pathCode_snoc (base offset : ℤ) (w : List StepCode) (s : StepCode) :
    pathCode base offset (w ++ [s]) = pathCode base offset w ++ [endpointCode base offset w + codeDirection base s] := by
  simp [pathCode, endpointCode, List.scanl_append]

private theorem pathCode_split (base offset : ℤ) (w : List StepCode) :
    pathCode base offset w = (previousCodes base offset w).reverse ++ [endpointCode base offset w] := by
  unfold pathCode previousCodes endpointCode
  have hne : (w.map (codeDirection base)).scanl (· + ·) (originCode base offset) ≠ [] := by simp
  rw [List.reverse_reverse, ← List.getLast_scanl hne]
  exact (List.dropLast_concat_getLast hne).symm

private theorem previousCodes_snoc (base offset : ℤ) (w : List StepCode) (s : StepCode) :
    previousCodes base offset (w ++ [s]) = endpointCode base offset w :: previousCodes base offset w := by
  unfold previousCodes
  rw [pathCode_snoc, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil,
    pathCode_split, List.reverse_append]
  simp

private theorem codeScan_translate (a b : ℤ) (l : List ℤ) :
    l.scanl (· + ·) (a+b) = (l.scanl (· + ·) b).map (a+·) := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih => simp only [List.scanl_cons, List.map_cons, add_assoc, ih]

private theorem pathCode_nodup (base offset : ℤ) (w : List StepCode) (hb : 2 * (w.length : ℤ) < base) :
    (pathCode base offset w).Nodup ↔ (packedVertices w).Nodup := by
  let path := w.scanl moveList (List.replicate dd 0)
  have h0 : coordinateBounds 0 (List.replicate dd 0) := by simp [coordinateBounds]
  have h (p) (hp : p ∈ path) : coordinateBounds w.length p := by
    simpa only [Nat.zero_add] using scan_coordinateBounds w h0 p hp
  have he : pathCode base offset w = (path.map (pack base)).map (originCode base offset + ·) := by
    have hs := scan_pack base w (List.replicate dd 0) (by simp)
    rw [pack_origin] at hs
    unfold pathCode
    nth_rw 1 [← add_zero (originCode base offset)]
    rw [codeScan_translate, ← show path.map (pack base) = (w.map (codeDirection base)).scanl (· + ·) 0 from hs]
  rw [he, packedVertices_nodup, ← show path = _ from rfl]
  refine (nodup_map_iff_of_local_inj _ _ (fun a _ b _ hab => add_left_cancel hab)).trans ?_
  exact nodup_map_iff_of_local_inj _ _ fun p hp q hq he =>
    pack_inj hb ((h p hp).1.trans (h q hq).1.symm) (h p hp).2 (h q hq).2 he

private theorem pathCode_prefix_eq (base offset : ℤ) (w : List StepCode) (hb : 2 * (w.length : ℤ) < base)
    (hn : (previousCodes base offset w).Nodup) :
    packedPrefix true w = !(previousCodes base offset w).contains (endpointCode base offset w) := by
  have h := pathCode_nodup base offset w hb
  rw [pathCode_split, ← List.reverse_cons, List.nodup_reverse, List.nodup_cons] at h
  simp [packedPrefix, ← h, hn]

private theorem pathCode_geometry (base offset : ℤ) (w : List StepCode) (hb : 2 * (w.length : ℤ) < base)
    (hn : (previousCodes base offset w).Nodup) : packedGeometry true w = true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w s =>
    have hbw : 2 * (w.length : ℤ) < base := by simp at hb; omega
    have h := pathCode_nodup base offset w hbw
    have hprev : previousCodes base offset (w ++ [s]) = (pathCode base offset w).reverse := by
      simp [previousCodes, pathCode_snoc]
    rw [hprev, List.nodup_reverse, h] at hn
    simp [packedGeometry, hn]

private def simpleCompletions (base offset : ℤ) : ℕ → ℕ → ℤ → ℕ → List ℤ → ℕ
  | 0, _, _, r, _ => if r == 0 then 1 else 0
  | n+1, u, p, r, seen =>
    withNat r fun r =>
      if n+1 < r then 0 else
        withInt p fun p =>
          if seen.contains p then 0 else
            ((List.finRange dd).map fun i => if i.val < u then
                simpleCompletions base offset n u
                  (p + codeDirection base (i, true)) (packedDistance base offset p r (i, true)) (p :: seen) +
                simpleCompletions base offset n u
                  (p + codeDirection base (i, false)) (packedDistance base offset p r (i, false)) (p :: seen)
              else 0).sum +
            if h : u < dd then
              let a : StepCode := (⟨u,h⟩, true)
              2 * (dd-u) * simpleCompletions base offset n (u+1)
                (p + codeDirection base a) (packedDistance base offset p r a) (p :: seen)
            else 0

private theorem simpleCompletions_eq (base offset : ℤ) (n u r : ℕ) (w : List StepCode)
    (hb : 2 * ((w.length + n : ℕ) : ℤ) < base) (hn : (previousCodes base offset w).Nodup) :
    simpleCompletions base offset n u (endpointCode base offset w) r (previousCodes base offset w) =
      packedCompletions true base offset n u w (endpointCode base offset w) r := by
  have hbw : 2 * (w.length : ℤ) < base := by push_cast at hb; omega
  induction n generalizing u r w with
  | zero => simp [simpleCompletions, packedCompletions, pathCode_geometry base offset w hbw hn]
  | succ n ih =>
    simp only [simpleCompletions, packedCompletions, withNat_eq, withInt_eq, pathCode_prefix_eq base offset w hbw hn]
    by_cases hr : n + 1 < r
    · simp [hr]
    · by_cases hmem : endpointCode base offset w ∈ previousCodes base offset w
      · simp [hr, List.contains_eq_mem, hmem]
      · have he (s : StepCode) (k : ℕ) :
            simpleCompletions base offset n k (endpointCode base offset w + codeDirection base s)
              (packedDistance base offset (endpointCode base offset w) r s)
              (endpointCode base offset w :: previousCodes base offset w) =
            packedCompletions true base offset n k (w ++ [s]) (endpointCode base offset w + codeDirection base s)
              (packedDistance base offset (endpointCode base offset w) r s) := by
          have hlen : 2 * (((w ++ [s]).length + n : ℕ) : ℤ) < base := by simp at hb ⊢; omega
          have hlen' : 2 * ((w ++ [s]).length : ℤ) < base := by push_cast at hlen; omega
          have hv : (previousCodes base offset (w ++ [s])).Nodup := by
            rw [previousCodes_snoc, List.nodup_cons]
            exact ⟨hmem, hn⟩
          simpa only [previousCodes_snoc, endpointCode, List.map_append, List.foldl_append,
            List.map_singleton, List.foldl_cons, List.foldl_nil] using
            ih k (packedDistance base offset (endpointCode base offset w) r s) (w ++ [s]) hlen hv hlen'
        simp [hr, List.contains_eq_mem, hmem, he]

private def simplePackedCount (n : ℕ) : ℕ :=
  let offset : ℤ := n + 1
  let base : ℤ := 2 * offset + 1
  simpleCompletions base offset n 0 (originCode base offset) 0 []

private theorem simplePackedCount_eq (n : ℕ) : simplePackedCount n = shortCount true n := by
  rw [← packedCount_eq]
  unfold simplePackedCount packedCount
  exact simpleCompletions_eq _ _ n 0 0 [] (by simp) (by simp [previousCodes, pathCode])

/- Each closed count is evaluated by the Lean kernel. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem eval_true_4 : shortCount true 4 = 360 :=
  (simplePackedCount_eq 4).symm.trans (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem eval_true_6 : shortCount true 6 = 24120 :=
  (simplePackedCount_eq 6).symm.trans (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem eval_true_8 : shortCount true 8 = 2539440 :=
  (simplePackedCount_eq 8).symm.trans (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem eval_true_10 : shortCount true 10 = 342768240 :=
  (simplePackedCount_eq 10).symm.trans (by decide +kernel)

/-- [PROVED] The finite enumeration for the four short simple lengths. -/
theorem simple_values :
    shortCount true 4 = 360 ∧
    shortCount true 6 = 24120 ∧
    shortCount true 8 = 2539440 ∧
    shortCount true 10 = 342768240 :=
  ⟨eval_true_4, eval_true_6, eval_true_8, eval_true_10⟩

end ShortWalks

end MSF10.PolygonBudget
