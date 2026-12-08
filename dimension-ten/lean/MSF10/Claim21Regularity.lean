import MSF10.Claim21Moments
import MSF10.Claim20Arithmetic
import MSF10.NormCompare
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Analytic.Uniqueness

/-! Fourier regularity of the critical lace quotient in `claim21`. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open WP2 (Site)
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

open private phase_add_single from MSF10.FourierTheorems
open private ae_mem_torus_punctured character_add character_continuous character_neg character_norm
  conv_comm torusMeasure_eq from MSF10.OdeBlock
open private boxMeasure periodMeasure periodBox continuous_integrable_box from MSF10.PolygonBudget
open private frequency_finrank from MSF10.Summability
open private HasMoment fourierReal_tsum_cos fourier_axis_deriv cosDerivTerm
  from MSF10.Continuation
open private inverseFourier_real_eq from MSF10.Continuation
open private conv_symmetric J_symmetric signedEquiv from MSF10.Continuation
open private J_nonneg J_summable J_sum from MSF10.OdeBlock
open private source_pc_pos from MSF10.FiniteSource
open private spreadLaw_probability from MSF.Highdim.ProofForestLower
open private unitSteps tau_nonneg from MSF10.Subcritical

attribute [local instance] spreadLaw_probability

private abbrev radius (x : Site dd) : ℝ := 1 + latticeNorm x

private theorem one_le_radius (x : Site dd) : 1 ≤ radius x :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

private theorem radius_pos (x : Site dd) : 0 < radius x :=
  zero_lt_one.trans_le (one_le_radius x)

private theorem radius_nonneg (x : Site dd) : 0 ≤ radius x := (radius_pos x).le

private theorem radius_zero : radius (0 : Site dd) = 1 := by simp [latticeNorm]

private theorem latticeNorm_toLp (x : Site dd) :
    ‖(WithLp.toLp 2 (fun i => (x i : ℝ)) : EuclideanSpace ℝ (Fin dd))‖ = latticeNorm x := by
  simp [EuclideanSpace.norm_eq, latticeNorm, Real.norm_eq_abs]

private theorem radius_add_le (x a : Site dd) : radius (x + a) ≤ radius x + latticeNorm a := by
  change 1 + latticeNorm (x + a) ≤ 1 + latticeNorm x + latticeNorm a
  rw [← latticeNorm_toLp x, ← latticeNorm_toLp a, ← latticeNorm_toLp (x + a), add_assoc]
  apply add_le_add_right
  rw [show (fun i => ((x + a) i : ℝ)) = (fun i => (x i : ℝ)) + (fun i => (a i : ℝ)) from
    funext fun i => Int.cast_add (x i) (a i), WithLp.toLp_add]
  exact norm_add_le _ _

private theorem radius_sub_bound (x a : Site dd) :
    radius x ≤ radius a * radius (x - a) := by
  calc
    radius x = radius (x - a + a) := by rw [sub_add_cancel]
    _ ≤ radius (x - a) + latticeNorm a := radius_add_le _ _
    _ ≤ radius a * radius (x - a) := by
      change _ ≤ (1 + latticeNorm a) * radius (x - a)
      rw [add_mul, one_mul]
      exact add_le_add_right (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_radius _)) _

private theorem abs_stepKernel_le (lace : Site dd → ℝ) (x : Site dd) :
    |Hara.stepKernel lace x| ≤ |pc| * ∑ a ∈ unitSteps dd, |Hara.numerator lace (x - a)| := by
  rw [Hara.stepKernel, conv_comm, conv_J_eq_sum, ← mul_assoc,
    show (20 * pc) * (1 / 20) = pc by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)

private theorem numerator_decay {lace : Site dd → ℝ} {C : ℝ} (n : ℕ)
    (h : ∀ x, |lace x| ≤ C / radius x ^ n) (x : Site dd) :
    |Hara.numerator lace x| ≤ (C + 1) / radius x ^ n := by
  by_cases hx : x = 0
  · subst x
    rw [Hara.numerator, ite_eq_left rfl, radius_zero, one_pow, div_one]
    refine (abs_add_le _ _).trans ?_
    simpa [radius_zero, add_comm] using add_le_add_left (h 0) 1
  · rw [Hara.numerator, ite_eq_right hx, zero_add]
    exact (h x).trans (div_le_div_of_nonneg_right (by linarith) (pow_nonneg (radius_nonneg x) _))

private theorem stepKernel_decay {lace : Site dd → ℝ} {C : ℝ} (n : ℕ)
    (h : ∀ x, |Hara.numerator lace x| ≤ C / radius x ^ n) (x : Site dd) :
    |Hara.stepKernel lace x| ≤ (|pc| * ∑ a ∈ unitSteps dd, radius a ^ n * C) / radius x ^ n := by
  apply (le_div_iff₀ (pow_pos (radius_pos x) _)).mpr
  calc
    _ ≤ (|pc| * ∑ a ∈ unitSteps dd, |Hara.numerator lace (x - a)|) * radius x ^ n :=
      mul_le_mul_of_nonneg_right (abs_stepKernel_le _ _) (pow_nonneg (radius_nonneg x) _)
    _ = |pc| * ∑ a ∈ unitSteps dd, |Hara.numerator lace (x - a)| * radius x ^ n := by
      rw [mul_assoc, Finset.sum_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (abs_nonneg _)
      have H := pow_le_pow_left₀ (radius_nonneg x) (radius_sub_bound x a) n
      rw [mul_pow] at H
      calc
        _ ≤ |Hara.numerator lace (x - a)| * (radius a ^ n * radius (x - a) ^ n) :=
          mul_le_mul_of_nonneg_left H (abs_nonneg _)
        _ = radius a ^ n * (|Hara.numerator lace (x - a)| * radius (x - a) ^ n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((le_div_iff₀ (pow_pos (radius_pos _) _)).mp (h (x - a))) (pow_nonneg (radius_nonneg _) _)

private theorem summable_radius_twelve_square {f : Site dd → ℝ} {C : ℝ}
    (h : Summable (fun x => radius x * |f x|)) (hf : ∀ x, |f x| ≤ C / radius x ^ 11) :
    Summable (fun x => radius x ^ 12 * |f x| ^ 2) := by
  refine (h.mul_left C).of_nonneg_of_le (fun x =>
    mul_nonneg (pow_nonneg (radius_nonneg x) _) (sq_nonneg _)) fun x => ?_
  calc
    _ = (|f x| * radius x ^ 11) * (radius x * |f x|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (pow_pos (radius_pos x) _)).mp (hf x)) (mul_nonneg (radius_nonneg x) (abs_nonneg _))

private theorem summable_radius_numerator (n : ℕ) {lace : Site dd → ℝ}
    (h : Summable (fun x => radius x ^ n * |lace x|)) :
    Summable (fun x => radius x ^ n * |Hara.numerator lace x|) := by
  have hδ : Summable (fun x : Site dd => if x = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq _ _).summable
  refine (hδ.add h).of_nonneg_of_le
    (fun x => mul_nonneg (pow_nonneg (radius_nonneg x) _) (abs_nonneg _)) fun x => ?_
  by_cases hx : x = 0
  · subst x
    simpa [Hara.numerator, radius_zero] using abs_add_le (1 : ℝ) (lace 0)
  · simp [Hara.numerator, hx]

private theorem summable_radius_stepKernel (n : ℕ) {lace : Site dd → ℝ}
    (h : Summable (fun x => radius x ^ n * |Hara.numerator lace x|)) :
    Summable (fun x => radius x ^ n * |Hara.stepKernel lace x|) := by
  have hshift (a : Site dd) : Summable (fun x =>
      radius a ^ n * (radius (x - a) ^ n * |Hara.numerator lace (x - a)|)) :=
    ((Equiv.subRight a).summable_iff.mpr h).mul_left _
  refine ((summable_sum (s := unitSteps dd) fun a _ => hshift a).mul_left |pc|).of_nonneg_of_le
    (fun x => mul_nonneg (pow_nonneg (radius_nonneg x) _) (abs_nonneg _)) fun x => ?_
  calc
    _ ≤ radius x ^ n * (|pc| * ∑ a ∈ unitSteps dd, |Hara.numerator lace (x - a)|) :=
      mul_le_mul_of_nonneg_left (abs_stepKernel_le lace x) (pow_nonneg (radius_nonneg x) _)
    _ = |pc| * ∑ a ∈ unitSteps dd, radius x ^ n * |Hara.numerator lace (x - a)| := by
      rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (abs_nonneg _)
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (radius_pos x).le (radius_sub_bound x a) n) (abs_nonneg _)

private theorem summable_radius_le {f : Site dd → ℝ} {n m : ℕ} (hn : n ≤ m)
    (h : Summable (fun x => radius x ^ m * |f x|)) :
    Summable (fun x => radius x ^ n * |f x|) :=
  h.of_nonneg_of_le (fun x => mul_nonneg (pow_nonneg (radius_nonneg x) _) (abs_nonneg _)) fun x =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_radius x) hn) (abs_nonneg _)

private theorem hasMoment_of_radius_five {f : Site dd → ℝ}
    (h : Summable (fun x => radius x ^ 5 * |f x|)) : HasMoment f := by
  refine ⟨?_, ?_⟩
  · simpa only [pow_zero, one_mul] using summable_radius_le (Nat.zero_le 5) h
  · refine (summable_radius_le (by decide : 2 ≤ 5) h).of_nonneg_of_le (fun _ => by
      unfold normsq
      positivity) fun x => ?_
    rw [← show latticeNorm x ^ 2 = normsq x from Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left zero_le_one) _) (abs_nonneg _)

private theorem fourierReal_periodic {f : Site dd → ℝ} (hf : Summable (fun x => |f x|)) :
    TorusPeriodic (fourierReal f) := by
  intro i k
  rw [fourierReal_tsum_cos hf, fourierReal_tsum_cos hf]
  refine tsum_congr fun x => ?_
  rw [phase_add_single, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]

private def phaseMap (x : Site dd) : Frequency →L[ℝ] ℝ :=
  ∑ i : Fin dd, (x i : ℝ) • ContinuousLinearMap.proj i

private theorem phaseMap_apply (x : Site dd) (k : Frequency) : phaseMap x k = phase k x := by
  simp [phaseMap, phase, mul_comm]

private theorem norm_phaseMap_le (x : Site dd) : ‖phaseMap x‖ ≤ 10 * radius x := by
  have hproj (i : Fin dd) : ‖(ContinuousLinearMap.proj i : Frequency →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun k => by
      simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm k i
  calc
    _ ≤ ∑ i : Fin dd, ‖(x i : ℝ) • (ContinuousLinearMap.proj i : Frequency →L[ℝ] ℝ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin dd, radius x := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hcoord := abs_coord_le_latticeNorm x i
      rw [Nat.cast_natAbs, Int.cast_abs] at hcoord
      exact (mul_le_of_le_one_right (abs_nonneg _) (hproj i)).trans
        (hcoord.trans (le_add_of_nonneg_left zero_le_one))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, dd, nsmul_eq_mul, Nat.cast_ofNat]

private theorem fourierReal_contDiff_and_bound {f : Site dd → ℝ}
    (h : Summable (fun x => radius x ^ 5 * |f x|)) :
    ContDiff ℝ 5 (fourierReal f) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ j ≤ 5, ∀ k, ‖iteratedFDeriv ℝ j (fourierReal f) k‖ ≤ C := by
  let term (x : Site dd) (k : Frequency) := f x • Real.cos (phaseMap x k)
  let majorant (j : ℕ) (x : Site dd) := (10 * radius x) ^ j * |f x|
  have hterm (x : Site dd) : ContDiff ℝ ⊤ (term x) :=
    (Real.contDiff_cos.comp (phaseMap x).contDiff).const_smul _
  have hsum (j : ℕ) (hj : (j : ℕ∞) ≤ 5) : Summable (majorant j) := by
    have h' : j ≤ 5 := by exact_mod_cast hj
    simpa only [majorant, mul_pow, mul_assoc] using (summable_radius_le h' h).mul_left ((10 : ℝ) ^ j)
  have hbound (j : ℕ) (x : Site dd) (k : Frequency) (_ : (j : ℕ∞) ≤ 5) :
      ‖iteratedFDeriv ℝ j (term x) k‖ ≤ majorant j x := by
    rw [show term x = f x • (Real.cos ∘ phaseMap x) from rfl,
      iteratedFDeriv_const_smul_apply
        ((Real.contDiff_cos (n := (j : WithTop ℕ∞))).comp (phaseMap x).contDiff).contDiffAt,
      norm_smul, Real.norm_eq_abs,
      (phaseMap x).iteratedFDeriv_comp_right (Real.contDiff_cos (n := (j : WithTop ℕ∞))) k le_rfl]
    refine (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
      (abs_nonneg _)).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, mul_comm |f x|]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (mul_le_of_le_one_left (by positivity) (Real.abs_iteratedDeriv_cos_le_one j _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_phaseMap_le x) j)
  have hfourier : fourierReal f = fun k => ∑' x, term x k := by
    funext k
    simpa only [term, smul_eq_mul, phaseMap_apply] using fourierReal_tsum_cos (hasMoment_of_radius_five h).1 k
  rw [hfourier]
  refine ⟨contDiff_tsum (fun x => (hterm x).of_le le_top) hsum hbound,
    1 + ∑' x, majorant 5 x, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun x =>
      mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (radius_nonneg x)) _) (abs_nonneg _))
  · intro j hj k
    have hj' : (j : ℕ∞) ≤ 5 := by exact_mod_cast hj
    rw [iteratedFDeriv_tsum_apply (fun x => (hterm x).of_le le_top) hsum hbound hj']
    have hs := (hsum j hj').of_nonneg_of_le (fun x => norm_nonneg _) (fun x => hbound j x k hj')
    calc
      _ ≤ ∑' x, ‖iteratedFDeriv ℝ j (term x) k‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' x, majorant 5 x := hs.tsum_le_tsum (fun x => (hbound j x k hj').trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith only [one_le_radius x]) hj) (abs_nonneg _))) (hsum 5 le_rfl)
      _ ≤ _ := le_add_of_nonneg_left zero_le_one

private theorem sq_frequencyNorm (k : Frequency) : frequencyNorm k ^ 2 = ∑ i, k i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem frequencyNorm_nonneg (k : Frequency) : 0 ≤ frequencyNorm k := Real.sqrt_nonneg _

private theorem norm_le_frequencyNorm (k : Frequency) : ‖k‖ ≤ frequencyNorm k := by
  refine (pi_norm_le_iff_of_nonneg (frequencyNorm_nonneg k)).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (frequencyNorm_nonneg k), sq_abs, sq_frequencyNorm]
  exact Finset.single_le_sum (f := fun j => k j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem frequencyNorm_pos {k : Frequency} (hk : k ≠ 0) : 0 < frequencyNorm k :=
  (norm_pos_iff.mpr hk).trans_le (norm_le_frequencyNorm k)

private abbrev boxRadius : ℝ := 10 * Real.pi

private theorem one_le_boxRadius : 1 ≤ boxRadius := by
  change 1 ≤ 10 * Real.pi
  linarith [Real.pi_gt_three]

private theorem frequencyNorm_le_boxRadius {k : Frequency} (hk : k ∈ torusBox) :
    frequencyNorm k ≤ boxRadius := by
  rw [← sq_le_sq₀ (frequencyNorm_nonneg k) (zero_le_one.trans one_le_boxRadius), sq_frequencyNorm]
  calc
    _ ≤ ∑ _ : Fin dd, Real.pi ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs (k i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hk.1 i, hk.2 i⟩) 2
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, dd, nsmul_eq_mul, Nat.cast_ofNat]
      change 10 * Real.pi ^ 2 ≤ (10 * Real.pi) ^ 2
      nlinarith only [sq_nonneg Real.pi]

private theorem integrable_inv_frequency_pow {n : ℕ} (hn : n < 10) :
    Integrable (fun k => (frequencyNorm k ^ n)⁻¹) torusMeasure := by
  let f (k : Frequency) := (frequencyNorm k ^ n)⁻¹
  have hmeas : Measurable f := by unfold f frequencyNorm; fun_prop
  have hloc : LocallyIntegrable f (volume : Measure Frequency) := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := (n : ℝ))
      (by rw [frequency_finrank]; decide) (by rw [frequency_finrank]; exact_mod_cast hn)
      _ hmeas.aestronglyMeasurable
    exact Eventually.of_forall fun k => by
      rw [one_mul, show ‖f k‖ = frequencyNorm k ^ (-(n : ℝ)) by
        change ‖(frequencyNorm k ^ n)⁻¹‖ = _
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (frequencyNorm_nonneg k) _)),
          Real.rpow_neg (frequencyNorm_nonneg k), Real.rpow_natCast]]
      by_cases hk : k = 0
      · subst k
        simp [frequencyNorm]
      · exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hk) (norm_le_frequencyNorm k) (by simp)
  have hbox : IsCompact torusBox := isCompact_Icc
  refine (hloc.integrableOn_isCompact hbox).integrable.smul_measure ?_
  exact ENNReal.inv_ne_top.mpr ((ENNReal.ofReal_pos.mpr (pow_pos (by positivity [Real.pi_pos]) _)).ne')

private theorem criticalSymbol_memLp {lace : Site dd → ℝ} (h : Hara.CriticalExpansion lace) :
    MemLp (Hara.criticalSymbol lace) 2 torusMeasure := by
  obtain ⟨c, C, _, hC, hbound⟩ := h.2.2.2.2.2.2
  have huint := h.2.2.2.2.1
  apply (memLp_two_iff_integrable_sq huint.aestronglyMeasurable).mpr
  refine ((integrable_inv_frequency_pow (n := 4) (by decide)).const_mul (C ^ 2)).mono'
    (huint.aestronglyMeasurable.pow 2) ?_
  filter_upwards [ae_mem_torus_punctured] with k ⟨hk, hk₀⟩
  obtain ⟨_, _, h₀, hu⟩ := hbound k hk hk₀
  rw [← sq_frequencyNorm] at hu
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ h₀ hu 2).trans_eq ?_
  rw [div_pow, ← pow_mul, div_eq_mul_inv]

private theorem coordDerivIter_succ (i : Fin dd) (n : ℕ) (f : Frequency → ℝ) :
    coordDerivIter i (n + 1) f = coordDeriv i (coordDerivIter i n f) := by
  simp only [coordDerivIter, Function.iterate_succ_apply']

private theorem coordDerivIter_zero (i : Fin dd) (f : Frequency → ℝ) : coordDerivIter i 0 f = f := rfl

private theorem coordDerivIter_line (i : Fin dd) (n : ℕ) (f : Frequency → ℝ) (k : Frequency) (s : ℝ) :
    coordDerivIter i n f (k + Pi.single i s) =
      iteratedDeriv n (fun t : ℝ => f (k + Pi.single i t)) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [coordDerivIter_succ, iteratedDeriv_succ]
    unfold coordDeriv
    simp only [add_assoc, ← Pi.single_add, ih]
    rw [deriv_comp_const_add, add_zero]

private theorem coordDerivIter_at (i : Fin dd) (n : ℕ) (f : Frequency → ℝ) (k : Frequency) :
    coordDerivIter i n f k = iteratedDeriv n (fun t : ℝ => f (k + Pi.single i t)) 0 := by
  simpa only [Pi.single_zero, add_zero] using coordDerivIter_line i n f k 0

private def axisMap (i : Fin dd) : ℝ →L[ℝ] Frequency :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i (1 : ℝ))

private theorem axisMap_apply (i : Fin dd) (t : ℝ) : axisMap i t = Pi.single i t := by
  ext j
  by_cases h : j = i <;> simp [axisMap, h]

private theorem abs_coordDerivIter_le {f : Frequency → ℝ} {j : ℕ} (hf : ContDiff ℝ j f)
    (i : Fin dd) (k : Frequency) :
    |coordDerivIter i j f k| ≤ ‖iteratedFDeriv ℝ j f k‖ := by
  have hf' : ContDiff ℝ j (fun p : Frequency => f (k + p)) := hf.comp (contDiff_const.add contDiff_id)
  have haxis : ‖axisMap i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
    simp only [axisMap_apply, Pi.norm_single, one_mul]
    rfl
  rw [coordDerivIter_at, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    show (fun t : ℝ => f (k + Pi.single i t)) = (fun p : Frequency => f (k + p)) ∘ axisMap i from
      funext fun _ => congrArg (fun p => f (k + p)) (axisMap_apply i _).symm,
    (axisMap i).iteratedFDeriv_comp_right hf' 0 le_rfl, map_zero,
    iteratedFDeriv_comp_add_left, add_zero]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) haxis)

private theorem fourierReal_first_bound {f : Site dd → ℝ}
    (hf : Summable (fun x => radius x ^ 5 * |f x|)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i k, |coordDerivIter i 1 (fourierReal f) k| ≤ C * frequencyNorm k := by
  let w (x : Site dd) := radius x ^ 2 * |f x|
  have hw : Summable w := summable_radius_le (by decide) hf
  have hw₀ (x : Site dd) : 0 ≤ w x := mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hmass : 0 ≤ ∑' x, w x := tsum_nonneg hw₀
  refine ⟨10 * (1 + ∑' x, w x), by positivity, fun i k => ?_⟩
  let R := frequencyNorm k
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hterm (x : Site dd) : |cosDerivTerm f i k x| ≤ (10 * R) * w x := by
    have hcoord : |(x i : ℝ)| ≤ radius x := by
      have h := abs_coord_le_latticeNorm x i
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      exact h.trans (le_add_of_nonneg_left zero_le_one)
    have hphase : |phase k x| ≤ (10 * radius x) * R := by
      rw [← phaseMap_apply, ← Real.norm_eq_abs]
      exact ((phaseMap x).le_opNorm k).trans
        (mul_le_mul (norm_phaseMap_le x) (norm_le_frequencyNorm k) (norm_nonneg _) (by positivity [radius_pos x]))
    simp only [cosDerivTerm, abs_neg, abs_mul]
    calc
      _ ≤ (radius x * |f x|) * ((10 * radius x) * R) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcoord (abs_nonneg _))
          (Real.abs_sin_le_abs.trans hphase) (abs_nonneg _)
          (mul_nonneg (radius_nonneg x) (abs_nonneg _))
      _ = _ := by unfold w; ring
  have hsum := (hw.mul_left (10 * R)).of_nonneg_of_le (fun _ => abs_nonneg _) hterm
  have hfirst : coordDerivIter i 1 (fourierReal f) k = ∑' x, cosDerivTerm f i k x :=
    (fourier_axis_deriv (hasMoment_of_radius_five hf) i k).deriv
  rw [hfirst]
  calc
    _ ≤ ∑' x, |cosDerivTerm f i k x| := by
      have hnorm : Summable (fun x => ‖cosDerivTerm f i k x‖) := by simpa only [Real.norm_eq_abs] using hsum
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' x, (10 * R) * w x := hsum.tsum_le_tsum hterm (hw.mul_left _)
    _ = (10 * ∑' x, w x) * R := by rw [hw.tsum_mul_left]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hR

private theorem contDiffOn_quotient {g K : Frequency → ℝ} {n : WithTop ℕ∞}
    (hg : ContDiff ℝ n g) (hK : ContDiff ℝ n K) :
    ContDiffOn ℝ n (fun k => g k / (1 - K k)) {k | 1 - K k ≠ 0} :=
  hg.contDiffOn.div (contDiff_const.sub hK).contDiffOn (fun _ hk => hk)

private theorem quotient_coord_identity {g K : Frequency → ℝ} {j : ℕ}
    (hg : ContDiff ℝ j g) (hK : ContDiff ℝ j K) {k : Frequency} (hk : 1 - K k ≠ 0)
    (i : Fin dd) :
    let u := fun q => g q / (1 - K q)
    (1 - K k) * coordDerivIter i j u k = coordDerivIter i j g k +
      ∑ l ∈ Finset.range j, (j.choose (l + 1) : ℝ) *
        coordDerivIter i (l + 1) K k * coordDerivIter i (j - (l + 1)) u k := by
  dsimp only
  let u := fun q => g q / (1 - K q)
  let path := fun t : ℝ => k + Pi.single i t
  have hpath₀ : path 0 = k := by simp [path]
  have hpath : ContDiff ℝ j path := by
    simp only [path, ← axisMap_apply]
    exact contDiff_const.add (axisMap i).contDiff
  have hden : ContDiff ℝ j (fun q => 1 - K q) := contDiff_const.sub hK
  have hdenLine := hden.comp hpath
  have hden₀ : 1 - K (path 0) ≠ 0 := by rwa [hpath₀]
  have huLine : ContDiffAt ℝ j (u ∘ path) 0 :=
    ((hg.comp hpath).contDiffAt).div hdenLine.contDiffAt hden₀
  have hEq : (fun t => g (path t)) =ᶠ[𝓝 0] fun t => (1 - K (path t)) * (u ∘ path) t := by
    filter_upwards [hdenLine.continuous.continuousAt.eventually_ne hden₀] with t ht
    simp only [Function.comp_apply, u]
    have ht' : 1 - K (path t) ≠ 0 := ht
    field_simp [ht']
  have h := hEq.iteratedDeriv_eq j
  change iteratedDeriv j (g ∘ path) 0 =
    iteratedDeriv j (fun t => ((fun q => 1 - K q) ∘ path) t * (u ∘ path) t) 0 at h
  rw [iteratedDeriv_fun_mul hdenLine.contDiffAt huLine, Finset.sum_range_succ'] at h
  simp only [iteratedDeriv_zero, Function.comp_apply, hpath₀, Nat.choose_zero_right,
    Nat.cast_one, one_mul, Nat.sub_zero] at h
  have hsub (l : ℕ) : iteratedDeriv (l + 1) ((fun q => 1 - K q) ∘ path) 0 =
      -iteratedDeriv (l + 1) (K ∘ path) 0 := by
    simpa only [Function.comp_def, iteratedDeriv_neg] using
      (iteratedDeriv_const_sub (Nat.succ_pos l) (1 : ℝ) (f := K ∘ path) (x := 0))
  simp only [hsub, mul_neg, neg_mul, Finset.sum_neg_distrib] at h
  simp only [coordDerivIter_at]
  change (1 - K k) * iteratedDeriv j (u ∘ path) 0 = iteratedDeriv j (g ∘ path) 0 +
    ∑ l ∈ Finset.range j, (j.choose (l + 1) : ℝ) *
      iteratedDeriv (l + 1) (K ∘ path) 0 * iteratedDeriv (j - (l + 1)) (u ∘ path) 0
  linarith only [h]

private def quotientConstant (c A C : ℝ) : ℕ → ℝ
  | 0 => C
  | n + 1 => max (quotientConstant c A C n) ((A * boxRadius ^ 5 +
      (∑ l ∈ Finset.range (n + 1), ((n + 1).choose (l + 1) : ℝ)) *
        (A * quotientConstant c A C n)) / c)

private theorem quotientConstant_pos {c A C : ℝ} (hC : 0 < C) (n : ℕ) :
    0 < quotientConstant c A C n := by
  induction n with
  | zero => exact hC
  | succ _ ih => exact ih.trans_le (le_max_left _ _)

private theorem quotient_coord_bound {g K : Frequency → ℝ} (hg : ContDiff ℝ 5 g)
    (hK : ContDiff ℝ 5 K) {c A C : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hden : ∀ k ∈ torusBox, k ≠ 0 → c * frequencyNorm k ^ 2 ≤ 1 - K k)
    (hgBound : ∀ j ≤ 5, ∀ (i : Fin dd) k, |coordDerivIter i j g k| ≤ A)
    (hKBound : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ i k, k ∈ torusBox →
      |coordDerivIter i j K k| * frequencyNorm k ^ j ≤ A * frequencyNorm k ^ 2)
    (huBound : ∀ k ∈ torusBox, k ≠ 0 → |g k / (1 - K k)| * frequencyNorm k ^ 2 ≤ C) :
    ∀ j ≤ 5, ∀ i, ∀ k ∈ torusBox, k ≠ 0 →
      |coordDerivIter i j (fun q => g q / (1 - K q)) k| * frequencyNorm k ^ (2 + j) ≤ quotientConstant c A C 5 := by
  let u := fun q => g q / (1 - K q)
  have bound (n : ℕ) (hn : n ≤ 5) : ∀ j ≤ n, ∀ i, ∀ k ∈ torusBox, k ≠ 0 →
      |coordDerivIter i j u k| * frequencyNorm k ^ (2 + j) ≤ quotientConstant c A C n := by
    induction n with
    | zero =>
      intro j hj _ k hk hk₀
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      exact huBound k hk hk₀
    | succ n ih =>
      have hprev := ih (by omega)
      let B := quotientConstant c A C n
      let j := n + 1
      let b := ∑ l ∈ Finset.range j, (j.choose (l + 1) : ℝ)
      let E := (A * boxRadius ^ 5 + b * (A * B)) / c
      intro m hm i k hk hk₀
      change _ ≤ max B E
      by_cases hmn : m ≤ n
      · exact (hprev m hmn i k hk hk₀).trans (le_max_left _ _)
      have hmj : m = j := by dsimp [j]; omega
      subst m
      let r := frequencyNorm k
      have hr : 0 < r := frequencyNorm_pos hk₀
      have hd : 0 < 1 - K k := (mul_pos hc (pow_pos hr 2)).trans_le (hden k hk hk₀)
      let term (l : ℕ) := (j.choose (l + 1) : ℝ) *
        coordDerivIter i (l + 1) K k * coordDerivIter i (j - (l + 1)) u k
      have hcoord := quotient_coord_identity (hg.of_le (by exact_mod_cast hn : (j : WithTop ℕ∞) ≤ 5))
        (hK.of_le (by exact_mod_cast hn : (j : WithTop ℕ∞) ≤ 5)) hd.ne' i
      change (1 - K k) * coordDerivIter i j u k = coordDerivIter i j g k + ∑ l ∈ Finset.range j, term l at hcoord
      have hterm (l : ℕ) (hl : l ∈ Finset.range j) :
          |term l| * r ^ (2 + j) ≤ (j.choose (l + 1) : ℝ) * (A * B * r ^ 2) := by
        have hlj : l + 1 ≤ j := Finset.mem_range.mp hl
        have hjl : j - (l + 1) ≤ n := by dsimp [j] at *; omega
        have hexp : 2 + j = (l + 1) + (2 + (j - (l + 1))) := by omega
        simp only [term, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ j.choose (l + 1) from Nat.cast_nonneg _)]
        rw [hexp, pow_add]
        calc
          _ = (j.choose (l + 1) : ℝ) *
              ((|coordDerivIter i (l + 1) K k| * r ^ (l + 1)) *
                (|coordDerivIter i (j - (l + 1)) u k| * r ^ (2 + (j - (l + 1))))) := by ring
          _ ≤ (j.choose (l + 1) : ℝ) * ((A * r ^ 2) * B) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact mul_le_mul (hKBound (l + 1) (by omega) (hlj.trans hn) i k hk)
              (hprev (j - (l + 1)) hjl i k hk hk₀)
              (mul_nonneg (abs_nonneg _) (pow_nonneg hr.le _)) (mul_nonneg hA.le (sq_nonneg _))
          _ = _ := by ring
      have H : |coordDerivIter i j g k| ≤ A := hgBound j hn i k
      have hpower : r ^ j ≤ boxRadius ^ 5 :=
        (pow_le_pow_left₀ hr.le (frequencyNorm_le_boxRadius hk) _).trans
          (pow_le_pow_right₀ one_le_boxRadius hn)
      apply le_trans _ (le_max_right B E)
      apply (le_div_iff₀ hc).mpr
      apply le_of_mul_le_mul_right _ (pow_pos hr 2)
      calc
        (|coordDerivIter i j u k| * r ^ (2 + j)) * c * r ^ 2 =
          (c * r ^ 2) * |coordDerivIter i j u k| * r ^ (2 + j) := by ring
        _ ≤ (1 - K k) * |coordDerivIter i j u k| * r ^ (2 + j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hden k hk hk₀) (abs_nonneg _))
            (pow_nonneg hr.le _)
        _ = |coordDerivIter i j g k + ∑ l ∈ Finset.range j, term l| * r ^ (2 + j) := by
          rw [← abs_of_pos hd, ← abs_mul, hcoord]
        _ ≤ (|coordDerivIter i j g k| + ∑ l ∈ Finset.range j, |term l|) * r ^ (2 + j) :=
          mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
            (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)) (pow_nonneg hr.le _)
        _ ≤ _ := by
          rw [add_mul, Finset.sum_mul, pow_add]
          have hgterm : |coordDerivIter i j g k| * (r ^ 2 * r ^ j) ≤
              (A * boxRadius ^ 5) * r ^ 2 := by
            rw [mul_comm (r ^ 2), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul H hpower (pow_nonneg hr.le _) hA.le) (sq_nonneg _)
          -- Keep the common scale `r²` in the finite sum.
          change _ ≤ (A * boxRadius ^ 5 + b * (A * B)) * r ^ 2
          dsimp only [b]
          rw [add_mul, Finset.sum_mul, Finset.sum_mul]
          exact add_le_add hgterm (Finset.sum_le_sum fun l hl => by
            rw [mul_assoc ((j.choose (l + 1) : ℕ) : ℝ)]
            simpa only [← pow_add] using hterm l hl)
  exact bound 5 le_rfl

private theorem summable_radius_five {f : Site dd → ℝ}
    (h : Summable (fun x => radius x ^ (11 / 2 : ℝ) * |f x|)) :
    Summable (fun x => radius x ^ 5 * |f x|) := by
  refine h.of_nonneg_of_le (fun x => mul_nonneg (pow_nonneg (radius_nonneg x) _) (abs_nonneg _)) fun x => ?_
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [← Real.rpow_natCast (radius x) 5]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_radius x) (by norm_num)

/-- [PROVED] The critical symbols are periodic. The two kernel symbols are `C^5` with
uniformly bounded derivatives, and their quotient has the stated `L²` and punctured-box
derivative bounds. The quadratic denominator bound comes from `Hara.CriticalExpansion`. -/
theorem claim21_regularity {lace : Site dd → ℝ}
    (hExpansion : Hara.CriticalExpansion lace)
    (hMoment : Summable (fun x => (1 + latticeNorm x) ^ (11 / 2 : ℝ) * |lace x|)) :
    let g := fourierReal (Hara.numerator lace)
    let K := fourierReal (Hara.stepKernel lace)
    let u := Hara.criticalSymbol lace
    TorusPeriodic g ∧ TorusPeriodic K ∧ TorusPeriodic u ∧ MemLp u 2 torusMeasure ∧
    ContDiff ℝ 5 g ∧ ContDiff ℝ 5 K ∧ ContDiffOn ℝ 5 u {k | 1 - K k ≠ 0} ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ j ≤ 5, ∀ k, ‖iteratedFDeriv ℝ j g k‖ ≤ C ∧ ‖iteratedFDeriv ℝ j K k‖ ≤ C) ∧
      ∀ i, ∀ k ∈ torusBox, k ≠ 0 →
        (∀ j : ℕ, 1 ≤ j → j ≤ 5 →
          |coordDerivIter i j K k| ≤ C * frequencyNorm k ^ (2 - (j : ℤ))) ∧
        ∀ j ≤ 5, |coordDerivIter i j u k| ≤ C / frequencyNorm k ^ (2 + j) := by
  let g := fourierReal (Hara.numerator lace)
  let K := fourierReal (Hara.stepKernel lace)
  let u := Hara.criticalSymbol lace
  have hgSum := summable_radius_numerator 5 (summable_radius_five hMoment)
  have hKSum := summable_radius_stepKernel 5 hgSum
  have hgPer := fourierReal_periodic (hasMoment_of_radius_five hgSum).1
  have hKPer := fourierReal_periodic (hasMoment_of_radius_five hKSum).1
  have huPer : TorusPeriodic u := by
    intro i k
    simp only [u, Hara.criticalSymbol, hgPer i k, hKPer i k]
  obtain ⟨hg, G, hG, hgBound⟩ := fourierReal_contDiff_and_bound hgSum
  obtain ⟨hK, P, hP, hKBound⟩ := fourierReal_contDiff_and_bound hKSum
  obtain ⟨Q, hQ, hfirst⟩ := fourierReal_first_bound hKSum
  let A := max G (max Q (P * boxRadius ^ 5))
  have hA : 0 < A := hG.trans_le (le_max_left _ _)
  have hGA : G ≤ A := le_max_left _ _
  have hQA : Q ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hPA : P * boxRadius ^ 5 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hP' : P ≤ A := (le_mul_of_one_le_right hP.le (one_le_pow₀ one_le_boxRadius)).trans hPA
  have hKScale (j : ℕ) (hj₁ : 1 ≤ j) (hj₅ : j ≤ 5) (i : Fin dd) (k : Frequency) (hk : k ∈ torusBox) :
      |coordDerivIter i j K k| * frequencyNorm k ^ j ≤ A * frequencyNorm k ^ 2 := by
    let r := frequencyNorm k
    have hr := frequencyNorm_nonneg k
    by_cases hj : j = 1
    · subst j
      rw [pow_one, pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hfirst i k).trans (mul_le_mul_of_nonneg_right hQA hr)) hr
    · have hcoord : |coordDerivIter i j K k| ≤ P :=
        (abs_coordDerivIter_le (hK.of_le (by exact_mod_cast hj₅)) i k).trans (hKBound j hj₅ k)
      have hpow : r ^ (j - 2) ≤ boxRadius ^ 5 :=
        (pow_le_pow_left₀ hr (frequencyNorm_le_boxRadius hk) _).trans
          (pow_le_pow_right₀ one_le_boxRadius (by omega))
      calc
        _ = (|coordDerivIter i j K k| * r ^ (j - 2)) * r ^ 2 := by rw [mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ (P * boxRadius ^ 5) * r ^ 2 := mul_le_mul_of_nonneg_right
          (mul_le_mul hcoord hpow (pow_nonneg hr _) hP.le) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hPA (sq_nonneg _)
  obtain ⟨c, C, hc, _, hExpansionBound⟩ := hExpansion.2.2.2.2.2.2
  have hden (k : Frequency) (hk : k ∈ torusBox) (hk₀ : k ≠ 0) :
      c * frequencyNorm k ^ 2 ≤ 1 - K k := by
    rw [sq_frequencyNorm]
    exact (hExpansionBound k hk hk₀).1
  have hzero (k : Frequency) (hk : k ∈ torusBox) (hk₀ : k ≠ 0) :
      |u k| * frequencyNorm k ^ 2 ≤ C := by
    obtain ⟨_, _, h₀, hu⟩ := hExpansionBound k hk hk₀
    exact (le_div_iff₀ (pow_pos (frequencyNorm_pos hk₀) 2)).mp (by rwa [abs_of_nonneg h₀, sq_frequencyNorm])
  let B := quotientConstant c A C 5
  have huBound := quotient_coord_bound hg hK (C := C) hc hA hden
    (fun j hj i k => (abs_coordDerivIter_le (hg.of_le (by exact_mod_cast hj)) i k).trans
      ((hgBound j hj k).trans hGA)) hKScale hzero
  refine ⟨hgPer, hKPer, huPer, criticalSymbol_memLp hExpansion, hg, hK, contDiffOn_quotient hg hK,
    max A B, hA.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro j hj k
    exact ⟨(hgBound j hj k).trans (hGA.trans (le_max_left _ _)),
      (hKBound j hj k).trans (hP'.trans (le_max_left _ _))⟩
  · intro i k hk hk₀
    have hr := frequencyNorm_pos hk₀
    constructor
    · intro j hj₁ hj₅
      have h := (le_div_iff₀ (pow_pos hr j)).mpr (hKScale j hj₁ hj₅ i k hk)
      rw [show (frequencyNorm k ^ 2 : ℝ) = frequencyNorm k ^ (2 : ℤ) by rfl,
        ← zpow_natCast, mul_div_assoc, ← zpow_sub₀ hr.ne'] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hr.le _))
    · intro j hj
      exact (le_div_iff₀ (pow_pos hr _)).mpr ((huBound j hj i k hk hk₀).trans (le_max_right _ _))

private theorem integrable_torus_of_continuous {f : Frequency → ℝ} (hf : Continuous f) :
    Integrable f torusMeasure := by
  rw [torusMeasure_eq]
  exact continuous_integrable_box hf

private theorem coordDeriv_eq_fderiv {f : Frequency → ℝ} (hf : Differentiable ℝ f)
    (i : Fin dd) (k : Frequency) : coordDeriv i f k = fderiv ℝ f k (Pi.single i 1) := by
  have hpoint : HasFDerivAt f (fderiv ℝ f k) (k + axisMap i 0) := by
    simpa only [map_zero, add_zero] using (hf k).hasFDerivAt
  have h := hpoint.comp_hasDerivAt 0 ((axisMap i).hasDerivAt.const_add k)
  simpa only [coordDeriv, axisMap_apply, Pi.single_zero, add_zero, Function.comp_def] using h.deriv

private theorem contDiff_coordDeriv {f : Frequency → ℝ} {n m : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hn : m + 1 ≤ n) (i : Fin dd) : ContDiff ℝ m (coordDeriv i f) := by
  have h₁ : 1 ≤ n := (le_add_of_nonneg_left bot_le).trans hn
  rw [funext (coordDeriv_eq_fderiv (hf.differentiable (ne_of_gt (zero_lt_one.trans_le h₁))) i)]
  exact (hf.fderiv_right hn).clm_apply contDiff_const

private theorem contDiff_coordDerivIter {f : Frequency → ℝ} {m : WithTop ℕ∞} {j : ℕ}
    (hf : ContDiff ℝ (m + j) f) (i : Fin dd) : ContDiff ℝ m (coordDerivIter i j f) := by
  induction j generalizing m with
  | zero => simpa [coordDerivIter] using hf
  | succ j ih =>
    rw [coordDerivIter_succ]
    apply contDiff_coordDeriv (n := m + 1) _ le_rfl
    apply ih
    rwa [Nat.cast_add, Nat.cast_one, ← add_assoc, add_right_comm] at hf

private theorem periodic_coordDeriv {f : Frequency → ℝ} (hf : TorusPeriodic f) (i : Fin dd) :
    TorusPeriodic (coordDeriv i f) := by
  intro j k
  unfold coordDeriv
  congr 1
  funext t
  rw [add_right_comm k (Pi.single j (2 * Real.pi))]
  exact hf j _

private theorem periodic_coordDerivIter {f : Frequency → ℝ} (hf : TorusPeriodic f) (i : Fin dd) (j : ℕ) :
    TorusPeriodic (coordDerivIter i j f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [coordDerivIter_succ]; exact periodic_coordDeriv ih i

private theorem insertNth_eq_add_single (i : Fin dd) (y : Fin 9 → ℝ) (t : ℝ) :
    i.insertNth (α := fun _ => ℝ) t y = i.insertNth 0 y + Pi.single i t := by
  apply funext
  rw [i.forall_iff_succAbove]
  constructor
  · simp
  · intro j
    simp [Fin.succAbove_ne]

private theorem torusIntegral_coordDeriv_zero {f : Frequency → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : TorusPeriodic f) (i : Fin dd) : torusIntegral (coordDeriv i f) = 0 := by
  have hcont : Continuous (coordDeriv i f) :=
    (contDiff_coordDeriv (m := 0) hf (by simp) i).continuous
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin dd => ℝ) i).symm
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin dd => periodMeasure) i).symm _
  have hint : Integrable (fun z : ℝ × (Fin 9 → ℝ) => coordDeriv i f (e z))
      (periodMeasure.prod (boxMeasure 9)) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr (continuous_integrable_box hcont)
  rw [torusIntegral, torusMeasure_eq, boxMeasure, ← he.integral_comp']
  change (∫ z, coordDeriv i f (e z) ∂periodMeasure.prod (boxMeasure 9)) = 0
  rw [integral_prod_symm _ hint]
  suffices hh : ∀ y : Fin 9 → ℝ, (∫ t, coordDeriv i f (e (t, y)) ∂periodMeasure) = 0 by
    simp only [hh, integral_zero]
  intro y
  let k := i.insertNth (α := fun _ => ℝ) 0 y
  let v := fun t : ℝ => f (k + Pi.single i t)
  have hv : ContDiff ℝ 1 v := by
    simp only [v, ← axisMap_apply]
    exact hf.comp (contDiff_const.add (axisMap i).contDiff)
  have hderiv (t : ℝ) : coordDeriv i f (e (t, y)) = deriv v t := by
    change coordDeriv i f (i.insertNth (α := fun _ => ℝ) t y) = _
    rw [insertNth_eq_add_single]
    simpa only [iteratedDeriv_one, coordDerivIter, Function.iterate_one, v, k] using coordDerivIter_line i 1 f k t
  have hper : v Real.pi = v (-Real.pi) := by
    have h := hp i (k + Pi.single i (-Real.pi))
    rwa [add_assoc, ← Pi.single_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  simp_rw [hderiv, periodMeasure, periodBox, integral_smul_measure, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hv.differentiable (by decide) t)
    ((hv.continuous_deriv (by simp)).intervalIntegrable _ _), hper, sub_self, smul_zero]

private theorem torusIntegrationByParts {f v : Frequency → ℝ} (hf : ContDiff ℝ 1 f)
    (hv : ContDiff ℝ 1 v) (hfp : TorusPeriodic f) (hvp : TorusPeriodic v) (i : Fin dd) :
    torusIntegral (fun k => coordDeriv i f k * v k) =
      -torusIntegral (fun k => f k * coordDeriv i v k) := by
  have hprod (k : Frequency) : coordDeriv i (fun q => f q * v q) k =
      coordDeriv i f k * v k + f k * coordDeriv i v k := by
    have hpath : Differentiable ℝ (fun t : ℝ => k + Pi.single i t) := by
      simp only [← axisMap_apply]
      exact (axisMap i).differentiable.const_add _
    simpa only [coordDeriv, Function.comp_def, Pi.single_zero, add_zero] using
      (deriv_fun_mul ((hf.differentiable (by decide)).comp hpath 0) ((hv.differentiable (by decide)).comp hpath 0))
  have h := torusIntegral_coordDeriv_zero (hf.mul hv) (fun j => (hfp j).mul (hvp j)) i
  unfold torusIntegral at h
  simp only [hprod] at h
  have h₁ : Integrable (fun k => coordDeriv i f k * v k) torusMeasure := integrable_torus_of_continuous
    ((contDiff_coordDeriv (m := 0) hf (by simp) i).continuous.mul hv.continuous)
  have h₂ : Integrable (fun k => f k * coordDeriv i v k) torusMeasure := integrable_torus_of_continuous
    (hf.continuous.mul (contDiff_coordDeriv (m := 0) hv (by simp) i).continuous)
  rw [integral_add h₁ h₂] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem torusWeakCoordDeriv_of_contDiff {f : Frequency → ℝ} {j : ℕ}
    (hf : ContDiff ℝ j f) (hp : TorusPeriodic f) (i : Fin dd) :
    HasTorusWeakCoordDeriv i j f (coordDerivIter i j f) := by
  have hc : Continuous (coordDerivIter i j f) :=
    (contDiff_coordDerivIter (m := 0) (by simpa only [zero_add] using hf) i).continuous
  refine ⟨integrable_torus_of_continuous hf.continuous, integrable_torus_of_continuous hc, ?_⟩
  induction j with
  | zero => simp [coordDerivIter]
  | succ j ih =>
    intro φ hφp hφ
    have hdiff : ContDiff ℝ 1 (coordDerivIter i j f) :=
      contDiff_coordDerivIter (m := 1) (by simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hf) i
    rw [coordDerivIter_succ, torusIntegrationByParts hdiff (hφ.of_le le_top) (periodic_coordDerivIter hp i j) hφp]
    have hφ' : ContDiff ℝ ⊤ (coordDeriv i φ) := contDiff_coordDeriv hφ le_top i
    rw [ih (hf.of_le (by exact_mod_cast Nat.le_succ j))
      ((contDiff_coordDerivIter (m := 0) (by
        simpa only [zero_add] using hf.of_le (show (j : WithTop ℕ∞) ≤ j + 1 by exact_mod_cast Nat.le_succ j)) i).continuous)
      _ (periodic_coordDeriv hφp i) hφ', pow_succ]
    rw [show coordDerivIter i j (coordDeriv i φ) = coordDerivIter i (j + 1) φ from
      (Function.iterate_succ_apply (coordDeriv i) j φ).symm]
    ring

private def fourierPolynomial (f : Site dd → ℝ) (s : Finset (Site dd)) (k : Frequency) : ℝ :=
  ∑ x ∈ s, f x * Real.cos (phase k x)

private theorem fourierPolynomial_contDiff (f : Site dd → ℝ) (s : Finset (Site dd)) :
    ContDiff ℝ ⊤ (fourierPolynomial f s) := by
  unfold fourierPolynomial
  simp_rw [← phaseMap_apply]
  refine ContDiff.sum fun x _ => ?_
  have h : ContDiff ℝ ⊤ (Real.cos ∘ phaseMap x) := Real.contDiff_cos.comp (phaseMap x).contDiff
  exact h.const_smul (f x)

private theorem cosPhase_periodic (x : Site dd) : TorusPeriodic (fun k => Real.cos (phase k x)) := by
  intro i k
  dsimp only
  rw [phase_add_single, mul_comm (2 * Real.pi)]
  exact Real.cos_add_int_mul_two_pi (phase k x) (x i)

private theorem fourierPolynomial_periodic (f : Site dd → ℝ) (s : Finset (Site dd)) :
    TorusPeriodic (fourierPolynomial f s) := by
  intro i k
  unfold fourierPolynomial
  exact Finset.sum_congr rfl fun x _ => congrArg (f x * ·) (cosPhase_periodic x i k)

private theorem coordDerivIter_cosPhase (i : Fin dd) (n : ℕ) (x : Site dd) (k : Frequency) :
    coordDerivIter i n (fun q => Real.cos (phase q x)) k =
      (x i : ℝ) ^ n * iteratedDeriv n Real.cos (phase k x) := by
  rw [coordDerivIter_at]
  simp_rw [phase_add_single, mul_comm _ (x i : ℝ)]
  have h : ContDiff ℝ n (fun t => Real.cos (phase k x + t)) := by fun_prop
  rw [iteratedDeriv_comp_const_mul h]
  simp only [mul_zero, iteratedDeriv_comp_const_add, add_zero]

private theorem coordDerivIter_polynomial (f : Site dd → ℝ) (s : Finset (Site dd))
    (i : Fin dd) (n : ℕ) (k : Frequency) :
    coordDerivIter i n (fourierPolynomial f s) k =
      ∑ x ∈ s, f x * ((x i : ℝ) ^ n * iteratedDeriv n Real.cos (phase k x)) := by
  simp only [coordDerivIter_at, fourierPolynomial]
  rw [iteratedDeriv_fun_sum (fun x _ => ?_)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [iteratedDeriv_const_mul_field,
      ← coordDerivIter_at i n (fun q => Real.cos (phase q x)) k, coordDerivIter_cosPhase]
  · simp_rw [phase_add_single]
    fun_prop

private theorem abs_coord_cast_le_radius (x : Site dd) (i : Fin dd) : |(x i : ℝ)| ≤ radius x := by
  have h := abs_coord_le_latticeNorm x i
  rw [Nat.cast_natAbs, Int.cast_abs] at h
  exact h.trans (le_add_of_nonneg_left zero_le_one)

private theorem abs_coord_cos_term (f : Site dd → ℝ) (n : ℕ) (i : Fin dd) (k : Frequency) (x : Site dd) :
    |f x * ((x i : ℝ) ^ n * iteratedDeriv n Real.cos (phase k x))| ≤ radius x ^ n * |f x| := by
  rw [abs_mul, abs_mul, abs_pow, mul_comm (radius x ^ n)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_iteratedDeriv_cos_le_one _ _)).trans
    (pow_le_pow_left₀ (abs_nonneg _) (abs_coord_cast_le_radius x i) n)

private theorem coordDerivIter_fourierReal_tsum {f : Site dd → ℝ}
    (hf : Summable (fun x => radius x ^ 5 * |f x|)) {n : ℕ} (hn : n ≤ 5) (i : Fin dd) (k : Frequency) :
    coordDerivIter i n (fourierReal f) k =
      ∑' x, f x * ((x i : ℝ) ^ n * iteratedDeriv n Real.cos (phase k x)) := by
  rw [coordDerivIter_at]
  simp_rw [fourierReal_tsum_cos (hasMoment_of_radius_five hf).1]
  let term (x : Site dd) (t : ℝ) := f x * Real.cos (phase (k + Pi.single i t) x)
  have hterm (x : Site dd) : ContDiff ℝ 5 (term x) := by
    simp only [term, phase_add_single]
    fun_prop
  have hd (j : ℕ) (x : Site dd) (t : ℝ) :
      iteratedDeriv j (term x) t =
        f x * ((x i : ℝ) ^ j * iteratedDeriv j Real.cos (phase (k + Pi.single i t) x)) := by
    rw [show term x = fun t => f x * Real.cos (phase (k + Pi.single i t) x) from rfl,
      iteratedDeriv_const_mul_field, ← coordDerivIter_line i j (fun q => Real.cos (phase q x)) k t,
      coordDerivIter_cosPhase]
  have hbound (j : ℕ) (x : Site dd) (t : ℝ) (_ : (j : ℕ∞) ≤ 5) :
      ‖iteratedFDeriv ℝ j (term x) t‖ ≤ radius x ^ j * |f x| := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, hd]
    exact abs_coord_cos_term f j i _ x
  have hsum (j : ℕ) (hj : (j : ℕ∞) ≤ 5) := summable_radius_le (show j ≤ 5 by exact_mod_cast hj) hf
  have hn' : (n : ℕ∞) ≤ 5 := by exact_mod_cast hn
  change iteratedDeriv n (fun t => ∑' x, term x t) 0 = _
  have hseries := iteratedFDeriv_tsum_apply hterm hsum hbound hn' 0
  have hnorm := (hsum n hn').of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun x => hbound n x 0 hn')
  have heval := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ) ℝ => A (fun _ => 1)) hseries
  simp only [ContinuousMultilinearMap.tsum_eval hnorm.of_norm,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul, hd, Pi.single_zero, add_zero] at heval
  exact heval

private theorem coordDerivIter_polynomial_tendsto {f : Site dd → ℝ}
    (hf : Summable (fun x => radius x ^ 5 * |f x|)) {n : ℕ} (hn : n ≤ 5) (i : Fin dd) (k : Frequency) :
    Tendsto (fun s : Finset (Site dd) => coordDerivIter i n (fourierPolynomial f s) k) atTop
      (𝓝 (coordDerivIter i n (fourierReal f) k)) := by
  simp only [coordDerivIter_polynomial, coordDerivIter_fourierReal_tsum hf hn]
  exact ((summable_radius_le hn hf).of_nonneg_of_le
    (fun _ => abs_nonneg _) (abs_coord_cos_term f n i k)).of_abs.hasSum

private instance : IsProbabilityMeasure torusMeasure :=
  torusMeasure_eq.symm ▸ (inferInstance : IsProbabilityMeasure (boxMeasure dd))

private theorem character_memLp (x : Site dd) : MemLp (fun k => character k x) 2 torusMeasure := by
  exact MemLp.of_bound (character_continuous x).aestronglyMeasurable 1
    (Eventually.of_forall fun k => (character_norm k x).le)

private def characterL2 (x : Site dd) : Lp ℂ 2 torusMeasure :=
  (character_memLp x).toLp (fun k => character k x)

private theorem characterL2_orthonormal : Orthonormal ℂ characterL2 := by
  rw [orthonormal_iff_ite]
  intro x y
  rw [L2.inner_def]
  calc
    _ = torusIntegral (fun k => character k (y - x)) := by
      apply integral_congr_ae
      filter_upwards [(character_memLp x).coeFn_toLp, (character_memLp y).coeFn_toLp] with k hx hy
      rw [characterL2, characterL2, hx, hy, RCLike.inner_apply, ← character_neg,
        ← character_add, sub_eq_add_neg]
    _ = _ := by simp [MSF10.characterOrthogonality, sub_eq_zero, eq_comm]

private theorem summable_characterL2 {a : Site dd → ℂ} (ha : Summable (fun x => ‖a x‖ ^ 2)) :
    Summable (fun x => a x • characterL2 x) := by
  have h := (characterL2_orthonormal.orthogonalFamily.summable_iff_norm_sq_summable a).mpr ha
  simpa only [LinearIsometry.toSpanSingleton_apply] using h

private theorem character_re_cos (k : Frequency) (x : Site dd) :
    (character k x).re = Real.cos (phase k x) := by
  simp [character, Complex.exp_re, Complex.mul_re, Complex.mul_im]

private theorem coordDerivIter_polynomial_six (f : Site dd → ℝ) (s : Finset (Site dd))
    (i : Fin dd) (k : Frequency) :
    coordDerivIter i 6 (fourierPolynomial f s) k =
      (∑ x ∈ s, ((-((x i : ℝ) ^ 6 * f x) : ℝ) : ℂ) * character k x).re := by
  rw [coordDerivIter_polynomial, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcos : iteratedDeriv 6 Real.cos (phase k x) = -Real.cos (phase k x) := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Real.iteratedDeriv_even_cos]
    norm_num [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
  change f x * ((x i : ℝ) ^ 6 * iteratedDeriv 6 Real.cos (phase k x)) =
    (((-((x i : ℝ) ^ 6 * f x) : ℝ) : ℂ) * character k x).re
  rw [hcos, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, character_re_cos]
  ring

private theorem memLp_two_of_continuous {f : Frequency → ℝ} (hf : Continuous f) :
    MemLp f 2 torusMeasure :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr (integrable_torus_of_continuous (hf.pow 2))

private theorem polyCoordMemLp (f : Site dd → ℝ) (s : Finset (Site dd)) (i : Fin dd) (n : ℕ) :
    MemLp (coordDerivIter i n (fourierPolynomial f s)) 2 torusMeasure :=
  memLp_two_of_continuous (contDiff_coordDerivIter (m := 0)
    ((fourierPolynomial_contDiff f s).of_le le_top) i).continuous

private theorem sixDerivativePolynomial_tendsto_L2 {f : Site dd → ℝ}
    (hf : Summable (fun x => radius x ^ 12 * |f x| ^ 2)) (i : Fin dd) :
    ∃ d6 : Lp ℝ 2 torusMeasure,
      Tendsto (fun s : Finset (Site dd) =>
        (polyCoordMemLp f s i 6).toLp
          (coordDerivIter i 6 (fourierPolynomial f s))) atTop (𝓝 d6) := by
  let a (x : Site dd) : ℂ := ((-((x i : ℝ) ^ 6 * f x) : ℝ) : ℂ)
  have ha : Summable (fun x => ‖a x‖ ^ 2) := by
    refine hf.of_nonneg_of_le (fun _ => sq_nonneg _) fun x => ?_
    have hcoord : |(x i : ℝ)| ≤ radius x := by
      have h := abs_coord_le_latticeNorm x i
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      exact h.trans (le_add_of_nonneg_left zero_le_one)
    rw [show ‖a x‖ ^ 2 = |(x i : ℝ)| ^ 12 * |f x| ^ 2 by
      simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_pow, mul_pow, ← pow_mul]]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcoord _) (sq_nonneg _)
  let re : Lp ℂ 2 torusMeasure →L[ℝ] Lp ℝ 2 torusMeasure := Complex.reCLM.compLpL 2 torusMeasure
  refine ⟨re (∑' x, a x • characterL2 x), ?_⟩
  have hs : Tendsto (fun s : Finset (Site dd) => ∑ x ∈ s, a x • characterL2 x) atTop
      (𝓝 (∑' x, a x • characterL2 x)) := (summable_characterL2 ha).hasSum
  apply ((re.continuous.tendsto _).comp hs).congr
  intro s
  apply Lp.ext
  have hterm (x : Site dd) : (a x • characterL2 x : Lp ℂ 2 torusMeasure) =ᵐ[torusMeasure]
      fun k => a x * character k x := by
    filter_upwards [Lp.coeFn_smul (a x) (characterL2 x), (character_memLp x).coeFn_toLp] with k hk hc
    exact hk.trans (congrArg (fun z : ℂ => a x * z) hc)
  filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.reCLM (∑ x ∈ s, a x • characterL2 x),
    Lp.coeFn_finsetSum s (fun x => a x • characterL2 x), ae_all_iff.mpr hterm,
    (polyCoordMemLp f s i 6).coeFn_toLp] with k hRe hSum hX hDst
  rw [hDst, coordDerivIter_polynomial_six]
  change (re (∑ x ∈ s, a x • characterL2 x)) k = (∑ x ∈ s, a x * character k x).re
  rw [show (re (∑ x ∈ s, a x • characterL2 x)) k = _ from hRe]
  rw [hSum]
  simp only [Finset.sum_apply, hX]
  rfl

private theorem torusIntegral_mul_eq_inner {f g : Frequency → ℝ}
    (hf : MemLp f 2 torusMeasure) (hg : MemLp g 2 torusMeasure) :
    torusIntegral (fun k => f k * g k) = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with k hk hkg
  rw [hk, hkg, Real.inner_apply, mul_comm]

private theorem tendsto_torusIntegral_mul_of_L2 {ι : Type*} {l : Filter ι}
    {f : ι → Frequency → ℝ} (hf : ∀ t, MemLp (f t) 2 torusMeasure)
    {v : Lp ℝ 2 torusMeasure} (h : Tendsto (fun t => (hf t).toLp (f t)) l (𝓝 v))
    {g : Frequency → ℝ} (hg : MemLp g 2 torusMeasure) :
    Tendsto (fun t => torusIntegral (fun k => f t k * g k)) l
      (𝓝 (torusIntegral (fun k => v k * g k))) := by
  rw [torusIntegral_mul_eq_inner (Lp.memLp v) hg, Lp.toLp_coeFn]
  exact (h.inner tendsto_const_nhds).congr (fun t => (torusIntegral_mul_eq_inner (hf t) hg).symm)

private theorem abs_fourierPolynomial_le {f : Site dd → ℝ} (hf : Summable (fun x => |f x|))
    (s : Finset (Site dd)) (k : Frequency) : |fourierPolynomial f s k| ≤ ∑' x, |f x| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => ?_).trans
    (hf.sum_le_tsum s (fun _ _ => abs_nonneg _)))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem fourierReal_weak_six {f : Site dd → ℝ}
    (hf : Summable (fun x => radius x ^ 5 * |f x|))
    (hf₂ : Summable (fun x => radius x ^ 12 * |f x| ^ 2)) (i : Fin dd) :
    ∃ d6 : Lp ℝ 2 torusMeasure, HasTorusWeakCoordDeriv i 6 (fourierReal f) d6 ∧
      Tendsto (fun s : Finset (Site dd) => (polyCoordMemLp f s i 6).toLp
        (coordDerivIter i 6 (fourierPolynomial f s))) atTop (𝓝 d6) := by
  obtain ⟨d6, hd6⟩ := sixDerivativePolynomial_tendsto_L2 hf₂ i
  have hL2 : MemLp d6 2 torusMeasure := Lp.memLp d6
  refine ⟨d6, ⟨integrable_torus_of_continuous (fourierReal_contDiff_and_bound hf).1.continuous,
    hL2.integrable (by norm_num), ?_⟩, hd6⟩
  intro φ hp hφ
  let ψ := coordDerivIter i 6 φ
  have hψ : Continuous ψ := (contDiff_coordDerivIter (m := 0) (hφ.of_le le_top) i).continuous
  have hTest := tendsto_torusIntegral_mul_of_L2 (fun s => polyCoordMemLp f s i 6) hd6
    (memLp_two_of_continuous hφ.continuous)
  have hAbs := (hasMoment_of_radius_five hf).1
  let M := ∑' x, |f x|
  have hlim : Tendsto (fun s : Finset (Site dd) => torusIntegral (fun k => fourierPolynomial f s k * ψ k))
      atTop (𝓝 (torusIntegral (fun k => fourierReal f k * ψ k))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k => M * |ψ k|)
      (Eventually.of_forall fun s => ((fourierPolynomial_contDiff f s).continuous.mul hψ).aestronglyMeasurable)
      (Eventually.of_forall fun s => Eventually.of_forall fun k => ?_)
      ((integrable_torus_of_continuous hψ).abs.const_mul M) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_fourierPolynomial_le hAbs s k) (abs_nonneg _)
    · refine Eventually.of_forall fun k => ?_
      have h := coordDerivIter_polynomial_tendsto hf (n := 0) (by decide) i k
      exact h.mul_const (ψ k)
  have hTestsEq (s : Finset (Site dd)) :=
    (torusWeakCoordDeriv_of_contDiff ((fourierPolynomial_contDiff f s).of_le (show (6 : WithTop ℕ∞) ≤ ⊤ from le_top))
      (fourierPolynomial_periodic f s) i).2.2 φ hp hφ
  exact tendsto_nhds_unique hTest ((hlim.const_mul ((-1 : ℝ) ^ 6)).congr (fun s => (hTestsEq s).symm))

/-- [PROVED] The two critical kernels have sixth weak coordinate derivatives in `L²`.
The Fourier polynomials converge in `L²` after six coordinate derivatives. -/
theorem claim21_kernel_weak_six {lace : Site dd → ℝ}
    (hMoment : Summable (fun x => (1 + latticeNorm x) ^ (11 / 2 : ℝ) * |lace x|))
    (hDecay : ∃ C : ℝ, 0 < C ∧ ∀ x, |lace x| ≤ C / (1 + latticeNorm x) ^ 11) (i : Fin dd) :
    let g := fourierReal (Hara.numerator lace)
    let K := fourierReal (Hara.stepKernel lace)
    ∃ d6g d6K : Frequency → ℝ,
      HasTorusWeakCoordDeriv i 6 g d6g ∧ MemLp d6g 2 torusMeasure ∧
      HasTorusWeakCoordDeriv i 6 K d6K ∧ MemLp d6K 2 torusMeasure := by
  obtain ⟨C, _, hC⟩ := hDecay
  have hg := summable_radius_numerator 5 (summable_radius_five hMoment)
  have hK := summable_radius_stepKernel 5 hg
  have hg₁ := summable_radius_le (by decide : 1 ≤ 5) hg
  have hK₁ := summable_radius_le (by decide : 1 ≤ 5) hK
  have hg₂ := summable_radius_twelve_square (by simpa only [pow_one] using hg₁) (numerator_decay 11 hC)
  have hK₂ := summable_radius_twelve_square (by simpa only [pow_one] using hK₁)
    (stepKernel_decay 11 (numerator_decay 11 hC))
  obtain ⟨dg, hdg, _⟩ := fourierReal_weak_six hg hg₂ i
  obtain ⟨dK, hdK, _⟩ := fourierReal_weak_six hK hK₂ i
  exact ⟨dg, dK, hdg, Lp.memLp dg, hdK, Lp.memLp dK⟩

private theorem tau_radial_six_of_coordinates {C : ℝ}
    (h : ∀ i x, |(x i : ℝ)| ^ 6 * tau pc x ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, tau pc x ≤ B / radius x ^ 6 := by
  let D := 2 * (1 + Real.sqrt dd)
  have hD : 0 < D := by positivity
  refine ⟨D ^ 6 * max 1 C, mul_pos (pow_pos hD _) (zero_lt_one.trans_le (le_max_left _ _)), fun x => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin dd)) Finset.univ_nonempty
    (fun j => (x j).natAbs)
  have hm : |(x i : ℝ)| = (WP2.rad x : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact congrArg (fun n : ℕ => (n : ℝ)) hi.symm
  let m := max 1 |(x i : ℝ)|
  have hr : radius x ≤ D * m := by
    refine (one_add_latticeNorm_le x).trans ?_
    rw [← hm]
    change (1 + Real.sqrt dd) * (1 + |(x i : ℝ)|) ≤ (2 * (1 + Real.sqrt dd)) * m
    rw [mul_comm 2, mul_assoc, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) (by positivity)
  have ht : m ^ 6 * tau pc x ≤ max 1 C := by
    by_cases H : |(x i : ℝ)| ≤ 1
    · dsimp only [m]
      rw [max_eq_left H, one_pow, one_mul]
      exact (measureReal_le_one : tau pc x ≤ 1).trans (le_max_left _ _)
    · dsimp only [m]
      rw [max_eq_right (le_of_not_ge H)]
      exact (h i x).trans (le_max_right _ _)
  apply (le_div_iff₀ (pow_pos (radius_pos x) _)).mpr
  rw [mul_comm (tau pc x)]
  calc
    _ ≤ (D * m) ^ 6 * tau pc x := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (radius_nonneg x) hr _) (tau_nonneg pc x)
    _ = D ^ 6 * (m ^ 6 * tau pc x) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (pow_nonneg hD.le _)

private theorem lace_decay_twelve {lace : Site dd → ℝ} (hMarked : Hara.MarkedEstimates lace)
    {C : ℝ} (hC : 0 < C) (h : ∀ x, tau pc x ≤ C / radius x ^ 6) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |lace x| ≤ B / radius x ^ 12 := by
  let m (x : Site dd) := max 1 (latticeNorm x)
  have hm (x : Site dd) : 0 < m x := zero_lt_one.trans_le (le_max_left _ _)
  have hmr (x : Site dd) : m x ≤ radius x := by
    exact max_le (one_le_radius x) (le_add_of_nonneg_left zero_le_one)
  have ht (x : Site dd) : tau pc x ≤ C * m x ^ (-(6 : ℝ)) := by
    rw [Real.rpow_neg (hm x).le, show m x ^ (6 : ℝ) = m x ^ (6 : ℕ) by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (m x) 6,
      ← div_eq_mul_inv]
    exact (h x).trans (div_le_div_of_nonneg_left hC.le (pow_pos (hm x) _) (pow_le_pow_left₀ (hm x).le (hmr x) _))
  obtain ⟨B, hB, hB'⟩ := hMarked.1 6 (by norm_num) (by norm_num) ⟨C, hC, ht⟩
  let S := (2 : ℝ) ^ 12 * B + |lace 0|
  refine ⟨S, add_pos_of_pos_of_nonneg (by positivity) (abs_nonneg _), fun x => ?_⟩
  by_cases hx : x = 0
  · subst x
    rw [radius_zero, one_pow, div_one]
    exact le_add_of_nonneg_left (by positivity)
  · have hdecay := hB' x hx
    change |lace x| ≤ B * m x ^ (-2 * 6 : ℝ) at hdecay
    rw [show (-2 * 6 : ℝ) = -(12 : ℝ) by norm_num, Real.rpow_neg (hm x).le,
      show m x ^ (12 : ℝ) = m x ^ (12 : ℕ) by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (m x) 12, ← div_eq_mul_inv] at hdecay
    have hr : radius x ≤ 2 * m x := by
      dsimp [m]
      linarith only [le_max_left 1 (latticeNorm x), le_max_right 1 (latticeNorm x)]
    apply (le_div_iff₀ (pow_pos (radius_pos x) _)).mpr
    calc
      _ ≤ |lace x| * (2 * m x) ^ 12 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (radius_nonneg x) hr _) (abs_nonneg _)
      _ = (2 : ℝ) ^ 12 * (|lace x| * m x ^ 12) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ 12 * B := mul_le_mul_of_nonneg_left
        ((le_div_iff₀ (pow_pos (hm x) _)).mp hdecay) (by norm_num)
      _ ≤ S := le_add_of_nonneg_right (abs_nonneg _)

private theorem fourier_at_zero (f : Site dd → ℝ) :
    fourier (fun x => (f x : ℂ)) 0 = ((∑' x, f x : ℝ) : ℂ) := by
  simp only [fourier, character, phase, Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_tsum]

/-- [PROVED] The sixth-order coordinate decay bound suffices for the critical asymptotic.
The marked estimate is Hara v3, Lemma 1.7, (1.46). The last step applies Hara v3,
Corollary 1.6, (1.41), to its spatial kernel hypotheses. -/
theorem claim21_asymptotic_of_coordinate_decay (hara : HaraInput) {lace : Site dd → ℝ}
    (hExpansion : Hara.CriticalExpansion lace) (hMarked : Hara.MarkedEstimates lace)
    (hSym : ∀ x σ sign, lace (signedPermutation x σ sign) = lace x)
    (hMoment : Summable (fun x => (1 + latticeNorm x) ^ (11 / 2 : ℝ) * |lace x|))
    (hCoord : ∃ C : ℝ, 0 < C ∧ ∀ i x, |(x i : ℝ)| ^ 6 * tau pc x ≤ C) :
    (∃ C : ℝ, 0 < C ∧ (∀ i x, |(x i : ℝ)| ^ 6 * tau pc x ≤ C) ∧
      ∀ x, tau pc x ≤ C / (1 + latticeNorm x) ^ 6 ∧ |lace x| ≤ C / (1 + latticeNorm x) ^ 12 ∧
        |Hara.numerator lace x| ≤ C / (1 + latticeNorm x) ^ 12 ∧
        |Hara.stepKernel lace x| ≤ C / (1 + latticeNorm x) ^ 12) ∧ criticalAsymptotic := by
  let g := Hara.numerator lace
  let K := Hara.stepKernel lace
  obtain ⟨P, hP, hP'⟩ := hCoord
  obtain ⟨Q, hQ, hQ'⟩ := tau_radial_six_of_coordinates hP'
  obtain ⟨B, hB, hB'⟩ := lace_decay_twelve hMarked hQ hQ'
  let C := max P (max Q (max (B + 1) (|pc| * ∑ a ∈ unitSteps dd, radius a ^ 12 * (B + 1))))
  have hC : 0 < C := hP.trans_le (le_max_left _ _)
  have hPC : P ≤ C := le_max_left _ _
  have hQC : Q ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hgC : B + 1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKC : |pc| * ∑ a ∈ unitSteps dd, radius a ^ 12 * (B + 1) ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hgBound := numerator_decay 12 hB'
  have hKBound := stepKernel_decay 12 hgBound
  have hdecay (x : Site dd) : tau pc x ≤ C / radius x ^ 6 ∧ |lace x| ≤ C / radius x ^ 12 ∧
      |g x| ≤ C / radius x ^ 12 ∧ |K x| ≤ C / radius x ^ 12 :=
    ⟨(hQ' x).trans (div_le_div_of_nonneg_right hQC (pow_nonneg (radius_nonneg x) _)),
      (hB' x).trans (div_le_div_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans hgC)
        (pow_nonneg (radius_nonneg x) _)),
      (hgBound x).trans (div_le_div_of_nonneg_right hgC (pow_nonneg (radius_nonneg x) _)),
      (hKBound x).trans (div_le_div_of_nonneg_right hKC (pow_nonneg (radius_nonneg x) _))⟩
  refine ⟨⟨C, hC, fun i x => (hP' i x).trans hPC, hdecay⟩, ?_⟩
  have hgSum := summable_radius_numerator 5 (summable_radius_five hMoment)
  have hKSum := summable_radius_stepKernel 5 hgSum
  have hgMom := hasMoment_of_radius_five hgSum
  have hKMom := hasMoment_of_radius_five hKSum
  have hgSym (x : Site dd) (σ : Equiv.Perm (Fin dd)) (sign : Fin dd → Bool) :
      g (signedPermutation x σ sign) = g x := by
    have hZ : signedPermutation x σ sign = 0 ↔ x = 0 := (signedEquiv σ sign).map_eq_zero_iff
    simp only [g, Hara.numerator, hZ, hSym]
  have hKSym (x : Site dd) (σ : Equiv.Perm (Fin dd)) (sign : Fin dd → Bool) :
      K (signedPermutation x σ sign) = K x := by
    exact congrArg ((20 * pc) * ·) (conv_symmetric J_symmetric hgSym x σ sign)
  have hKzero : (∑' x, K x) = 1 := by
    simpa only [fourierReal, fourier_at_zero, Complex.ofReal_re] using hExpansion.2.2.2.2.2.1
  have hgzero : 0 < ∑' x, g x := by
    have hKConv : fourier (fun x => (K x : ℂ)) 0 =
        ((20 * pc : ℝ) : ℂ) * fourier (fun x => (conv J g x : ℂ)) 0 := by
      simp only [K, g, Hara.stepKernel, fourier, Complex.ofReal_mul, mul_assoc, tsum_mul_left]
    rw [MSF10.fourierConvolution J g (by simpa only [abs_of_nonneg (J_nonneg _)] using J_summable)
      hgMom.1, fourier_at_zero, fourier_at_zero, fourier_at_zero, J_sum, hKzero, Complex.ofReal_one,
      one_mul, ← Complex.ofReal_mul] at hKConv
    have hmass : (1 : ℝ) = (20 * pc) * ∑' x, g x := by exact_mod_cast hKConv
    exact pos_of_mul_pos_right (hmass ▸ (zero_lt_one : (0 : ℝ) < 1)) (by positivity [source_pc_pos])
  obtain ⟨c, _, hc, _, hElliptic⟩ := hExpansion.2.2.2.2.2.2
  have hell (k : Frequency) (hk : k ∈ torusBox) : c * frequencyNorm k ^ 2 ≤ 1 - fourierReal K k := by
    by_cases hk₀ : k = 0
    · subst k
      rw [hExpansion.2.2.2.2.2.1]
      simp [frequencyNorm]
    · rw [sq_frequencyNorm]
      exact (hElliptic k hk hk₀).1
  have hspace (x : Site dd) :
      |K x| ≤ C / max 1 (latticeNorm x) ^ 12 ∧ |g x| ≤ C / max 1 (latticeNorm x) ^ 10 := by
    let m := max 1 (latticeNorm x)
    have hm : 1 ≤ m := le_max_left _ _
    have hr : m ≤ radius x := max_le (one_le_radius x) (le_add_of_nonneg_left zero_le_one)
    have ht : C / radius x ^ 12 ≤ C / m ^ 12 := div_le_div_of_nonneg_left hC.le
      (pow_pos (zero_lt_one.trans_le hm) _) (pow_le_pow_left₀ (zero_le_one.trans hm) hr _)
    exact ⟨(hdecay x).2.2.2.trans ht, (hdecay x).2.2.1.trans (ht.trans
      (div_le_div_of_nonneg_left hC.le (pow_pos (zero_lt_one.trans_le hm) _)
        (pow_le_pow_right₀ hm (by decide))))⟩
  obtain ⟨hSecond, hlim⟩ := hara.gaussianAsymptotic g K (fun x σ sign => ⟨hgSym x σ sign, hKSym x σ sign⟩)
    hgMom.1 hKMom.1 hKMom.2 hKzero ⟨c, hc, hell⟩ ⟨C, hC, hspace⟩
  have hconst : 0 < greenAsymptoticConstant dd := by
    unfold greenAsymptoticConstant
    exact div_pos (mul_pos (by norm_num [dd]) (Real.Gamma_pos_of_pos (by norm_num [dd]))) (by positivity)
  refine ⟨_, div_pos (mul_pos hconst hgzero) hSecond, ?_⟩
  convert hlim using 1
  funext x
  rw [hExpansion.2.2.2.1 x]
  rfl

private theorem TorusPeriodic.reduceToBox {f : Frequency → ℝ} (hf : TorusPeriodic f) (k : Frequency) :
    ∃ q ∈ torusBox, f k = f q := by
  let P := 2 * Real.pi
  have hP : 0 < P := Real.two_pi_pos
  let n (i : Fin dd) := ⌊(k i + Real.pi) / P⌋
  let q : Frequency := fun i => k i - (n i : ℝ) * P
  have hshift : k = q + ∑ i : Fin dd, n i • Pi.single i P := by
    funext j
    simp only [q, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    simp only [Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, zsmul_eq_mul]
    ring
  refine ⟨q, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · have hh : (n i : ℝ) ≤ (k i + Real.pi) / P := Int.floor_le _
    have := (le_div_iff₀ hP).mp hh
    change -Real.pi ≤ k i - (n i : ℝ) * P
    linarith
  · have hh : (k i + Real.pi) / P < (n i : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ hP).mp hh
    change k i - (n i : ℝ) * P ≤ Real.pi
    dsimp [P] at *
    linarith
  rw [hshift]
  generalize (Finset.univ : Finset (Fin dd)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let p : Frequency := n i • Pi.single i P
    rw [Finset.sum_insert hi]
    change f (q + (p + ∑ j ∈ s, n j • Pi.single j P)) = f q
    rw [add_left_comm, add_comm p]
    exact ((hf i).zsmul (n i) _).trans ih

private def polynomialError (f : Site dd → ℝ) (s : Finset (Site dd)) : ℝ :=
  ∑' x : {x : Site dd // x ∉ s}, |f x.1|

private theorem abs_fourierReal_sub_polynomial_le {f : Site dd → ℝ} (hf : Summable (fun x => |f x|))
    (s : Finset (Site dd)) (k : Frequency) :
    |fourierReal f k - fourierPolynomial f s k| ≤ polynomialError f s := by
  let a (x : Site dd) := f x * Real.cos (phase k x)
  have ha (x : Site dd) : ‖a x‖ ≤ |f x| := by
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have H := hf.of_nonneg_of_le (fun _ => norm_nonneg _) ha
  rw [fourierReal_tsum_cos hf, fourierPolynomial]
  change |(∑' x, a x) - ∑ x ∈ s, a x| ≤ _
  rw [← H.of_norm.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
  have htail := H.subtype ({x | x ∉ s} : Set (Site dd))
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm htail).trans (htail.tsum_le_tsum (fun x => ha x.val) (hf.subtype _))

private def regularization (f : Site dd → ℝ) (s : Finset (Site dd)) : ℝ :=
  polynomialError f s + 1 / ((s.card : ℝ) + 1)

private theorem regularization_tendsto_zero (f : Site dd → ℝ) :
    Tendsto (regularization f) atTop (𝓝 0) := by
  change Tendsto (fun s : Finset (Site dd) => (∑' x : {x : Site dd // x ∉ s}, |f x.1|) +
    1 / ((s.card : ℝ) + 1)) atTop (𝓝 0)
  simpa only [Function.comp_apply, zero_add] using
    (tendsto_tsum_compl_atTop_zero (fun x => |f x|)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_card_atTop_atTop)

private theorem contDiff_quotientApprox_den {f : Site dd → ℝ} (h : Summable (fun x => |f x|))
    (hf : ∀ k ∈ torusBox, 0 ≤ 1 - fourierReal f k) (s : Finset (Site dd)) (k : Frequency) :
    0 < 1 - (fourierPolynomial f s k - regularization f s) := by
  have hnonneg : 0 ≤ 1 - fourierReal f k := by
    obtain ⟨q, hq, heq⟩ := (fourierReal_periodic h).reduceToBox k
    rw [heq]
    exact hf q hq
  have hδ := (abs_le.mp (abs_fourierReal_sub_polynomial_le h s k)).1
  have hε : 0 < (1 : ℝ) / ((s.card : ℝ) + 1) := by positivity
  unfold regularization
  linarith

private theorem coordDerivIter_sub_const {f : Frequency → ℝ} {n : ℕ} (hn : 0 < n)
    (c : ℝ) (i : Fin dd) (k : Frequency) :
    coordDerivIter i n (fun q => f q - c) k = coordDerivIter i n f k := by
  simpa only [coordDerivIter_at, sub_eq_neg_add] using
    (iteratedDeriv_const_add hn (-c) (f := fun t => f (k + Pi.single i t)) (x := 0))

private theorem abs_coordDerivIter_polynomial_le {f : Site dd → ℝ}
    (hf : Summable (fun x => radius x ^ 5 * |f x|)) {n : ℕ} (hn : n ≤ 5)
    (s : Finset (Site dd)) (i : Fin dd) (k : Frequency) :
    |coordDerivIter i n (fourierPolynomial f s) k| ≤ ∑' x, radius x ^ 5 * |f x| := by
  rw [coordDerivIter_polynomial]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => ?_).trans
    (hf.sum_le_tsum s (fun x _ => mul_nonneg (pow_nonneg (radius_nonneg x) _) (abs_nonneg _))))
  exact (abs_coord_cos_term f n i k x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_radius x) hn) (abs_nonneg _))

private theorem abs_coordDerivIter_polynomial_one {f : Site dd → ℝ}
    (hf : Summable (fun x => radius x ^ 5 * |f x|)) (s : Finset (Site dd)) (i : Fin dd) (k : Frequency) :
    |coordDerivIter i 1 (fourierPolynomial f s) k| ≤ (10 * ∑' x, radius x ^ 5 * |f x|) * frequencyNorm k := by
  let r := frequencyNorm k
  have hr : 0 ≤ r := frequencyNorm_nonneg k
  simp only [coordDerivIter_polynomial, iteratedDeriv_one, Real.deriv_cos]
  have hterm (x : Site dd) : |f x * ((x i : ℝ) ^ 1 * (-Real.sin) (phase k x))| ≤
      (10 * r) * (radius x ^ 5 * |f x|) := by
    have hph : |phase k x| ≤ 10 * radius x * r := by
      rw [← phaseMap_apply, ← Real.norm_eq_abs]
      exact ((phaseMap x).le_opNorm k).trans (mul_le_mul (norm_phaseMap_le x) (norm_le_frequencyNorm k)
        (norm_nonneg _) (by positivity [radius_pos x]))
    simp only [pow_one, Pi.neg_apply, abs_neg, abs_mul]
    calc
      _ ≤ |f x| * (radius x * (10 * radius x * r)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (abs_coord_cast_le_radius x i) (Real.abs_sin_le_abs.trans hph)
          (abs_nonneg _) (radius_nonneg x)) (abs_nonneg _)
      _ = (10 * r) * (radius x ^ 2 * |f x|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (one_le_radius x) (by decide)) (abs_nonneg _)) (mul_nonneg (by norm_num) hr)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => hterm x).trans ?_)
  rw [← Finset.mul_sum, mul_right_comm 10]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hf.sum_le_tsum s (fun x _ => mul_nonneg (pow_nonneg (radius_nonneg x) _) (abs_nonneg _)))
    (by norm_num)) hr

private theorem memLp_two_of_square_majorant {f b : Frequency → ℝ}
    (hf : AEStronglyMeasurable f torusMeasure) (hb : Integrable (fun k => b k ^ 2) torusMeasure)
    (h : ∀ᵐ k ∂torusMeasure, |f k| ≤ b k) : MemLp f 2 torusMeasure := by
  refine (memLp_two_iff_integrable_sq hf).mpr (hb.mono' (hf.pow 2) ?_)
  filter_upwards [h] with k hk
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (f k)]
  exact pow_le_pow_left₀ (abs_nonneg _) hk 2

private theorem tendsto_toLp_two_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Frequency → ℝ} {g b : Frequency → ℝ}
    (hf : ∀ s, MemLp (f s) 2 torusMeasure) (hg : MemLp g 2 torusMeasure)
    (hb : Integrable (fun k => b k ^ 2) torusMeasure)
    (hB : ∀ᶠ s in l, ∀ᵐ k ∂torusMeasure, |f s k - g k| ≤ b k)
    (hlim : ∀ᵐ k ∂torusMeasure, Tendsto (fun s => f s k) l (𝓝 (g k))) :
    Tendsto (fun s => (hf s).toLp (f s)) l (𝓝 (hg.toLp g)) := by
  have hnorm (s : ι) : torusIntegral (fun k => (f s k - g k) ^ 2) =
      ‖(hf s).toLp (f s) - hg.toLp g‖ ^ 2 := by
    conv_lhs => simp only [pow_two]
    change (torusIntegral fun k => (f s - g) k * (f s - g) k) = _
    rw [torusIntegral_mul_eq_inner ((hf s).sub hg) ((hf s).sub hg), MemLp.toLp_sub,
      real_inner_self_eq_norm_sq]
  have H : Tendsto (fun s => torusIntegral (fun k => (f s k - g k) ^ 2)) l (𝓝 0) := by
    have H' := tendsto_integral_filter_of_dominated_convergence (F := fun s k => (f s k - g k) ^ 2)
      (fun k => b k ^ 2) (Eventually.of_forall fun s => (((hf s).aestronglyMeasurable.sub hg.aestronglyMeasurable).pow 2))
      (hB.mono fun s hs => hs.mono fun k h => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (f s k - g k)]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2) hb
      (f := fun _ => (0 : ℝ)) (hlim.mono fun k hk => by
        simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using (hk.sub_const (g k)).pow 2)
    simpa only [torusIntegral, integral_zero] using H'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp H
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr (fun s => by simp only [Function.comp_apply, hnorm, Real.sqrt_sq (norm_nonneg _)])

private theorem integrable_inv_frequency_four_sq (A : ℝ) :
    Integrable (fun k => (A / frequencyNorm k ^ 4) ^ 2) torusMeasure := by
  simp_rw [div_pow, ← pow_mul]
  exact (integrable_inv_frequency_pow (n := 8) (by decide)).const_mul (A ^ 2)

private theorem tendsto_weighted_derivative_test {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → Frequency → ℝ} (hF : ∀ s, MemLp (F s) 2 torusMeasure)
    {v : Lp ℝ 2 torusMeasure} (hv : Tendsto (fun s => (hF s).toLp (F s)) l (𝓝 v))
    {a : ι → Frequency → ℝ} {b : Frequency → ℝ} (ha : ∀ s, Measurable (a s)) (hb : Measurable b)
    {A : ℝ} (hA : 0 ≤ A) (haBound : ∀ s, ∀ᵐ k ∂torusMeasure, |a s k| ≤ A / frequencyNorm k ^ 4)
    (hbBound : ∀ᵐ k ∂torusMeasure, |b k| ≤ A / frequencyNorm k ^ 4)
    (hab : ∀ᵐ k ∂torusMeasure, Tendsto (fun s => a s k) l (𝓝 (b k)))
    {φ : Frequency → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hφBound : ∀ᵐ k ∂torusMeasure, |φ k| ≤ M) :
    Tendsto (fun s => torusIntegral (fun k => F s k * (a s k * φ k))) l
      (𝓝 (torusIntegral (fun k => v k * (b k * φ k)))) := by
  have H (g : Frequency → ℝ) (hg : ∀ᵐ k ∂torusMeasure, |g k| ≤ A / frequencyNorm k ^ 4) :
      ∀ᵐ k ∂torusMeasure, |g k * φ k| ≤ (A * M) / frequencyNorm k ^ 4 := by
    filter_upwards [hg, hφBound] with k hk hφk
    rw [abs_mul, mul_div_right_comm]
    exact mul_le_mul hk hφk (abs_nonneg _) (div_nonneg hA (pow_nonneg (frequencyNorm_nonneg _) _))
  have hm := integrable_inv_frequency_four_sq (A * M)
  have haLp (s : ι) := memLp_two_of_square_majorant ((ha s).mul hφ).aestronglyMeasurable hm (H (a s) (haBound s))
  have hbLp := memLp_two_of_square_majorant (hb.mul hφ).aestronglyMeasurable hm (H b hbBound)
  have hdiff : ∀ᶠ s in l, ∀ᵐ k ∂torusMeasure,
      |a s k * φ k - b k * φ k| ≤ (2 * (A * M)) / frequencyNorm k ^ 4 := by
    refine Eventually.of_forall fun s => ?_
    filter_upwards [H (a s) (haBound s), H b hbBound] with k hs hk
    rw [mul_div_assoc, two_mul]
    exact (abs_sub _ _).trans (add_le_add hs hk)
  have hToLp := tendsto_toLp_two_of_dominated haLp hbLp (integrable_inv_frequency_four_sq _) hdiff
    (hab.mono fun k hk => hk.mul_const (φ k))
  change Tendsto (fun s => torusIntegral (fun k => F s k * (a s * φ) k)) l
    (𝓝 (torusIntegral (fun k => v k * (b * φ) k)))
  rw [torusIntegral_mul_eq_inner (Lp.memLp v) hbLp, Lp.toLp_coeFn]
  exact (hv.inner hToLp).congr (fun s => (torusIntegral_mul_eq_inner (hF s) (haLp s)).symm)

private def quotientLower (i : Fin dd) (K u : Frequency → ℝ) (k : Frequency) : ℝ :=
  (∑ l ∈ Finset.range 5, (Nat.choose 6 (l + 1) : ℝ) *
    coordDerivIter i (l + 1) K k * coordDerivIter i (6 - (l + 1)) u k) / (1 - K k)

private theorem abs_quotientLower_le {K u : Frequency → ℝ} {k : Frequency} {c A B : ℝ}
    (i : Fin dd) (hr : 0 < frequencyNorm k) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : c * frequencyNorm k ^ 2 ≤ 1 - K k)
    (hK : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → |coordDerivIter i j K k| * frequencyNorm k ^ j ≤ A * frequencyNorm k ^ 2)
    (hu : ∀ j ≤ 5, |coordDerivIter i j u k| * frequencyNorm k ^ (2 + j) ≤ B) :
    |quotientLower i K u k| ≤ ((∑ l ∈ Finset.range 5, (Nat.choose 6 (l + 1) : ℝ)) * (A * B) / c) /
      frequencyNorm k ^ 8 := by
  let r := frequencyNorm k
  let D := 1 - K k
  have hD₀ : 0 < D := (mul_pos hc (pow_pos hr 2)).trans_le hD
  have hw (l : ℕ) (hl : l ∈ Finset.range 5) :
      |(Nat.choose 6 (l + 1) : ℝ) * coordDerivIter i (l + 1) K k *
          coordDerivIter i (6 - (l + 1)) u k| * r ^ 6 ≤ (Nat.choose 6 (l + 1) : ℝ) * (A * B) := by
    have hl' : l + 1 ≤ 5 := Finset.mem_range.mp hl
    have H : 0 ≤ (Nat.choose 6 (l + 1) : ℝ) := Nat.cast_nonneg _
    apply le_of_mul_le_mul_right _ (pow_pos hr 2)
    simp only [abs_mul, abs_of_nonneg H]
    calc
      _ = ((Nat.choose 6 (l + 1) : ℝ) * |coordDerivIter i (l + 1) K k| *
          |coordDerivIter i (6 - (l + 1)) u k|) * (r ^ 6 * r ^ 2) := by change _ * r ^ 6 * r ^ 2 = _; ring
      _ = (Nat.choose 6 (l + 1) : ℝ) *
          ((|coordDerivIter i (l + 1) K k| * r ^ (l + 1)) *
            (|coordDerivIter i (6 - (l + 1)) u k| * r ^ (2 + (6 - (l + 1))))) := by
        rw [show r ^ 6 * r ^ 2 = r ^ (l + 1) * r ^ (2 + (6 - (l + 1))) by
          rw [← pow_add, ← pow_add]; congr 1; omega]
        ring
      _ ≤ _ := by
        rw [mul_assoc (↑(Nat.choose 6 (l + 1)) : ℝ)]
        apply mul_le_mul_of_nonneg_left _ H
        rw [show A * B * frequencyNorm k ^ 2 = (A * r ^ 2) * B by change A * B * r ^ 2 = _; ring]
        exact mul_le_mul (hK (l + 1) (by omega) hl')
          (hu (6 - (l + 1)) (by omega)) (mul_nonneg (abs_nonneg _) (pow_nonneg hr.le _))
          (mul_nonneg hA (sq_nonneg _))
  let w (l : ℕ) := (Nat.choose 6 (l + 1) : ℝ) * coordDerivIter i (l + 1) K k *
          coordDerivIter i (6 - (l + 1)) u k
  let C := (∑ l ∈ Finset.range 5, (Nat.choose 6 (l + 1) : ℝ)) * (A * B)
  have hC : 0 ≤ C := mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (mul_nonneg hA hB)
  change |(∑ l ∈ Finset.range 5, w l) / D| ≤ (C / c) / r ^ 8
  rw [abs_div, abs_of_pos hD₀]
  calc
    _ ≤ (C / r ^ 6) / D := by
      refine div_le_div_of_nonneg_right ((le_div_iff₀ (pow_pos hr 6)).mpr ?_) hD₀.le
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr.le _)).trans ?_
      dsimp only [C]
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum hw
    _ ≤ (C / r ^ 6) / (c * r ^ 2) := div_le_div_of_nonneg_left (div_nonneg hC (pow_nonneg hr.le _))
      (mul_pos hc (pow_pos hr 2)) hD
    _ = _ := by rw [div_div, div_div, mul_left_comm, ← pow_add]

private def quotientApprox (a b : Site dd → ℝ) (s : Finset (Site dd)) (k : Frequency) : ℝ :=
  fourierPolynomial a s k / (1 - (fourierPolynomial b s k - regularization b s))

private theorem quotientApprox_tendsto_coord {a b : Site dd → ℝ}
    (ha : Summable (fun x => radius x ^ 5 * |a x|)) (hb : Summable (fun x => radius x ^ 5 * |b x|))
    (hD : ∀ q ∈ torusBox, 0 ≤ 1 - fourierReal b q) {k : Frequency} (hk : 1 - fourierReal b k ≠ 0)
    (i : Fin dd) {n : ℕ} (hn : n ≤ 5) :
    Tendsto (fun s : Finset (Site dd) => coordDerivIter i n (quotientApprox a b s) k) atTop
      (𝓝 (coordDerivIter i n (fun q => fourierReal a q / (1 - fourierReal b q)) k)) := by
  let g := fourierReal a
  let K := fourierReal b
  let g' := fourierPolynomial a
  let K' (s : Finset (Site dd)) (q : Frequency) := fourierPolynomial b s q - regularization b s
  let u := fun q => g q / (1 - K q)
  let u' := quotientApprox a b
  have hg (j : ℕ) (hj : j ≤ 5) := coordDerivIter_polynomial_tendsto ha hj i k
  have hK (j : ℕ) (hj : j ≤ 5) (hj₀ : 0 < j) :
      Tendsto (fun s => coordDerivIter i j (K' s) k) atTop (𝓝 (coordDerivIter i j K k)) := by
    simpa only [K', coordDerivIter_sub_const hj₀] using coordDerivIter_polynomial_tendsto hb hj i k
  have hDlim : Tendsto (fun s => 1 - K' s k) atTop (𝓝 (1 - K k)) := by
    have h := coordDerivIter_polynomial_tendsto hb (n := 0) (by decide) i k
    simpa only [coordDerivIter_zero, sub_zero, K', K] using
      tendsto_const_nhds.sub (h.sub (regularization_tendsto_zero b))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h₀ (s) : 1 - K' s k ≠ 0 := (contDiff_quotientApprox_den (hasMoment_of_radius_five hb).1 hD s k).ne'
    have eq (s : Finset (Site dd)) : coordDerivIter i n (u' s) k =
        (coordDerivIter i n (g' s) k + ∑ l ∈ Finset.range n, (n.choose (l + 1) : ℝ) *
          coordDerivIter i (l + 1) (K' s) k * coordDerivIter i (n - (l + 1)) (u' s) k) / (1 - K' s k) := by
      apply (eq_div_iff (h₀ s)).mpr
      rw [mul_comm]
      exact quotient_coord_identity ((fourierPolynomial_contDiff a s).of_le le_top)
        (((fourierPolynomial_contDiff b s).sub contDiff_const).of_le le_top) (h₀ s) i
    have eu : coordDerivIter i n u k =
        (coordDerivIter i n g k + ∑ l ∈ Finset.range n, (n.choose (l + 1) : ℝ) *
          coordDerivIter i (l + 1) K k * coordDerivIter i (n - (l + 1)) u k) / (1 - K k) := by
      apply (eq_div_iff hk).mpr
      rw [mul_comm]
      exact quotient_coord_identity ((fourierReal_contDiff_and_bound ha).1.of_le (by exact_mod_cast hn))
        ((fourierReal_contDiff_and_bound hb).1.of_le (by exact_mod_cast hn)) hk i
    change Tendsto (fun s => coordDerivIter i n (u' s) k) atTop (𝓝 (coordDerivIter i n u k))
    simp only [eq, eu]
    apply ((hg n hn).add (tendsto_finsetSum _ fun l hl => ?_)).div hDlim hk
    have hl' : l + 1 ≤ n := Finset.mem_range.mp hl
    have hnl : n - (l + 1) < n := by omega
    exact ((hK (l + 1) (hl'.trans hn) (by omega)).const_mul _).mul (ih _ hnl (hnl.le.trans hn))

private theorem sixth_coord_quotientApprox {g K : Frequency → ℝ} (hg : ContDiff ℝ 6 g)
    (hK : ContDiff ℝ 6 K) (i : Fin dd) {k : Frequency} (h : 1 - K k ≠ 0) :
    let u := fun q => g q / (1 - K q)
    coordDerivIter i 6 u k = quotientLower i K u k +
      ((1 - K k)⁻¹ * coordDerivIter i 6 g k + (u k / (1 - K k)) * coordDerivIter i 6 K k) := by
  let u := fun q => g q / (1 - K q)
  let w (l : ℕ) := (Nat.choose 6 (l + 1) : ℝ) * coordDerivIter i (l + 1) K k *
          coordDerivIter i (6 - (l + 1)) u k
  have H := quotient_coord_identity (j := 6) hg hK h i
  change (1 - K k) * coordDerivIter i 6 u k = coordDerivIter i 6 g k + ∑ l ∈ Finset.range (5 + 1), w l at H
  rw [Finset.sum_range_succ] at H
  have hw : w 5 = coordDerivIter i 6 K k * u k := by
    simp only [w, Nat.choose_self, Nat.cast_one, one_mul, Nat.reduceAdd, Nat.reduceSub, coordDerivIter_zero]
  rw [hw] at H
  change coordDerivIter i 6 u k = _
  calc
    _ = (coordDerivIter i 6 g k + (∑ l ∈ Finset.range 5, w l) + coordDerivIter i 6 K k * u k) / (1 - K k) := by
      apply (eq_div_iff h).mpr
      rw [mul_comm, H, add_assoc]
    _ = _ := by
      change _ = (∑ l ∈ Finset.range 5, w l) / (1 - K k) +
        ((1 - K k)⁻¹ * coordDerivIter i 6 g k + (u k / (1 - K k)) * coordDerivIter i 6 K k)
      simp only [div_eq_mul_inv]
      ring

private theorem continuous_torus_bound {φ : Frequency → ℝ} (hφ : Continuous φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ k ∂torusMeasure, |φ k| ≤ M := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc : IsCompact torusBox).image hφ).isBounded.exists_norm_le
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  filter_upwards [ae_mem_torus_punctured] with k hk
  rw [← Real.norm_eq_abs]
  exact (hB _ (mem_image_of_mem _ hk.1)).trans (le_max_right _ _)

private def TorusCoordIntegralLimit (i : Fin dd) (j : ℕ)
    (approx : Finset (Site dd) → Frequency → ℝ) (v : Frequency → ℝ) : Prop :=
  Integrable v torusMeasure ∧ ∀ φ : Frequency → ℝ, Continuous φ →
    Tendsto (fun s => torusIntegral (fun k => coordDerivIter i j (approx s) k * φ k)) atTop
      (𝓝 (torusIntegral (fun k => v k * φ k)))

private def HasTorusCoordApproximation (i : Fin dd) (u d6u : Frequency → ℝ) : Prop :=
  ∃ approx : Finset (Site dd) → Frequency → ℝ,
    (∀ s, TorusPeriodic (approx s) ∧ ContDiff ℝ 6 (approx s)) ∧
    (∀ j ≤ 5, TorusCoordIntegralLimit i j approx (coordDerivIter i j u)) ∧
    TorusCoordIntegralLimit i 6 approx d6u

private theorem HasTorusCoordApproximation.weakSix {i : Fin dd} {u d6u : Frequency → ℝ}
    (h : HasTorusCoordApproximation i u d6u) : HasTorusWeakCoordDeriv i 6 u d6u := by
  obtain ⟨approx, ha, hl, hh⟩ := h
  have h₀ := hl 0 (by decide)
  refine ⟨h₀.1, hh.1, fun φ hp hd => ?_⟩
  have hφ : Continuous (coordDerivIter i 6 φ) :=
    (contDiff_coordDerivIter (m := 0) (hd.of_le le_top) i).continuous
  refine tendsto_nhds_unique ((hh.2 φ hd.continuous).congr fun s => ?_)
    ((h₀.2 _ hφ).const_mul ((-1 : ℝ) ^ 6))
  exact (torusWeakCoordDeriv_of_contDiff (ha s).2 (ha s).1 i).2.2 φ hp hd

set_option maxHeartbeats 1500000 in
private theorem quotient_weak_six_of_weighted_kernels {a b : Site dd → ℝ}
    (ha : Summable (fun x => radius x ^ 5 * |a x|)) (hb : Summable (fun x => radius x ^ 5 * |b x|))
    (ha₂ : Summable (fun x => radius x ^ 12 * |a x| ^ 2)) (hb₂ : Summable (fun x => radius x ^ 12 * |b x| ^ 2))
    {c : ℝ} (hc : 0 < c) (hD : ∀ k ∈ torusBox, c * frequencyNorm k ^ 2 ≤ 1 - fourierReal b k) :
    let g := fourierReal a
    let K := fourierReal b
    let u := fun k => g k / (1 - K k)
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin dd, ∃ d6g d6K d6u lower : Frequency → ℝ,
      HasTorusWeakCoordDeriv i 6 g d6g ∧ MemLp d6g 2 torusMeasure ∧
      HasTorusWeakCoordDeriv i 6 K d6K ∧ MemLp d6K 2 torusMeasure ∧
      HasTorusCoordApproximation i u d6u ∧
      (∀ᵐ k ∂torusMeasure, k ≠ 0 →
        let high := d6g k / (1 - K k) + g k * d6K k / (1 - K k) ^ 2
        d6u k = lower k + high ∧ |lower k| ≤ C / frequencyNorm k ^ 8 ∧
          |high| ≤ C / frequencyNorm k ^ 4 * (|d6g k| + |d6K k|)) := by
  let g := fourierReal a
  let K := fourierReal b
  let u := fun k => g k / (1 - K k)
  let g' := fourierPolynomial a
  let K' (s : Finset (Site dd)) (k : Frequency) := fourierPolynomial b s k - regularization b s
  let u' := quotientApprox a b
  let w (k : Frequency) := frequencyNorm k
  let G := ∑' x, radius x ^ 5 * |a x|
  let P := ∑' x, radius x ^ 5 * |b x|
  have hG₀ : 0 ≤ G := tsum_nonneg fun x => mul_nonneg (pow_nonneg (radius_nonneg x) _) (abs_nonneg _)
  have hP₀ : 0 ≤ P := tsum_nonneg fun x => mul_nonneg (pow_nonneg (radius_nonneg x) _) (abs_nonneg _)
  let A := 1 + G + (10 + boxRadius ^ 5) * P
  have hA : 0 < A := by dsimp [A]; positivity [pow_nonneg (zero_le_one.trans one_le_boxRadius) 5]
  let B := quotientConstant c A (A / c) 5
  have hB : 0 < B := quotientConstant_pos (div_pos hA hc) _
  let M := (boxRadius ^ 2 / c) + A / c ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let L := ((∑ l ∈ Finset.range 5, (Nat.choose 6 (l + 1) : ℝ)) * (A * B)) / c
  have hL : 0 ≤ L := div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (mul_nonneg hA.le hB.le)) hc.le
  have hD₀ (k : Frequency) (hk : k ∈ torusBox) : 0 ≤ 1 - K k :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hD k hk)
  have hDpos (k : Frequency) (hk : k ∈ torusBox) (hk₀ : k ≠ 0) : 0 < 1 - K k :=
    (mul_pos hc (pow_pos (frequencyNorm_pos hk₀) 2)).trans_le (hD k hk)
  have hK'p (s : Finset (Site dd)) (k : Frequency) : 0 < 1 - K' s k :=
    contDiff_quotientApprox_den (hasMoment_of_radius_five hb).1 hD₀ s k
  have hD' (s : Finset (Site dd)) (k : Frequency) (hk : k ∈ torusBox) : c * w k ^ 2 ≤ 1 - K' s k := by
    have h := (abs_le.mp (abs_fourierReal_sub_polynomial_le (hasMoment_of_radius_five hb).1 s k)).1
    change -(polynomialError b s) ≤ K k - fourierPolynomial b s k at h
    have he := hD k hk
    have hε : 0 ≤ (1 : ℝ) / ((s.card : ℝ) + 1) := by positivity
    change c * frequencyNorm k ^ 2 ≤ 1 - (fourierPolynomial b s k - regularization b s)
    dsimp only [regularization]
    linarith
  have hg' (s : Finset (Site dd)) : ContDiff ℝ ⊤ (g' s) := fourierPolynomial_contDiff a s
  have hK' (s : Finset (Site dd)) : ContDiff ℝ ⊤ (K' s) := (fourierPolynomial_contDiff b s).sub contDiff_const
  have hu' (s : Finset (Site dd)) : ContDiff ℝ ⊤ (u' s) :=
    (hg' s).div (contDiff_const.sub (hK' s)) fun k => (hK'p s k).ne'
  have hu'Per (s : Finset (Site dd)) : TorusPeriodic (u' s) := by
    intro i k
    unfold u' quotientApprox
    rw [fourierPolynomial_periodic a s i k, fourierPolynomial_periodic b s i k]
  have hg'Bound (s : Finset (Site dd)) (j : ℕ) (hj : j ≤ 5) (i : Fin dd) (k : Frequency) :
      |coordDerivIter i j (g' s) k| ≤ A :=
    (abs_coordDerivIter_polynomial_le ha hj s i k).trans (by
      dsimp [A]
      nlinarith only [mul_nonneg (pow_nonneg (zero_le_one.trans one_le_boxRadius) 5) hP₀, hP₀])
  have hK'Bound (s : Finset (Site dd)) (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ 5)
      (i : Fin dd) (k : Frequency) (hk : k ∈ torusBox) :
      |coordDerivIter i j (K' s) k| * w k ^ j ≤ A * w k ^ 2 := by
    have hw := frequencyNorm_nonneg k
    simp only [K', coordDerivIter_sub_const hj₀]
    by_cases hj₁ : j = 1
    · subst j
      have hPA : 10 * P ≤ A := by
        dsimp [A]
        nlinarith only [mul_nonneg (pow_nonneg (zero_le_one.trans one_le_boxRadius) 5) hP₀, hG₀]
      rw [pow_one, pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((abs_coordDerivIter_polynomial_one hb s i k).trans
        (mul_le_mul_of_nonneg_right hPA hw)) hw
    · have hPA : P * boxRadius ^ 5 ≤ A := by dsimp [A]; nlinarith only [hG₀, hP₀]
      have hp : w k ^ (j - 2) ≤ boxRadius ^ 5 :=
        (pow_le_pow_left₀ hw (frequencyNorm_le_boxRadius hk) _).trans
          (pow_le_pow_right₀ one_le_boxRadius (by omega))
      calc
        _ = (|coordDerivIter i j (fourierPolynomial b s) k| * w k ^ (j - 2)) * w k ^ 2 := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ (P * boxRadius ^ 5) * w k ^ 2 := mul_le_mul_of_nonneg_right
          (mul_le_mul (abs_coordDerivIter_polynomial_le hb hj s i k) hp (pow_nonneg hw _) hP₀) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hPA (sq_nonneg _)
  have hu'Zero (s : Finset (Site dd)) (k : Frequency) (hk : k ∈ torusBox) (hk₀ : k ≠ 0) :
      |u' s k| ≤ (A / c) / w k ^ 2 := by
    change |g' s k / (1 - K' s k)| ≤ _
    rw [abs_div, abs_of_pos (hK'p s k), div_div]
    exact (div_le_div_of_nonneg_right (hg'Bound s 0 (by decide) 0 k) (hK'p s k).le).trans
      (div_le_div_of_nonneg_left hA.le (mul_pos hc (pow_pos (frequencyNorm_pos hk₀) 2)) (hD' s k hk))
  have hu'Bound (s : Finset (Site dd)) (j : ℕ) (hj : j ≤ 5) (i : Fin dd) (k : Frequency)
      (hk : k ∈ torusBox) (hk₀ : k ≠ 0) :
      |coordDerivIter i j (u' s) k| * w k ^ (2 + j) ≤ B :=
    quotient_coord_bound ((hg' s).of_le le_top) ((hK' s).of_le le_top) hc hA
      (fun q hq _ => hD' s q hq) (hg'Bound s) (hK'Bound s)
      (fun q hq hq₀ => (le_div_iff₀ (pow_pos (frequencyNorm_pos hq₀) 2)).mp (hu'Zero s q hq hq₀)) j hj i k hk hk₀
  refine ⟨1 + M + L, by positivity, fun i => ?_⟩
  obtain ⟨d6g, h6g, h6glim⟩ := fourierReal_weak_six ha ha₂ i
  obtain ⟨d6K, h6K, h6Klim⟩ := fourierReal_weak_six hb hb₂ i
  let lo' (s : Finset (Site dd)) := quotientLower i (K' s) (u' s)
  let lo := quotientLower i K u
  let A' (s : Finset (Site dd)) (k : Frequency) := (1 - K' s k)⁻¹
  let A₀ (k : Frequency) := (1 - K k)⁻¹
  let B' (s : Finset (Site dd)) (k : Frequency) := u' s k / (1 - K' s k)
  let B₀ (k : Frequency) := u k / (1 - K k)
  let d6u (k : Frequency) := lo k + (A₀ k * d6g k + B₀ k * d6K k)
  have hlimU (j : ℕ) (hj : j ≤ 5) (k : Frequency) (hk : k ∈ torusBox) (hk₀ : k ≠ 0) :=
    quotientApprox_tendsto_coord ha hb hD₀ (hDpos k hk hk₀).ne' i hj
  have hlimD (k : Frequency) : Tendsto (fun s => 1 - K' s k) atTop (𝓝 (1 - K k)) := by
    have h := coordDerivIter_polynomial_tendsto hb (n := 0) (by decide) i k
    simpa only [coordDerivIter_zero, sub_zero, K', K] using
      tendsto_const_nhds.sub (h.sub (regularization_tendsto_zero b))
  have hlimA : ∀ᵐ k ∂torusMeasure, Tendsto (fun s => A' s k) atTop (𝓝 (A₀ k)) := by
    filter_upwards [ae_mem_torus_punctured] with k hk
    exact (hlimD k).inv₀ (hDpos k hk.1 hk.2).ne'
  have hlimB : ∀ᵐ k ∂torusMeasure, Tendsto (fun s => B' s k) atTop (𝓝 (B₀ k)) := by
    filter_upwards [ae_mem_torus_punctured] with k hk
    exact (hlimU 0 (by decide) k hk.1 hk.2).div (hlimD k) (hDpos k hk.1 hk.2).ne'
  have hlimLower : ∀ᵐ k ∂torusMeasure, Tendsto (fun s => lo' s k) atTop (𝓝 (lo k)) := by
    filter_upwards [ae_mem_torus_punctured] with k hk
    apply (tendsto_finsetSum _ fun l hl => ?_).div (hlimD k) (hDpos k hk.1 hk.2).ne'
    have hl' : l + 1 ≤ 5 := Finset.mem_range.mp hl
    have ht := coordDerivIter_polynomial_tendsto hb hl' i k
    simpa only [K', coordDerivIter_sub_const (Nat.succ_pos l)] using
      (ht.const_mul (Nat.choose 6 (l + 1) : ℝ)).mul (hlimU _ (by omega) k hk.1 hk.2)
  have hlo' (s : Finset (Site dd)) : Measurable (lo' s) := by
    have H (j : ℕ) : Continuous (coordDerivIter i j (K' s)) :=
      (contDiff_coordDerivIter (m := 0) ((hK' s).of_le le_top) i).continuous
    have HU (j : ℕ) : Continuous (coordDerivIter i j (u' s)) :=
      (contDiff_coordDerivIter (m := 0) ((hu' s).of_le le_top) i).continuous
    unfold lo' quotientLower
    exact (Finset.measurable_sum _ fun l _ => ((H _).measurable.const_mul _).mul (HU _).measurable).div
      (measurable_const.sub (hK' s).continuous.measurable)
  have hlo := aestronglyMeasurable_of_tendsto_ae atTop (fun s => (hlo' s).aestronglyMeasurable) hlimLower
  have hlow' (s : Finset (Site dd)) (k : Frequency) (hk : k ∈ torusBox) (hk₀ : k ≠ 0) :
      |lo' s k| ≤ L / w k ^ 8 :=
    abs_quotientLower_le i (frequencyNorm_pos hk₀) hc hA.le hB.le (hD' s k hk)
      (fun j hj₁ hj₅ => hK'Bound s j hj₁ hj₅ i k hk) (fun j hj => hu'Bound s j hj i k hk hk₀)
  have hlow : ∀ᵐ k ∂torusMeasure, |lo k| ≤ L / w k ^ 8 := by
    filter_upwards [ae_mem_torus_punctured, hlimLower] with k hk ht
    exact le_of_tendsto' ht.abs (fun s => hlow' s k hk.1 hk.2)
  have haBound (s : Finset (Site dd)) : ∀ᵐ k ∂torusMeasure, |A' s k| ≤ M / w k ^ 4 := by
    filter_upwards [ae_mem_torus_punctured] with k ⟨hk, hk₀⟩
    have hr := frequencyNorm_pos hk₀
    have hR : w k ^ 2 ≤ boxRadius ^ 2 := pow_le_pow_left₀ hr.le (frequencyNorm_le_boxRadius hk) _
    change |(1 - K' s k)⁻¹| ≤ _
    rw [abs_inv, abs_of_pos (hK'p s k)]
    calc
      _ ≤ (c * w k ^ 2)⁻¹ := inv_anti₀ (mul_pos hc (pow_pos hr 2)) (hD' s k hk)
      _ = (w k ^ 2 / c) / w k ^ 4 := by field_simp [hc.ne', hr.ne']
      _ ≤ _ := div_le_div_of_nonneg_right
        ((div_le_div_of_nonneg_right hR hc.le).trans (le_add_of_nonneg_right (by positivity))) (pow_nonneg hr.le _)
  have hbBound (s : Finset (Site dd)) : ∀ᵐ k ∂torusMeasure, |B' s k| ≤ M / w k ^ 4 := by
    filter_upwards [ae_mem_torus_punctured] with k ⟨hk, hk₀⟩
    have hr := frequencyNorm_pos hk₀
    change |u' s k / (1 - K' s k)| ≤ _
    rw [abs_div, abs_of_pos (hK'p s k)]
    calc
      _ ≤ ((A / c) / w k ^ 2) / (1 - K' s k) := div_le_div_of_nonneg_right (hu'Zero s k hk hk₀) (hK'p s k).le
      _ ≤ ((A / c) / w k ^ 2) / (c * w k ^ 2) := div_le_div_of_nonneg_left (by positivity)
        (mul_pos hc (pow_pos hr 2)) (hD' s k hk)
      _ = A / c ^ 2 / w k ^ 4 := by field_simp [hc.ne', hr.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (pow_nonneg hr.le _)
  have hAbound : ∀ᵐ k ∂torusMeasure, |A₀ k| ≤ M / w k ^ 4 := by
    filter_upwards [ae_all_iff.mpr haBound, hlimA] with k hk ht
    exact le_of_tendsto' ht.abs hk
  have hBbound : ∀ᵐ k ∂torusMeasure, |B₀ k| ≤ M / w k ^ 4 := by
    filter_upwards [ae_all_iff.mpr hbBound, hlimB] with k hk ht
    exact le_of_tendsto' ht.abs hk
  have hA'm (s : Finset (Site dd)) : Measurable (A' s) := (measurable_const.sub (hK' s).continuous.measurable).inv
  have hB'm (s : Finset (Site dd)) : Measurable (B' s) := (hu' s).continuous.measurable.div
    (measurable_const.sub (hK' s).continuous.measurable)
  have hmK : Measurable K := (fourierReal_contDiff_and_bound hb).1.continuous.measurable
  have hmD : Measurable (fun k => 1 - K k) := measurable_const.sub hmK
  have hmu : Measurable u := (fourierReal_contDiff_and_bound ha).1.continuous.measurable.div hmD
  have hAm : Measurable A₀ := hmD.inv
  have hBm : Measurable B₀ := hmu.div hmD
  have hloInt : Integrable lo torusMeasure := by
    refine ((integrable_inv_frequency_pow (n := 8) (by decide)).const_mul L).mono' hlo ?_
    simpa only [Real.norm_eq_abs, div_eq_mul_inv] using hlow
  have hALp := memLp_two_of_square_majorant hAm.aestronglyMeasurable (integrable_inv_frequency_four_sq M) hAbound
  have hBLp := memLp_two_of_square_majorant hBm.aestronglyMeasurable (integrable_inv_frequency_four_sq M) hBbound
  have hAI : Integrable (fun k => A₀ k * d6g k) torusMeasure := hALp.integrable_mul (Lp.memLp d6g)
  have hBI : Integrable (fun k => B₀ k * d6K k) torusMeasure := hBLp.integrable_mul (Lp.memLp d6K)
  have h6I : Integrable d6u torusMeasure := hloInt.add (hAI.add hBI)
  refine ⟨d6g, d6K, d6u, lo, h6g, Lp.memLp d6g, h6K, Lp.memLp d6K, ?_, ?_⟩
  · refine ⟨u', fun s => ⟨hu'Per s, (hu' s).of_le le_top⟩, ?_, ⟨h6I, ?_⟩⟩
    · intro j hj
      have hcont (s : Finset (Site dd)) : Continuous (coordDerivIter i j (u' s)) :=
        (contDiff_coordDerivIter (m := 0) ((hu' s).of_le le_top) i).continuous
      have hjlim : ∀ᵐ k ∂torusMeasure,
          Tendsto (fun s => coordDerivIter i j (u' s) k) atTop (𝓝 (coordDerivIter i j u k)) := by
        filter_upwards [ae_mem_torus_punctured] with k hk
        exact hlimU j hj k hk.1 hk.2
      have hjbound (s : Finset (Site dd)) : ∀ᵐ k ∂torusMeasure,
          ‖coordDerivIter i j (u' s) k‖ ≤ B * (w k ^ (2 + j))⁻¹ := by
        filter_upwards [ae_mem_torus_punctured] with k hk
        rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (frequencyNorm_pos hk.2) _)]
        exact hu'Bound s j hj i k hk.1 hk.2
      have hpower := integrable_inv_frequency_pow (n := 2 + j) (by omega)
      refine ⟨(hpower.const_mul B).mono'
        (aestronglyMeasurable_of_tendsto_ae atTop (fun s => (hcont s).aestronglyMeasurable) hjlim) ?_, ?_⟩
      · filter_upwards [ae_all_iff.mpr hjbound, hjlim] with k hk ht
        exact le_of_tendsto' ht.norm hk
      · intro φ hφ
        obtain ⟨W, _, hφb⟩ := continuous_torus_bound hφ
        refine tendsto_integral_filter_of_dominated_convergence (fun k => (B * W) * (w k ^ (2 + j))⁻¹)
          (Eventually.of_forall fun s => ((hcont s).mul hφ).aestronglyMeasurable)
          (Eventually.of_forall fun s => ?_) (hpower.const_mul _) (hjlim.mono fun k h => h.mul_const (φ k))
        filter_upwards [hjbound s, hφb] with k hk hφk
        rw [norm_mul, Real.norm_eq_abs (φ k), mul_right_comm]
        exact mul_le_mul hk hφk (abs_nonneg _) (by positivity [frequencyNorm_nonneg k])
    intro φ hφ
    obtain ⟨W, _, hφb⟩ := continuous_torus_bound hφ
    have hLowTest : Tendsto (fun s => torusIntegral (fun k => lo' s k * φ k)) atTop
        (𝓝 (torusIntegral (fun k => lo k * φ k))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun k => (L * W) * (w k ^ 8)⁻¹)
        (Eventually.of_forall fun s => ((hlo' s).mul hφ.measurable).aestronglyMeasurable)
        (Eventually.of_forall fun s => ?_) ((integrable_inv_frequency_pow (n := 8) (by decide)).const_mul _)
        (hlimLower.mono fun k h => h.mul_const (φ k))
      filter_upwards [ae_mem_torus_punctured, hφb] with k hk hφk
      rw [Real.norm_eq_abs, abs_mul, mul_right_comm L, ← div_eq_mul_inv]
      exact mul_le_mul (hlow' s k hk.1 hk.2) hφk (abs_nonneg _) (by positivity [frequencyNorm_nonneg k])
    have hATest := tendsto_weighted_derivative_test (fun s => polyCoordMemLp a s i 6) h6glim hA'm hAm hM
      haBound hAbound hlimA hφ.measurable hφb
    have hBTest := tendsto_weighted_derivative_test (fun s => polyCoordMemLp b s i 6) h6Klim hB'm hBm hM
      hbBound hBbound hlimB hφ.measurable hφb
    have hφbe : ∀ᵐ k ∂torusMeasure, ‖φ k‖ ≤ W := by simpa only [Real.norm_eq_abs] using hφb
    have hlimit : torusIntegral (fun k => d6u k * φ k) = torusIntegral (fun k => lo k * φ k) +
        (torusIntegral (fun k => d6g k * (A₀ k * φ k)) + torusIntegral (fun k => d6K k * (B₀ k * φ k))) := by
      unfold torusIntegral
      have h₁ := hloInt.mul_bdd hφ.aestronglyMeasurable hφbe
      have h₂ := hAI.mul_bdd hφ.aestronglyMeasurable hφbe
      have h₃ := hBI.mul_bdd hφ.aestronglyMeasurable hφbe
      have h := integral_add h₁ (h₂.add h₃)
      have h₂₃ := integral_add h₂ h₃
      simp only [Pi.add_apply] at h h₂₃
      rw [h₂₃] at h
      simpa only [d6u, add_mul, Pi.add_apply, mul_assoc, mul_comm (A₀ _) (d6g _),
        mul_comm (B₀ _) (d6K _)] using h
    rw [hlimit]
    refine (hLowTest.add (hATest.add hBTest)).congr (fun s => ?_)
    have hs (k : Frequency) := sixth_coord_quotientApprox ((hg' s).of_le le_top) ((hK' s).of_le le_top)
      i (hK'p s k).ne'
    have hs' (k : Frequency) : coordDerivIter i 6 (u' s) k = lo' s k +
        (A' s k * coordDerivIter i 6 (g' s) k + B' s k * coordDerivIter i 6 (fourierPolynomial b s) k) := by
      have h := hs k
      change coordDerivIter i 6 (u' s) k = lo' s k +
        (A' s k * coordDerivIter i 6 (g' s) k + B' s k * coordDerivIter i 6 (K' s) k) at h
      rwa [show coordDerivIter i 6 (K' s) k = coordDerivIter i 6 (fourierPolynomial b s) k from
        coordDerivIter_sub_const (by decide) _ i k] at h
    have H (j : ℕ) : Continuous (coordDerivIter i j (g' s)) :=
      (contDiff_coordDerivIter (m := 0) ((hg' s).of_le le_top) i).continuous
    have HK (j : ℕ) : Continuous (coordDerivIter i j (fourierPolynomial b s)) :=
      (contDiff_coordDerivIter (m := 0) ((fourierPolynomial_contDiff b s).of_le le_top) i).continuous
    have hcA : Continuous (A' s) := (continuous_const.sub (hK' s).continuous).inv₀ fun k => (hK'p s k).ne'
    have hcB : Continuous (B' s) := (hu' s).continuous.div (continuous_const.sub (hK' s).continuous)
      (fun k => (hK'p s k).ne')
    have hloc : Continuous (lo' s) := (continuous_finsetSum _ fun l _ =>
      (continuous_const.mul (contDiff_coordDerivIter (m := 0) ((hK' s).of_le le_top) i).continuous).mul
        (contDiff_coordDerivIter (m := 0) ((hu' s).of_le le_top) i).continuous).div
          (continuous_const.sub (hK' s).continuous) (fun k => (hK'p s k).ne')
    have h₁ := integrable_torus_of_continuous (hloc.mul hφ)
    have h₂ := integrable_torus_of_continuous ((hcA.mul (H 6)).mul hφ)
    have h₃ := integrable_torus_of_continuous ((hcB.mul (HK 6)).mul hφ)
    have h := integral_add h₁ (h₂.add h₃)
    have h₂₃ := integral_add h₂ h₃
    simp only [Pi.add_apply, Pi.mul_apply] at h h₂₃
    rw [h₂₃] at h
    simpa only [torusIntegral, hs', add_mul, Pi.add_apply, Pi.mul_apply, mul_assoc,
      mul_comm (A' s _) (coordDerivIter i 6 (g' s) _),
      mul_comm (B' s _) (coordDerivIter i 6 (fourierPolynomial b s) _)] using h.symm
  · filter_upwards [hlow, hAbound, hBbound] with k hlo₀ ha₀ hb₀
    intro _
    have he : d6g k / (1 - K k) + g k * d6K k / (1 - K k) ^ 2 = A₀ k * d6g k + B₀ k * d6K k := by
      simp only [A₀, B₀, u, sq, div_eq_mul_inv, mul_inv]
      ring
    rw [he]
    refine ⟨rfl, hlo₀.trans (div_le_div_of_nonneg_right (by linarith only [hM])
      (pow_nonneg (frequencyNorm_nonneg k) 8)), ?_⟩
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, mul_add]
    have h := div_le_div_of_nonneg_right (show M ≤ 1 + M + L by linarith only [hL])
      (pow_nonneg (frequencyNorm_nonneg k) 4)
    exact add_le_add (mul_le_mul_of_nonneg_right (ha₀.trans h) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hb₀.trans h) (abs_nonneg _))

private theorem inverseFourier_weak_six {u v : Frequency → ℝ} {i : Fin dd}
    (h : HasTorusWeakCoordDeriv i 6 u v) (x : Site dd) :
    (inverseFourier (fun k => (v k : ℂ)) x).re =
      -(x i : ℝ) ^ 6 * (inverseFourier (fun k => (u k : ℂ)) x).re := by
  let φ (k : Frequency) := Real.cos (phase k x)
  have hφ : ContDiff ℝ ⊤ φ := by
    unfold φ
    simp_rw [← phaseMap_apply]
    exact Real.contDiff_cos.comp (phaseMap x).contDiff
  have h6 (k : Frequency) : coordDerivIter i 6 φ k = -(x i : ℝ) ^ 6 * φ k := by
    rw [show φ = (fun q => Real.cos (phase q x)) from rfl, coordDerivIter_cosPhase]
    rw [show (6 : ℕ) = 2 * 3 by decide, Real.iteratedDeriv_even_cos]
    norm_num [φ, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
  have ht := h.2.2 φ (cosPhase_periodic x) hφ
  simp only [h6] at ht
  rw [inverseFourier_real_eq _ h.2.1, inverseFourier_real_eq _ h.1]
  unfold torusIntegral at ht ⊢
  rw [← integral_const_mul]
  have he (k : Frequency) : u k * (-(x i : ℝ) ^ 6 * φ k) = -(x i : ℝ) ^ 6 * (u k * φ k) := by ring
  simpa only [he, φ, show (-1 : ℝ) ^ 6 = 1 by norm_num, one_mul] using ht

private theorem claim21_quotient_weak_six_with_approximation {lace : Site dd → ℝ}
    (hExpansion : Hara.CriticalExpansion lace)
    (hMoment : Summable (fun x => (1 + latticeNorm x) ^ (11 / 2 : ℝ) * |lace x|))
    (hDecay : ∃ C : ℝ, 0 < C ∧ ∀ x, |lace x| ≤ C / (1 + latticeNorm x) ^ 11) :
    let g := fourierReal (Hara.numerator lace)
    let K := fourierReal (Hara.stepKernel lace)
    let u := Hara.criticalSymbol lace
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin dd, ∃ d6g d6K d6u lower : Frequency → ℝ,
      HasTorusWeakCoordDeriv i 6 g d6g ∧ MemLp d6g 2 torusMeasure ∧
      HasTorusWeakCoordDeriv i 6 K d6K ∧ MemLp d6K 2 torusMeasure ∧
      HasTorusCoordApproximation i u d6u ∧
      (∀ᵐ k ∂torusMeasure, k ≠ 0 →
        let high := d6g k / (1 - K k) + g k * d6K k / (1 - K k) ^ 2
        d6u k = lower k + high ∧ |lower k| ≤ C / frequencyNorm k ^ 8 ∧
          |high| ≤ C / frequencyNorm k ^ 4 * (|d6g k| + |d6K k|)) ∧
      ∀ x : Site dd, (inverseFourier (fun k => (d6u k : ℂ)) x).re = -(x i : ℝ) ^ 6 * tau pc x := by
  obtain ⟨C, _, hC⟩ := hDecay
  have hg := summable_radius_numerator 5 (summable_radius_five hMoment)
  have hK := summable_radius_stepKernel 5 hg
  have hg₁ := summable_radius_le (by decide : 1 ≤ 5) hg
  have hK₁ := summable_radius_le (by decide : 1 ≤ 5) hK
  have hg₂ := summable_radius_twelve_square (by simpa only [pow_one] using hg₁) (numerator_decay 11 hC)
  have hK₂ := summable_radius_twelve_square (by simpa only [pow_one] using hK₁)
    (stepKernel_decay 11 (numerator_decay 11 hC))
  obtain ⟨c, _, hc, _, hElliptic⟩ := hExpansion.2.2.2.2.2.2
  have hell (k : Frequency) (hk : k ∈ torusBox) :
      c * frequencyNorm k ^ 2 ≤ 1 - fourierReal (Hara.stepKernel lace) k := by
    by_cases hk₀ : k = 0
    · subst k
      rw [hExpansion.2.2.2.2.2.1]
      simp [frequencyNorm]
    · rw [sq_frequencyNorm]
      exact (hElliptic k hk hk₀).1
  obtain ⟨A, hA, H⟩ := quotient_weak_six_of_weighted_kernels hg hK hg₂ hK₂ hc hell
  refine ⟨A, hA, fun i => ?_⟩
  obtain ⟨dg, dK, du, lo, hdg, hlg, hdK, hlK, happ, hLo⟩ := H i
  refine ⟨dg, dK, du, lo, hdg, hlg, hdK, hlK, happ, hLo, fun x => ?_⟩
  exact (inverseFourier_weak_six (HasTorusCoordApproximation.weakSix happ) x).trans
    (congrArg (-(x i : ℝ) ^ 6 * ·) (hExpansion.2.2.2.1 x).symm)

/-- [PROVED] The sixth weak derivative of the critical quotient has the claimed decomposition
and inverse Fourier coefficients. -/
theorem claim21_quotient_weak_six {lace : Site dd → ℝ} (hExpansion : Hara.CriticalExpansion lace)
    (hMoment : Summable (fun x => (1 + latticeNorm x) ^ (11 / 2 : ℝ) * |lace x|))
    (hDecay : ∃ C : ℝ, 0 < C ∧ ∀ x, |lace x| ≤ C / (1 + latticeNorm x) ^ 11) :
    let g := fourierReal (Hara.numerator lace)
    let K := fourierReal (Hara.stepKernel lace)
    let u := Hara.criticalSymbol lace
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin dd, ∃ d6g d6K d6u lower : Frequency → ℝ,
      HasTorusWeakCoordDeriv i 6 g d6g ∧ MemLp d6g 2 torusMeasure ∧
      HasTorusWeakCoordDeriv i 6 K d6K ∧ MemLp d6K 2 torusMeasure ∧
      HasTorusWeakCoordDeriv i 6 u d6u ∧
      (∀ᵐ k ∂torusMeasure, k ≠ 0 →
        let high := d6g k / (1 - K k) + g k * d6K k / (1 - K k) ^ 2
        d6u k = lower k + high ∧ |lower k| ≤ C / frequencyNorm k ^ 8 ∧
          |high| ≤ C / frequencyNorm k ^ 4 * (|d6g k| + |d6K k|)) ∧
      ∀ x : Site dd, (inverseFourier (fun k => (d6u k : ℂ)) x).re = -(x i : ℝ) ^ 6 * tau pc x := by
  obtain ⟨C, hC, h⟩ := claim21_quotient_weak_six_with_approximation hExpansion hMoment hDecay
  refine ⟨C, hC, fun i => ?_⟩
  obtain ⟨dg, dK, du, lo, hdg, hlg, hdK, hlK, happ, hLo, hinv⟩ := h i
  exact ⟨dg, dK, du, lo, hdg, hlg, hdK, hlK, HasTorusCoordApproximation.weakSix happ, hLo, hinv⟩

/-- [PROVED] The critical asymptotic follows from the moment iteration and sixth weak
derivative, by Hara v3, Lemma 1.7 and Corollary 1.6. -/
theorem claim21_criticalAsymptotic (hara : HaraInput) {lace : Site dd → ℝ}
    (hExpansion : Hara.CriticalExpansion lace) (hMarked : Hara.MarkedEstimates lace)
    (hH : Hara.hDiagram 2 < ∞) (hSym : ∀ x σ sign, lace (signedPermutation x σ sign) = lace x) :
    (∃ C : ℝ, 0 < C ∧ (∀ i x, |(x i : ℝ)| ^ 6 * tau pc x ≤ C) ∧
      ∀ x, tau pc x ≤ C / (1 + latticeNorm x) ^ 6 ∧ |lace x| ≤ C / (1 + latticeNorm x) ^ 12 ∧
        |Hara.numerator lace x| ≤ C / (1 + latticeNorm x) ^ 12 ∧
        |Hara.stepKernel lace x| ≤ C / (1 + latticeNorm x) ^ 12) ∧ criticalAsymptotic := by
  obtain ⟨_, _, hMoment, ⟨C, hC, hDecay⟩, _⟩ := claim21_moments hara hExpansion hMarked hH
  obtain ⟨_, _, hf⟩ := claim21_quotient_weak_six hExpansion hMoment ⟨C, hC, fun x => (hDecay x).2⟩
  choose dg dK du lo hdg hlg hdK hlK hdu hLo hinv using hf
  let M (i : Fin dd) := torusIntegral (fun k => |du i k|)
  have hM (i : Fin dd) : 0 ≤ M i := integral_nonneg fun _ => abs_nonneg _
  have hCoord (i : Fin dd) (x : Site dd) : |(x i : ℝ)| ^ 6 * tau pc x ≤ M i := by
    have hv := (hdu i).2.1
    have hInv := hinv i x
    rw [inverseFourier_real_eq _ hv] at hInv
    have hA := abs_integral_le_integral_abs (μ := torusMeasure)
      (f := fun k => du i k * Real.cos (phase k x))
    have hI : Integrable (fun k => du i k * Real.cos (phase k x)) torusMeasure := by
      have hφ : Continuous (fun k => Real.cos (phase k x)) := by
        simp_rw [← phaseMap_apply]
        exact Real.continuous_cos.comp (phaseMap x).continuous
      refine hv.mul_bdd (c := 1) hφ.aestronglyMeasurable
        (Eventually.of_forall fun k => ?_)
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    rw [← torusIntegral] at hA
    rw [hInv, abs_mul, abs_neg, abs_pow, abs_of_nonneg (tau_nonneg pc x)] at hA
    exact hA.trans (integral_mono hI.abs hv.abs fun k => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  apply claim21_asymptotic_of_coordinate_decay hara hExpansion hMarked hSym hMoment
  refine ⟨1 + ∑ i, M i, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hM i), fun i x => ?_⟩
  exact (hCoord i x).trans ((Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one))

/-- [PROVED] The cutoff required by `claim21` at radius one is impossible.
In this Mathlib revision `ContDiff ℝ ⊤` entails real analyticity. The identity
theorem forces a function vanishing near zero to vanish at the outer test point. -/
theorem claim21_no_analytic_cutoff :
    ¬ ∃ cut : Frequency → ℝ, ContDiff ℝ ⊤ cut ∧
      ∀ k ∈ torusBox, (frequencyNorm k ≤ 1 → cut k = 0) ∧
        (2 ≤ frequencyNorm k → cut k = 1) := by
  rintro ⟨cut, hcut, hvalues⟩
  have hnorm : Continuous frequencyNorm := by
    unfold frequencyNorm
    fun_prop
  have hsmall : ∀ᶠ k : Frequency in 𝓝 0, frequencyNorm k < 1 := by
    have h₀ : frequencyNorm (0 : Frequency) < 1 := by simp [frequencyNorm]
    exact hnorm.continuousAt.eventually_lt continuousAt_const h₀
  have hzero : cut =ᶠ[𝓝 (0 : Frequency)] fun _ => 0 := by
    filter_upwards [hsmall] with k hk
    have hbox : k ∈ torusBox := by
      have hcoord (i : Fin dd) : |k i| ≤ Real.pi := by
        rw [← Real.norm_eq_abs]
        exact ((norm_le_pi_norm k i).trans (norm_le_frequencyNorm k)).trans
          (hk.le.trans (by linarith [Real.pi_gt_three]))
      exact ⟨fun i => (abs_le.mp (hcoord i)).1, fun i => (abs_le.mp (hcoord i)).2⟩
    exact (hvalues k hbox).1 hk.le
  have heq : cut = fun _ => 0 :=
    hcut.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const hzero
  let k : Frequency := Pi.single (0 : Fin dd) 2
  have hbox : k ∈ torusBox := by
    have hlow : -Real.pi ≤ (0 : ℝ) := by linarith [Real.pi_pos]
    have hhigh : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    constructor <;> intro i <;> by_cases hi : i = 0 <;>
      simp only [k, Pi.single_apply, hi, ite_true, ite_false]
    · linarith
    · exact hlow
    · exact hhigh
    · exact zero_le_two.trans hhigh
  have hk : 2 ≤ frequencyNorm k := by
    refine le_trans ?_ (norm_le_frequencyNorm k)
    rw [show ‖k‖ = 2 by simp [k, Pi.norm_single]]
  have hone := (hvalues k hbox).2 hk
  rw [heq] at hone
  exact zero_ne_one hone


/-! The theorem `claim21_false_of_expansion` recorded that the `ContDiff ℝ ⊤` cutoff of the earlier statement was
impossible: in this Mathlib revision `ContDiff ℝ ⊤` entails real analyticity, so a function vanishing near zero
cannot equal one at a distant point. The statement now asks for `∀ n, ContDiff ℝ n cut`, i.e. smoothness, which
is what the manuscript means, so the contradiction no longer applies and the theorem is removed. The
impossibility statement `claim21_no_analytic_cutoff` is kept, since it is still true and documents why the
constant had to change. -/

end MSF10
