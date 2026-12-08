import MSF10.Continuation
import MSF10.InitialPoint

/-! The weighted Fourier and spatial estimates in the summability argument of Section 6. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open MSF.Highdim (spreadAdj spreadPc spreadLaw spreadOpened spreadCluster SpreadWgt)
open WP2 (Site rad)
open WP2.ModelChecks (rad_le_iff rad_eq_norm)
open WP2.PrefixCore (boxSites coe_boxSites)
open WP2.PointwiseWiring (boxSites_card)
open scoped Classical ENNReal Topology

open private latticeL2Norm frequencyCutoff shell escapeFlux connectionIn
  QuotientMajorants.A QuotientMajorants.B from MSF10.Statements
open private tau_nonneg tau_param_mono chi_one_le from MSF10.Subcritical
open private abs_stepSymbol_le_one stepSymbol_le_one ae_mem_torus_punctured
  fourier_summable character_norm fourier_of_even fourier_integrable fourier_coefficient_zero
  summable_conv from MSF10.OdeBlock
open private normsq_nonneg coord_sq_le_normsq normsq_symmetric tau_moment V_moment V_nonneg V_symmetric V_fourier
  symmetric_even fourier_axis_deriv fourier_axis_second HasAxisDeriv.of_coord stepSymbol_cos
  step_gradient_bound quotient_eq_everywhere quotient_differentiation affine_step_first
  affine_step_second affine_deriv_bound affine_lap_bound majorants_nonneg hasMoment_of_weighted
  greenSymbol_measurable russoSymbol tau_deriv_estimate from MSF10.Continuation
open private spreadLaw_probability spreadLaw_coordinate_ae spreadWeight_eq_label
  spreadAdj_reachable from MSF.Highdim.ProofForestLower
open private finite_referenceExits from MSF.Highdim.ProofReferenceExits
open private edgesBetween from MSF.Highdim.StatementsA
open private Cut cutMass insideEvent insideEvent_measurable homogeneous_first_exit
  summable_of_small_cut cluster_finite_ae adj_sub from MSF10.OdeBlock
open private unitSteps mem_unitSteps card_unitSteps from MSF10.Subcritical

attribute [local instance] spreadLaw_probability

private abbrev Sites := Site dd

set_option maxHeartbeats 1000000

private theorem summability_subcritical {p : ℝ} (hp : p ∈ Ico pTwo pc) : p ∈ Ioo 0 pc :=
  ⟨(show 0 < pTwo by norm_num [pTwo]).trans_le hp.1, hp.2⟩

private theorem chi_ge_one {p : ℝ} (hp : p ∈ Ico pTwo pc) : 1 ≤ chi p :=
  chi_one_le (subcritical_tau_summable (summability_subcritical hp))

private theorem fourier_tau_le_chi {p : ℝ} (hp : p ∈ Ico pTwo pc) (k : Frequency) :
    fourierReal (tau p) k ≤ chi p := by
  have hs : Summable (fun x : Sites => ‖(tau p x : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (tau_nonneg p _)] using
      subcritical_tau_summable (summability_subcritical hp)
  refine (Complex.re_le_norm _).trans ?_
  simpa only [fourier, chi, norm_mul, character_norm, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (tau_nonneg p _)] using norm_tsum_le_tsum_norm (fourier_summable hs k)

private theorem frequency_sq_le_sum (k : Frequency) : ‖k‖ ^ 2 ≤ ∑ i, k i ^ 2 := by
  have hnorm : ‖k‖ ≤ Real.sqrt (∑ i, k i ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg (k j)), sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
  have hsq := pow_le_pow_left₀ (norm_nonneg k) hnorm 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (k j))] at hsq

private theorem step_gap_ge_norm {k : Frequency} (hk : k ∈ torusBox) :
    ‖k‖ ^ 2 / (5 * Real.pi ^ 2) ≤ 1 - stepSymbol k := by
  have hcoord (i : Fin dd) : |k i| ≤ Real.pi := abs_le.mpr ⟨hk.1 i, hk.2 i⟩
  have hsum : ∑ i, (2 / Real.pi ^ 2 * k i ^ 2) ≤ ∑ i, (1 - Real.cos (k i)) :=
    Finset.sum_le_sum fun i _ => by linarith only [Real.cos_le_one_sub_mul_cos_sq (hcoord i)]
  rw [stepSymbol_cos]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hsum
  calc
    _ ≤ (∑ i, k i ^ 2) / (5 * Real.pi ^ 2) :=
      div_le_div_of_nonneg_right (frequency_sq_le_sum k) (by positivity)
    _ = (2 / Real.pi ^ 2 * ∑ i, k i ^ 2) / 10 := by
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := by linarith only [hsum]

private theorem step_gap_pos {k : Frequency} (hk : k ∈ torusBox) (hk0 : k ≠ 0) :
    0 < 1 - stepSymbol k := (div_pos (pow_pos (norm_pos_iff.mpr hk0) 2) (by positivity)).trans_le
      (step_gap_ge_norm hk)

private theorem green_le_inv_norm_sq {k : Frequency} (hk : k ∈ torusBox) (hk0 : k ≠ 0) :
    greenSymbol k ≤ (5 * Real.pi ^ 2) * (‖k‖ ^ 2)⁻¹ := by
  rw [greenSymbol, ← div_eq_mul_inv, ← inv_div]
  exact inv_anti₀ (div_pos (pow_pos (norm_pos_iff.mpr hk0) 2) (by positivity)) (step_gap_ge_norm hk)

private theorem cutoff_bounds {p : ℝ} (hp : p ∈ Ico pTwo pc) {k : Frequency} (hk : k ∈ torusBox) :
    1 / 2 ≤ frequencyCutoff p k ∧ frequencyCutoff p k ≤ chi p ∧
      frequencyCutoff p k * (1 - stepSymbol k) ≤ 1 := by
  by_cases hk0 : k = 0
  · subst k
    have hj : stepSymbol 0 = 1 := by simp [stepSymbol_cos, dd]
    simp only [frequencyCutoff, ite_true, hj, sub_self, mul_zero]
    exact ⟨by linarith [chi_ge_one hp], le_rfl, zero_le_one⟩
  · have hg := step_gap_pos hk hk0
    have hhalf : (1 / 2 : ℝ) ≤ greenSymbol k := by
      have h := inv_anti₀ hg (show 1 - stepSymbol k ≤ 2 by
        linarith only [(abs_le.mp (abs_stepSymbol_le_one k)).1])
      simpa only [one_div, greenSymbol] using h
    simp only [frequencyCutoff, ite_eq_right hk0]
    refine ⟨le_min (by linarith [chi_ge_one hp]) hhalf, min_le_left _ _, ?_⟩
    exact (mul_le_mul_of_nonneg_right (min_le_right (chi p) (greenSymbol k)) hg.le).trans_eq
      (inv_mul_cancel₀ hg.ne')

/-- [PROVED] The quotient differentiation estimates use the susceptibility cutoff also at
zero. The positive numerator controls the denominator by the same cutoff as the two-point symbol. -/
theorem summability_laplacian_bound (coefficients : ℝ → QuotientData) (majorants : QuotientMajorants)
    {m : ℝ} (hm : 0 < m)
    (hcoeff : ∀ p ∈ Ico pTwo pc, (coefficients p).ValidAt majorants p ∧
      ∀ k ∈ torusBox, m ≤ (coefficients p).Φ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox,
      |laplacian (fun ξ => fourierReal (tau p) ξ ^ 2 * stepSymbol ξ) k| ≤
        C * frequencyCutoff p k ^ 3 := by
  have hpTwo : pTwo ∈ Ico pTwo pc := ⟨le_rfl, claim05_proved.2.2⟩
  obtain ⟨ha, hb, hrF, hrΦ, _, hK, _⟩ := majorants_nonneg (hcoeff pTwo hpTwo).1
  let A := QuotientMajorants.A majorants
  let B := QuotientMajorants.B majorants
  have hA : 0 ≤ A := add_nonneg ha hrF
  have hB : 0 ≤ B := add_nonneg hb hrΦ
  let L := max 1 majorants.L
  let K := max 1 (max majorants.K m⁻¹)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hK' : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let G := K * (2 * B + A * L)
  let D := K * (2 * B + A * L + 2 * A * G)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨2 * D * L + 2 * L ^ 2 + 2 * G ^ 2 + 8 * L * G, by positivity, ?_⟩
  intro p hp k hk
  have hp' := summability_subcritical hp
  have hpi : p ∈ Ico 0 pc := ⟨hp'.1.le, hp'.2⟩
  let data := coefficients p
  let u := fourierReal (tau p)
  let j := stepSymbol k
  let H := frequencyCutoff p k
  let d := (1 - data.F k)⁻¹
  obtain ⟨hhalf, hHχ, hHgap⟩ := cutoff_bounds hp hk
  have hH : 0 < H := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hhalf
  have hHpow : H ≤ 2 * H ^ 2 := by nlinarith only [mul_nonneg hH.le (show 0 ≤ 2 * H - 1 by linarith)]
  have hHpow' : H ^ 2 ≤ 2 * H ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hHpow hH.le]
  have hvalid : data.ValidAt majorants p := (hcoeff p hp).1
  have hQ := quotient_eq_everywhere hpi hvalid
  obtain ⟨haF, hbΦ, hF, hΦ, hsplit, _, hdiv⟩ := hvalid
  have hΦpos : 0 < data.Φ k := hm.trans_le ((hcoeff p hp).2 k hk)
  have hu₀ : 0 ≤ u k := tau_fourier_nonneg (subcritical_tau_summable hp') k
  have huχ : u k ≤ chi p := fourier_tau_le_chi hp k
  have hrel : u k = data.Φ k * d := by
    change fourierReal (tau p) k = data.Φ k * d
    rw [congrFun hQ k, div_eq_mul_inv]
  have hd₀ : 0 ≤ d := nonneg_of_mul_nonneg_right (hrel ▸ hu₀) hΦpos
  have hdχ : d ≤ K * chi p := by
    have hmd : m * d ≤ u k := hrel ▸ mul_le_mul_of_nonneg_right ((hcoeff p hp).2 k hk) hd₀
    calc
      d = m⁻¹ * (m * d) := by rw [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
      _ ≤ m⁻¹ * chi p := mul_le_mul_of_nonneg_left (hmd.trans huχ) (inv_nonneg.mpr hm.le)
      _ ≤ K * chi p := mul_le_mul_of_nonneg_right ((le_max_right majorants.K m⁻¹).trans
        (le_max_right 1 _)) (zero_le_one.trans (chi_ge_one hp))
  have hu_hd : u k ≤ L * H ∧ d ≤ K * H := by
    have huL : u k ≤ L * chi p := huχ.trans (le_mul_of_one_le_left
      (zero_le_one.trans (chi_ge_one hp)) (le_max_left _ _))
    by_cases hk0 : k = 0
    · simpa only [H, frequencyCutoff, hk0, ite_true] using And.intro huL hdχ
    · have hg := (inv_pos.mpr (step_gap_pos hk hk0)).le
      obtain ⟨_, hu, _, hd⟩ := hdiv k hk hk0
      simp only [H, frequencyCutoff, ite_eq_right hk0, mul_min_of_nonneg _ _ hL.le,
        mul_min_of_nonneg _ _ hK'.le, le_min_iff]
      exact ⟨⟨huL, hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hg)⟩,
        ⟨hdχ, hd.trans (mul_le_mul_of_nonneg_right
          ((le_max_left majorants.K m⁻¹).trans (le_max_right 1 _)) hg)⟩⟩
  have hden : 1 - data.F k ≠ 0 := by
    intro hz
    have hzero : u k = 0 := by rw [hrel, show d = 0 by simp [d, hz], mul_zero]
    by_cases hk0 : k = 0
    · have hχ : u k = chi p := by
        subst k
        simp only [u, fourierReal, fourier, character, phase, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
          ← Complex.ofReal_tsum, Complex.ofReal_re, chi]
      linarith only [hχ, hzero, chi_ge_one hp]
    · exact (ne_of_gt (hdiv k hk hk0).2.2.1) (by simp [hz])
  have hf := funext fun ξ => (hsplit ξ).1
  have hφ := funext fun ξ => (hsplit ξ).2
  have hFm := hasMoment_of_weighted hF.2.1
  have hΦm := hasMoment_of_weighted hΦ.2.1
  obtain ⟨hfirst, hsecond⟩ := quotient_differentiation u data.F data.Φ hQ
    (fun i => ⟨HasAxisDeriv.of_coord (fourier_axis_deriv (tau_moment hpi) i),
      HasAxisDeriv.of_coord (affine_step_first hf hFm i), HasAxisDeriv.of_coord (affine_step_first hφ hΦm i)⟩)
    (fun i => ⟨HasAxisDeriv.of_coord (fourier_axis_second (tau_moment hpi) i),
      HasAxisDeriv.of_coord (affine_step_second hf hFm i), HasAxisDeriv.of_coord (affine_step_second hφ hΦm i)⟩)
    k hden
  have hJsum : (∑ i, coordDeriv i stepSymbol k ^ 2) * H ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (step_gradient_bound k) hH.le).trans (by
      rw [mul_assoc, mul_comm (1 - j) H]
      nlinarith only [show H * (1 - j) ≤ 1 from hHgap])
  have hgrad (i : Fin dd) : |coordDeriv i u k| ≤ |coordDeriv i stepSymbol k| * (G * H ^ 2) := by
    rw [hfirst, abs_mul, abs_of_nonneg hd₀]
    calc
      _ ≤ d * (|coordDeriv i data.Φ k| + |coordDeriv i data.F k| * u k) := by
        apply mul_le_mul_of_nonneg_left _ hd₀
        simpa only [abs_mul, abs_of_nonneg hu₀] using abs_add_le
          (coordDeriv i data.Φ k) (coordDeriv i data.F k * u k)
      _ ≤ (K * H) * (B * |coordDeriv i stepSymbol k| +
          A * |coordDeriv i stepSymbol k| * (L * H)) := by
        gcongr
        · exact hu_hd.2
        · exact affine_deriv_bound hφ hbΦ hΦ i k
        · exact affine_deriv_bound hf haF hF i k
        · exact hu_hd.1
      _ ≤ |coordDeriv i stepSymbol k| * (G * H ^ 2) := by
        calc
          _ = |coordDeriv i stepSymbol k| * (K * (B * H + A * L * H ^ 2)) := by ring
          _ ≤ |coordDeriv i stepSymbol k| * (K * (B * (2 * H ^ 2) + A * L * H ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hHpow hB) le_rfl) hK'.le) (abs_nonneg _)
          _ = _ := by dsimp only [G]; ring
  have hcross {f : Frequency → ℝ} {a : ℝ}
      (hf' : ∀ i, |coordDeriv i f k| ≤ a * |coordDeriv i stepSymbol k|) (ha' : 0 ≤ a) :
      |∑ i, coordDeriv i f k * coordDeriv i u k| ≤ a * G * H := by
    calc
      _ ≤ ∑ i, |coordDeriv i f k| * |coordDeriv i u k| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
          (fun i => coordDeriv i f k * coordDeriv i u k) Finset.univ
      _ ≤ ∑ i, a * G * H ^ 2 * coordDeriv i stepSymbol k ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs (coordDeriv i stepSymbol k)]
        exact (mul_le_mul (hf' i) (hgrad i) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        calc
          _ = (a * G * H) * ((∑ i, coordDeriv i stepSymbol k ^ 2) * H) := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) hJsum
  have hlapF : |laplacian data.F k| ≤ A :=
    (affine_lap_bound hf haF hF k).trans
      (add_le_add (mul_le_of_le_one_right ha (abs_stepSymbol_le_one k)) le_rfl)
  have hlapΦ : |laplacian data.Φ k| ≤ B :=
    (affine_lap_bound hφ hbΦ hΦ k).trans
      (add_le_add (mul_le_of_le_one_right hb (abs_stepSymbol_le_one k)) le_rfl)
  have hlap : |laplacian u k| ≤ D * H ^ 2 := by
    rw [hsecond, abs_mul, abs_of_nonneg hd₀]
    calc
      _ ≤ d * (|laplacian data.Φ k| + |laplacian data.F k| * u k +
          2 * |∑ i, coordDeriv i data.F k * coordDeriv i u k|) := by
        apply mul_le_mul_of_nonneg_left _ hd₀
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · simpa only [abs_mul, abs_of_nonneg hu₀] using
            abs_add_le (laplacian data.Φ k) (laplacian data.F k * u k)
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (K * H) * (B + A * (L * H) + 2 * (A * G * H)) := by
        gcongr
        · exact hu_hd.2
        · exact hu_hd.1
        · exact hcross (affine_deriv_bound hf haF hF · k) hA
      _ ≤ D * H ^ 2 := by
        calc
          _ = K * (B * H + A * L * H ^ 2 + 2 * A * G * H ^ 2) := by ring
          _ ≤ K * (B * (2 * H ^ 2) + A * L * H ^ 2 + 2 * A * G * H ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hHpow hB) le_rfl) le_rfl) hK'.le
          _ = _ := by dsimp only [D]; ring
  have hgradSq : (∑ i, coordDeriv i u k ^ 2) ≤ G ^ 2 * H ^ 3 := by
    calc
      _ ≤ ∑ i, G ^ 2 * H ^ 4 * coordDeriv i stepSymbol k ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := pow_le_pow_left₀ (abs_nonneg _) (hgrad i) 2
        rw [sq_abs, mul_pow, sq_abs] at hi
        exact hi.trans_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        calc
          _ = (G ^ 2 * H ^ 3) * ((∑ i, coordDeriv i stepSymbol k ^ 2) * H) := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) hJsum
  have hprod := continuation_laplacian_product_rule hp' k 0 0
  simp only [russoSymbol, Nat.zero_add, pow_zero, pow_one, mul_one] at hprod
  change |laplacian (fun ξ => u ξ ^ 2 * stepSymbol ξ) k| ≤ _
  rw [← abs_neg, hprod]
  have hj := abs_stepSymbol_le_one k
  have ht₁ : |2 * -laplacian u k * u k * j| ≤ 2 * (D * H ^ 2) * (L * H) * 1 := by
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_neg, abs_of_nonneg hu₀]
    gcongr
    exact hu_hd.1
  have ht₂ : |u k ^ 2 * j| ≤ (L * H) ^ 2 * 1 := by
    simp only [abs_mul, abs_of_nonneg (sq_nonneg (u k))]
    gcongr
    exact hu_hd.1
  have ht₃ : |2 * j * ∑ i, coordDeriv i u k ^ 2| ≤ 2 * 1 * (G ^ 2 * H ^ 3) := by
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (coordDeriv i u k))]
    gcongr
  have ht₄ : |4 * u k * ∑ i, coordDeriv i u k * coordDeriv i stepSymbol k| ≤
      4 * (L * H) * (1 * G * H) := by
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hu₀]
    gcongr
    · exact hu_hd.1
    · simpa only [mul_comm (coordDeriv _ u k) (coordDeriv _ stepSymbol k)] using
        hcross (f := stepSymbol) (fun _ => by simp) zero_le_one
  have abs_sub_bound (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  refine (abs_sub_bound _ _).trans ?_
  have ht := add_le_add (add_le_add (add_le_add ht₁ ht₂) ht₃) ht₄
  have htri := add_le_add (abs_sub_bound (2 * -laplacian u k * u k * j + u k ^ 2 * j)
    (2 * j * ∑ i, coordDeriv i u k ^ 2)) (le_refl |4 * u k * ∑ i,
      coordDeriv i u k * coordDeriv i stepSymbol k|)
  refine (htri.trans (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl)).trans (ht.trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left hHpow' (sq_nonneg L),
    mul_le_mul_of_nonneg_left hHpow' (show 0 ≤ 4 * L * G by positivity)]

private theorem frequency_finrank : Module.finrank ℝ Frequency = 10 := by
  simp [Frequency, dd]

private theorem torusMeasure_le_volume : torusMeasure ≤ volume := by
  have h : (ENNReal.ofReal ((2 * Real.pi) ^ dd))⁻¹ ≤ 1 := by
    rw [ENNReal.inv_le_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  intro s
  rw [torusMeasure, Measure.smul_apply, smul_eq_mul]
  exact (mul_le_of_le_one_left zero_le h).trans (Measure.restrict_le_self (s := torusBox) s)

private def cutoffProfile (k : Frequency) : ℝ := ((max 1 ‖k‖) ^ 12)⁻¹

private theorem cutoffProfile_nonneg (k : Frequency) : 0 ≤ cutoffProfile k :=
  inv_nonneg.mpr (by positivity)

private theorem cutoffProfile_integrable : Integrable cutoffProfile := by
  change Integrable (fun k : Frequency => ((max 1 ‖k‖) ^ 12)⁻¹)
  rw [integrable_fun_norm_addHaar volume (f := fun y : ℝ => ((max 1 y) ^ 12)⁻¹), frequency_finrank]
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · refine ((continuous_id.pow 9).integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set
      Ioc_subset_Icc_self |>.congr_fun ?_ measurableSet_Ioc
    intro y hy
    simp [max_eq_left hy.2]
  · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).congr_fun
      ?_ measurableSet_Ioi
    intro y hy
    have hy' : 0 < y := zero_lt_one.trans (mem_Ioi.mp hy)
    simp only [smul_eq_mul, max_eq_right (mem_Ioi.mp hy).le]
    rw [← Real.rpow_natCast y 9, ← Real.rpow_natCast y 12, ← Real.rpow_neg hy'.le,
      ← Real.rpow_add hy']
    norm_num

private theorem cutoff_measurable (p : ℝ) : Measurable (frequencyCutoff p) := by
  exact Measurable.ite (measurableSet_singleton (0 : Frequency)) measurable_const
    (measurable_const.min greenSymbol_measurable)

/-- [PROVED] The sixth power of the cutoff has integral of order at most the susceptibility
in dimension ten. Dilation by the square root of the susceptibility splits the radial integral
at the inverse square-root scale. -/
theorem summability_cutoff_integral : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Ico pTwo pc,
    Integrable (fun k => frequencyCutoff p k ^ 6) torusMeasure ∧
    Real.sqrt (torusIntegral (fun k => frequencyCutoff p k ^ 6)) ≤ C * (chi p) ^ (1 / 2 : ℝ) := by
  let B : ℝ := max 1 (5 * Real.pi ^ 2)
  let I := ∫ k, cutoffProfile k
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hI : 0 ≤ I := integral_nonneg cutoffProfile_nonneg
  refine ⟨1 + Real.sqrt (B ^ 6 * I), by positivity, ?_⟩
  intro p hp
  let S := Real.sqrt (chi p)
  have hχ : 0 < chi p := zero_lt_one.trans_le (chi_ge_one hp)
  have hS : 0 < S := Real.sqrt_pos.mpr hχ
  have hSsq : S ^ 2 = chi p := Real.sq_sqrt hχ.le
  let majorant (k : Frequency) := (B * chi p) ^ 6 * cutoffProfile (S • k)
  have hmaj₀ (k : Frequency) : 0 ≤ majorant k := mul_nonneg (by positivity) (cutoffProfile_nonneg _)
  have hmaj : Integrable majorant := (cutoffProfile_integrable.comp_smul hS.ne').const_mul _
  have hle : ∀ᵐ k ∂torusMeasure, frequencyCutoff p k ^ 6 ≤ majorant k := by
    filter_upwards [ae_mem_torus_punctured] with k ⟨hk, hk0⟩
    have ⟨hhalf, hcap, _⟩ := cutoff_bounds hp hk
    have h₀ : 0 ≤ frequencyCutoff p k := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hhalf
    have hnorm : ‖S • k‖ ^ 2 = chi p * ‖k‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hS.le, mul_pow, hSsq]
    have hM : 0 < max 1 ‖S • k‖ := zero_lt_one.trans_le (le_max_left _ _)
    have hscaled : frequencyCutoff p k * (max 1 ‖S • k‖) ^ 2 ≤ B * chi p := by
      rcases le_total ‖S • k‖ 1 with h | h
      · rw [max_eq_left h, one_pow, mul_one]
        exact hcap.trans (le_mul_of_one_le_left hχ.le (le_max_left _ _))
      · rw [max_eq_right h, hnorm, mul_left_comm (frequencyCutoff p k)]
        have hcap' : frequencyCutoff p k ≤ B * (‖k‖ ^ 2)⁻¹ := by
          rw [frequencyCutoff, ite_eq_right hk0]
          exact (min_le_right _ _).trans ((green_le_inv_norm_sq hk hk0).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
        rw [mul_comm B (chi p)]
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hcap' (sq_nonneg _)).trans_eq ?_) hχ.le
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hk0)), mul_one]
    have hpow := pow_le_pow_left₀ h₀ ((le_div_iff₀ (pow_pos hM 2)).mpr hscaled) 6
    rw [div_pow, ← pow_mul, div_eq_mul_inv] at hpow
    exact hpow
  have htorus := hmaj.mono_measure torusMeasure_le_volume
  have hf : Integrable (fun k => frequencyCutoff p k ^ 6) torusMeasure := by
    refine htorus.mono' ((cutoff_measurable p).pow_const 6).aestronglyMeasurable ?_
    filter_upwards [hle] with k hk
    rwa [Real.norm_of_nonneg (show 0 ≤ frequencyCutoff p k ^ 6 from (by decide : Even 6).pow_nonneg _)]
  have hscale : (S ^ 10)⁻¹ * (B * chi p) ^ 6 = B ^ 6 * chi p := by
    rw [show S ^ 10 = (S ^ 2) ^ 5 by ring, hSsq]
    field_simp [hχ.ne']
  have hi : torusIntegral (fun k => frequencyCutoff p k ^ 6) ≤ (B ^ 6 * I) * chi p := calc
    _ ≤ ∫ k, majorant k ∂torusMeasure := integral_mono_ae hf htorus hle
    _ ≤ ∫ k, majorant k := integral_mono_measure torusMeasure_le_volume
      (Eventually.of_forall hmaj₀) hmaj
    _ = _ := by
      rw [show (∫ k, majorant k) = (B * chi p) ^ 6 * ∫ k, cutoffProfile (S • k) from integral_const_mul _ _,
        Measure.integral_comp_smul_of_nonneg volume cutoffProfile S (hR := hS.le), frequency_finrank,
        smul_eq_mul, ← mul_assoc, mul_comm ((B * chi p) ^ 6), hscale]
      change (B ^ 6 * chi p) * I = (B ^ 6 * I) * chi p
      ring
  refine ⟨hf, (Real.sqrt_le_sqrt hi).trans ?_⟩
  rw [Real.sqrt_mul (mul_nonneg (by positivity) hI), ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

private theorem weighted_square_integral {p : ℝ} (hp : p ∈ Ico pTwo pc) :
    let w := fun x => normsq x * V p 2 1 x
    Summable (fun x => w x ^ 2) ∧
      (∑' x, w x ^ 2) =
        torusIntegral (fun k => |laplacian (fun ξ => fourierReal (tau p) ξ ^ 2 * stepSymbol ξ) k| ^ 2) ∧
      Integrable (fun k => |laplacian (fun ξ => fourierReal (tau p) ξ ^ 2 * stepSymbol ξ) k| ^ 2)
        torusMeasure := by
  intro w
  have hp' := summability_subcritical hp
  have hpi : p ∈ Ico 0 pc := ⟨hp'.1.le, hp'.2⟩
  have hw₀ (x : Sites) : 0 ≤ w x := mul_nonneg (normsq_nonneg x) (V_nonneg p 2 1 x)
  have hw : Summable w := by
    simpa only [w, abs_of_nonneg (V_nonneg p 2 1 _)] using (V_moment hpi 2 1).2
  have hsq : Summable (fun x => w x ^ 2) := by
    refine (hw.mul_right (∑' x, w x)).of_nonneg_of_le (fun _ => sq_nonneg _) fun x => ?_
    exact (pow_two (w x)).trans_le (mul_le_mul_of_nonneg_left
      (hw.le_tsum x (fun y _ => hw₀ y)) (hw₀ x))
  have hsymm : ∀ x, w (-x) = w x := symmetric_even (fun x σ sign => by
    simp only [w, normsq_symmetric, V_symmetric p 2 1 x σ sign])
  have hv : fourierReal (V p 2 1) = fun k => fourierReal (tau p) k ^ 2 * stepSymbol k := by
    funext k
    simpa only [fourierReal, Complex.ofReal_re, pow_one] using congrArg Complex.re (V_fourier hpi 2 1 k)
  have hf (k : Frequency) : fourier (fun x => (w x : ℂ)) k =
      (-laplacian (fun ξ => fourierReal (tau p) ξ ^ 2 * stepSymbol ξ) k : ℝ) := by
    rw [fourier_of_even hsymm, ← hv]
    exact congrArg Complex.ofReal (fourierWeightedLaplacian _ (V_moment hpi 2 1).1 (V_moment hpi 2 1).2 k)
  obtain ⟨hint, hEq⟩ := fourierPlancherel (fun x => (w x : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_of_nonneg (hw₀ _)] using hw)
  simp only [hf, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hw₀ _)] at hint hEq
  exact ⟨hsq, hEq.symm, hint⟩

/-- [PROVED] Plancherel transfers the cutoff bound for the product Laplacian to the
weighted two-step convolution in the counting measure of the lattice. -/
theorem summability_weighted_bound {C p : ℝ} (hC : 0 ≤ C) (hp : p ∈ Ico pTwo pc)
    (h : ∀ k ∈ torusBox,
      |laplacian (fun ξ => fourierReal (tau p) ξ ^ 2 * stepSymbol ξ) k| ≤ C * frequencyCutoff p k ^ 3) :
    let w := fun x => normsq x * V p 2 1 x
    Summable (fun x => w x ^ 2) ∧
      latticeL2Norm w ≤ C * Real.sqrt (torusIntegral (fun k => frequencyCutoff p k ^ 6)) := by
  intro w
  obtain ⟨hs, he, hi⟩ := weighted_square_integral hp
  obtain ⟨_, _, hcut⟩ := summability_cutoff_integral
  have hle := integral_mono_ae hi ((hcut p hp).1.const_mul (C ^ 2)) (by
    filter_upwards [ae_mem_torus_punctured] with k hk
    exact (pow_le_pow_left₀ (abs_nonneg _) (h k hk.1) 2).trans_eq (by ring))
  refine ⟨hs, ?_⟩
  rw [latticeL2Norm, he]
  unfold torusIntegral
  refine (Real.sqrt_le_sqrt hle).trans_eq ?_
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

private def approachCritical (p : ℝ) (n : ℕ) : ℝ := pc - (pc - p) * (1 / 2 : ℝ) ^ n

private theorem approachCritical_mem {p : ℝ} (hp : p < pc) (n : ℕ) :
    approachCritical p n ∈ Ico p pc := by
  have hr : 0 < (1 / 2 : ℝ) ^ n := by positivity
  have hr' : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hd := sub_pos.mpr hp
  exact ⟨by dsimp [approachCritical]; nlinarith only [mul_le_mul_of_nonneg_left hr' hd.le],
    sub_lt_self _ (mul_pos hd hr)⟩

private theorem approachCritical_mono {p : ℝ} (hp : p ≤ pc) : Monotone (approachCritical p) := by
  intro a b hab
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab) (sub_nonneg.mpr hp)) _

private theorem approachCritical_tendsto (p : ℝ) : Tendsto (approachCritical p) atTop (𝓝 pc) := by
  have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (show |(1 / 2 : ℝ)| < 1 by norm_num)
  change Tendsto (fun n : ℕ => pc - (pc - p) * (1 / 2 : ℝ) ^ n) atTop (𝓝 pc)
  simpa only [mul_zero, sub_zero] using (h.const_mul (pc - p)).const_sub pc

private theorem tau_tendsto_critical {s : ℕ → ℝ} (hmono : Monotone s) (hsub : ∀ n, s n ≤ pc)
    (hs : Tendsto s atTop (𝓝 pc)) (x : Sites) :
    Tendsto (fun n => tau (s n) x) atTop (𝓝 (tau pc x)) := by
  let E (p : ℝ) : Set (SpreadWgt dd 1) := {ω | x ∈ spreadCluster ω p (0 : Sites)}
  have hEs : Monotone (E ∘ s) := fun a b hab ω hω =>
    hω.mono (fun _ _ he => ⟨he.1, he.2.trans (hmono hab)⟩) _ _
  have hae : (⋃ n, E (s n)) =ᵐ[spreadLaw dd 1] E pc := by
    have hlabels := spreadLaw_coordinate_ae (d := dd) (R := 1) (fun u => u ≠ spreadPc dd 1)
      (by rw [ae_iff]; simp)
    filter_upwards [hlabels] with ω hω
    apply propext
    refine ⟨?_, ?_⟩
    · intro he
      obtain ⟨n, hn⟩ := mem_iUnion.mp he
      exact hn.mono (fun _ _ hab => ⟨hab.1, hab.2.trans (hsub n)⟩) _ _
    · intro hx
      have hpath (y : Sites) (hy : Relation.ReflTransGen (spreadOpened ω pc) 0 y) :
          ∃ n, Relation.ReflTransGen (spreadOpened ω (s n)) 0 y := by
        induction hy with
        | refl => exact ⟨0, .refl⟩
        | @tail a b _ hab ih =>
          obtain ⟨m, hm⟩ := ih
          have hlt : MSF.Highdim.spreadWeight ω a b < pc := by
            refine lt_of_le_of_ne hab.2 ?_
            rw [spreadWeight_eq_label ω hab.1]
            exact fun h => hω _ (Subtype.ext h)
          obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop m).and
            (hs.eventually (Ioi_mem_nhds hlt))).exists
          exact ⟨n, .tail (hm.mono (fun _ _ he => ⟨he.1, he.2.trans (hmono hn)⟩) _ _)
            ⟨hab.1, (mem_Ioi.mp hn').le⟩⟩
      exact mem_iUnion.mpr (hpath x hx)
  have ht := tendsto_measure_iUnion_atTop (μ := spreadLaw dd 1) hEs
  change Tendsto (fun n => (spreadLaw dd 1) (E (s n))) atTop
    (𝓝 ((spreadLaw dd 1) (⋃ n, E (s n)))) at ht
  rw [measure_congr hae] at ht
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht

private theorem chi_differentiable {p : ℝ} (hp : p ∈ Ico pTwo pc) : DifferentiableAt ℝ chi p :=
  (subcritical_susceptibility_russo (summability_subcritical hp)).differentiableAt

private theorem chi_power_continuousOn {p b : ℝ} (hp : p ∈ Ico pTwo pc) (hb : b < pc) (a : ℝ) :
    ContinuousOn (fun t => (chi t) ^ a) (Icc p b) := by
  intro q hq
  have hq' : q ∈ Ico pTwo pc := ⟨hp.1.trans hq.1, hq.2.trans_lt hb⟩
  exact ((chi_differentiable hq').continuousAt.rpow_const (Or.inl
    (zero_lt_one.trans_le (chi_ge_one hq')).ne')).continuousWithinAt

private theorem chi_integral_segment {p b c : ℝ} (hp : p ∈ Ico pTwo pc) (hpb : p ≤ b) (hb : b < pc)
    (hc : 0 < c) (hode : ∀ q ∈ Ico pTwo pc, c * chi q ^ 2 ≤ deriv chi q) :
    (∫ q in p..b, chi q ^ (1 / 2 : ℝ)) ≤ (2 / c) * chi p ^ (-1 / 2 : ℝ) := by
  let F (q : ℝ) := -(chi q ^ (-1 / 2 : ℝ))
  have hF : ContinuousOn F (Icc p b) := (chi_power_continuousOn hp hb _).neg
  have hcont := chi_power_continuousOn hp hb (1 / 2)
  let d (q : ℝ) := -(deriv chi q * (-1 / 2 : ℝ) * chi q ^ ((-1 / 2 : ℝ) - 1))
  have hd (q : ℝ) (hq : q ∈ Ioo p b) : HasDerivWithinAt F (d q) (Ioi q) q := by
    have hq' : q ∈ Ico pTwo pc := ⟨hp.1.trans hq.1.le, hq.2.trans hb⟩
    exact (((chi_differentiable hq').hasDerivAt.rpow_const (p := (-1 / 2 : ℝ))
      (Or.inl (zero_lt_one.trans_le (chi_ge_one hq')).ne')).neg).hasDerivWithinAt
  have hrate (q : ℝ) (hq : q ∈ Ioo p b) : (c / 2) * chi q ^ (1 / 2 : ℝ) ≤ d q := by
    have hq' : q ∈ Ico pTwo pc := ⟨hp.1.trans hq.1.le, hq.2.trans hb⟩
    have hχ := zero_lt_one.trans_le (chi_ge_one hq')
    calc
      _ = (chi q ^ ((-1 / 2 : ℝ) - 1) / 2) * (c * chi q ^ 2) := by
        rw [← Real.rpow_natCast (chi q) 2, Nat.cast_ofNat]
        calc
          _ = (c / 2) * (chi q ^ ((-1 / 2 : ℝ) - 1) * chi q ^ (2 : ℝ)) := by
            rw [← Real.rpow_add hχ]
            norm_num
          _ = _ := by ring
      _ ≤ (chi q ^ ((-1 / 2 : ℝ) - 1) / 2) * deriv chi q :=
        mul_le_mul_of_nonneg_left (hode q hq') (by positivity)
      _ = d q := by dsimp only [d]; ring
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hpb hF hd
    (hcont.integrableOn_Icc.const_mul (c / 2)) hrate
  rw [intervalIntegral.integral_const_mul] at h
  have hFb : F b ≤ 0 := neg_nonpos.mpr (Real.rpow_nonneg
    (zero_le_one.trans (chi_ge_one ⟨hp.1.trans hpb, hb⟩)) _)
  have hh : (c / 2) * (∫ q in p..b, chi q ^ (1 / 2 : ℝ)) ≤ chi p ^ (-1 / 2 : ℝ) := by
    dsimp only [F] at h hFb
    linarith only [h, hFb]
  have hratepos : 0 < c / 2 := by positivity
  calc
    _ ≤ chi p ^ (-1 / 2 : ℝ) / (c / 2) := (le_div_iff₀ hratepos).mpr (by rw [mul_comm]; exact hh)
    _ = _ := by field_simp [hc.ne']

private theorem integral_tendsto_critical {f : ℝ → ℝ} {p : ℝ} (hp : p < pc)
    (hf : IntegrableOn f (Ioc p pc)) :
    Tendsto (fun n => ∫ q in p..approachCritical p n, f q) atTop (𝓝 (∫ q in p..pc, f q)) := by
  have hu : (⋃ n, Ioc p (approachCritical p n)) = Ioo p pc := by
    ext t
    refine ⟨?_, ?_⟩
    · intro ht
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      exact ⟨hn.1, hn.2.trans_lt (approachCritical_mem hp n).2⟩
    · intro ht
      obtain ⟨n, hn⟩ := ((approachCritical_tendsto p).eventually (Ioi_mem_nhds ht.2)).exists
      exact mem_iUnion.mpr ⟨n, ht.1, (mem_Ioi.mp hn).le⟩
  have hmono : Monotone (fun n => Ioc p (approachCritical p n)) := fun a b hab =>
    Ioc_subset_Ioc_right (approachCritical_mono hp.le hab)
  have hlim := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) hmono
    (show IntegrableOn f (⋃ n, Ioc p (approachCritical p n)) by rw [hu]; exact hf.mono_set Ioo_subset_Ioc_self)
  rw [hu, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.le] at hlim
  exact hlim.congr fun n => (intervalIntegral.integral_of_le (approachCritical_mem hp n).1).symm

/-- [PROVED] Integration of the susceptibility differential lower bound gives an integrable
square root up to criticality and an upper bound by the inverse square root at the lower endpoint. -/
theorem summability_chi_integral {p c : ℝ} (hp : p ∈ Ico pTwo pc) (hc : 0 < c)
    (hode : ∀ q ∈ Ico pTwo pc, c * chi q ^ 2 ≤ deriv chi q) :
    IntegrableOn (fun q => chi q ^ (1 / 2 : ℝ)) (Ioc p pc) ∧
    (∫ q in p..pc, chi q ^ (1 / 2 : ℝ)) ≤ (2 / c) * chi p ^ (-1 / 2 : ℝ) := by
  have hbound (n : ℕ) := chi_integral_segment hp (approachCritical_mem hp.2 n).1
    (approachCritical_mem hp.2 n).2 hc hode
  have hi : IntegrableOn (fun q => chi q ^ (1 / 2 : ℝ)) (Ioc p pc) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := (2 / c) * chi p ^ (-1 / 2 : ℝ)) (fun n => ?_)
      (approachCritical_tendsto p) (Eventually.of_forall fun n => ?_)
    · exact (chi_power_continuousOn hp (approachCritical_mem hp.2 n).2 _).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    · have hnorm (x : ℝ) : ‖chi x ^ (1 / 2 : ℝ)‖ = chi x ^ (1 / 2 : ℝ) :=
        Real.norm_of_nonneg (Real.rpow_nonneg (tsum_nonneg (tau_nonneg x)) _)
      simp_rw [hnorm, ← intervalIntegral.integral_of_le (approachCritical_mem hp.2 n).1]
      exact hbound n
  exact ⟨hi, le_of_tendsto (integral_tendsto_critical hp.2 hi) (Eventually.of_forall hbound)⟩

private theorem l2_of_finset_bounds {w : Sites → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : Finset Sites, Real.sqrt (∑ x ∈ s, w x ^ 2) ≤ C) :
    Summable (fun x => w x ^ 2) ∧ latticeL2Norm w ≤ C := by
  have hs (s : Finset Sites) : ∑ x ∈ s, w x ^ 2 ≤ C ^ 2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h s) 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg (w x))] at hh
  have hsum := summable_of_sum_le (fun x => sq_nonneg (w x)) hs
  refine ⟨hsum, (Real.sqrt_le_sqrt (hsum.tsum_le_of_sum_le hs)).trans_eq (Real.sqrt_sq hC)⟩

private theorem russo_finset_minkowski {p b C : ℝ} (hp : p ∈ Ico pTwo pc) (hpb : p ≤ b) (hb : b < pc)
    (hC : 0 ≤ C) (hbound : ∀ q ∈ Ico pTwo pc,
      Summable (fun x => (normsq x * V q 2 1 x) ^ 2) ∧
        latticeL2Norm (fun x => normsq x * V q 2 1 x) ≤ C * chi q ^ (1 / 2 : ℝ))
    (s : Finset Sites) : Real.sqrt (∑ x ∈ s, (normsq x * (tau b x - tau p x)) ^ 2) ≤
      20 * C * (∫ q in p..b, chi q ^ (1 / 2 : ℝ)) := by
  let w (x : Sites) := normsq x * (tau b x - tau p x)
  let S := Real.sqrt (∑ x ∈ s, w x ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hw (x : Sites) : 0 ≤ w x := mul_nonneg (normsq_nonneg _) (sub_nonneg.mpr (tau_param_mono hpb x))
  let F (q : ℝ) := ∑ x ∈ s, (w x * normsq x) * (tau q x - tau p x)
  let d (q : ℝ) := ∑ x ∈ s, (w x * normsq x) * deriv (fun t => tau t x) q
  have hτ (q : ℝ) (hq : q ∈ Icc p b) (x : Sites) := by
    have hq' : q ∈ Ioo 0 pc := summability_subcritical ⟨hp.1.trans hq.1, hq.2.trans_lt hb⟩
    let r := (q + pc) / 2
    have hr : r ∈ Ioo 0 pc := ⟨by dsimp [r]; linarith [hq.1, hq'.1, hq'.2],
      by dsimp [r]; linarith [hq'.2]⟩
    exact tau_deriv_estimate ⟨hq'.1, by dsimp [r]; linarith [hq'.2]⟩ hr x
  have hder (q : ℝ) (hq : q ∈ Icc p b) : HasDerivAt F (d q) q := by
    exact HasDerivAt.fun_sum fun x _ => (((hτ q hq x).1.hasDerivAt).sub_const _).const_mul _
  have hrate (q : ℝ) (hq : q ∈ Ioo p b) : d q ≤ (S * (20 * C)) * chi q ^ (1 / 2 : ℝ) := by
    have hq' := Ioo_subset_Icc_self hq
    let v (x : Sites) := normsq x * V q 2 1 x
    have hv := hbound q ⟨hp.1.trans hq.1.le, hq.2.trans hb⟩
    have hvS : Real.sqrt (∑ x ∈ s, v x ^ 2) ≤ C * chi q ^ (1 / 2 : ℝ) :=
      (Real.sqrt_le_sqrt (hv.1.sum_le_tsum s (fun x _ => sq_nonneg (v x)))).trans hv.2
    calc
      d q ≤ ∑ x ∈ s, (w x * normsq x) * (20 * V q 2 1 x) := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hτ q hq' x).2.2 (mul_nonneg (hw x) (normsq_nonneg x))
      _ = 20 * ∑ x ∈ s, w x * v x := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; dsimp [v]; ring
      _ ≤ 20 * (S * Real.sqrt (∑ x ∈ s, v x ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt s w v) (by norm_num)
      _ ≤ 20 * (S * (C * chi q ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvS hS) (by norm_num)
      _ = _ := by ring
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hpb
    (fun q hq => (hder q hq).continuousAt.continuousWithinAt)
    (fun q hq => (hder q (Ioo_subset_Icc_self hq)).hasDerivWithinAt)
    ((chi_power_continuousOn hp hb _).integrableOn_Icc.const_mul (S * (20 * C))) hrate
  have hFp : F p = 0 := by simp [F]
  have hFb : F b = S ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg (w x))]
    exact Finset.sum_congr rfl fun x _ => by dsimp [F, w]; ring
  rw [hFp, sub_zero, hFb, intervalIntegral.integral_const_mul] at h
  change S ≤ _
  rcases hS.eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg_of_forall hpb
      fun q => Real.rpow_nonneg (tsum_nonneg (tau_nonneg q)) _)
  · exact (mul_le_mul_iff_right₀ hpos).mp (by nlinarith only [h])

/-- [PROVED] The spatial Russo bound and finite-dimensional Minkowski inequality control the
weighted increment. Finite lattice sums pass to the critical parameter by monotone convergence. -/
theorem summability_weighted_increment {p c C : ℝ} (hp : p ∈ Ico pTwo pc) (hc : 0 < c) (hC : 0 ≤ C)
    (hode : ∀ q ∈ Ico pTwo pc, c * chi q ^ 2 ≤ deriv chi q)
    (hbound : ∀ q ∈ Ico pTwo pc,
      Summable (fun x => (normsq x * V q 2 1 x) ^ 2) ∧
        latticeL2Norm (fun x => normsq x * V q 2 1 x) ≤ C * chi q ^ (1 / 2 : ℝ)) :
    let w := fun x => normsq x * (tau pc x - tau p x)
    Summable (fun x => w x ^ 2) ∧
      latticeL2Norm w ≤ 20 * C * (∫ q in p..pc, chi q ^ (1 / 2 : ℝ)) := by
  intro w
  apply l2_of_finset_bounds (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg_of_forall hp.2.le
    fun q => Real.rpow_nonneg (tsum_nonneg (tau_nonneg q)) _))
  intro s
  have hτ (x : Sites) := tau_tendsto_critical (approachCritical_mono hp.2.le)
    (fun n => (approachCritical_mem hp.2 n).2.le) (approachCritical_tendsto p) x
  have hsum : Tendsto (fun n => Real.sqrt
      (∑ x ∈ s, (normsq x * (tau (approachCritical p n) x - tau p x)) ^ 2)) atTop
      (𝓝 (Real.sqrt (∑ x ∈ s, w x ^ 2))) :=
    (tendsto_finsetSum s fun x _ => (((hτ x).sub_const (tau p x)).const_mul (normsq x)).pow 2).sqrt
  have hint := (integral_tendsto_critical hp.2 (summability_chi_integral hp hc hode).1).const_mul (20 * C)
  exact le_of_tendsto_of_tendsto' hsum hint fun n => russo_finset_minkowski hp
    (approachCritical_mem hp.2 n).1 (approachCritical_mem hp.2 n).2 hC hbound s

private abbrev cube (r : ℕ) := boxSites dd r

private theorem mem_cube {x : Sites} {r : ℕ} : x ∈ cube r ↔ rad x ≤ r := by
  change x ∈ (cube r : Set Sites) ↔ _
  rw [coe_boxSites]
  simp [WP2.box]

private theorem rad_le_step {u v : Sites} (h : spreadAdj 1 u v) : rad (v - u) ≤ 1 := by
  have h' := (adj_sub u v).mp h
  rw [rad_le_iff]
  intro i
  have hl : latticeL1 (v - u) ≤ 1 := by
    simpa only [spreadAdj, latticeL1, Pi.zero_apply, zero_sub, Int.natAbs_neg] using h'.2
  exact (Finset.single_le_sum (f := fun j : Fin dd => ((v - u) j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hl

private theorem rad_sub_add (v u : Sites) : rad v ≤ rad (v - u) + rad u := by
  have h := norm_add_le (v - u) u
  rw [sub_add_cancel, ← rad_eq_norm, ← rad_eq_norm, ← rad_eq_norm] at h
  exact_mod_cast h

private theorem escapeFlux_eq_cutMass (p : ℝ) (r : ℕ) : escapeFlux p r = p * cutMass (cube r) p := by
  let C : Set (Sites × Sites) := edgesBetween 1 (cube r : Set Sites) (cube r : Set Sites)ᶜ
  let f (e : Sites × Sites) := C.indicator (fun e => connectionIn (cube r) p 0 e.1) e
  have hC : C.Finite := finite_referenceExits 1 (cube r)
  have hf : Summable f := summable_of_ne_finset_zero (s := hC.toFinset) fun e he =>
    indicator_of_notMem (fun hm => he (hC.mem_toFinset.mpr hm)) _
  have heq : escapeFlux p r = p * (∑' u, ∑' v, f (u, v)) := by
    dsimp only [escapeFlux]
    apply congrArg (p * ·)
    apply tsum_congr
    intro u
    apply tsum_congr
    intro v
    simp only [f, C, indicator, edgesBetween, mem_ofPred_eq, mem_compl_iff, coe_boxSites]
  rw [heq, ← hf.tsum_prod]
  exact congrArg (p * ·) (tsum_subtype C (fun e => connectionIn (cube r) p 0 e.1)).symm

private theorem cube_inner_boundary {r : ℕ} {u v : Sites} (hu : u ∈ cube r) (hv : v ∉ cube r)
    (hadj : spreadAdj 1 u v) : rad u = r := by
  have h := (rad_sub_add v u).trans (Nat.add_le_add_right (rad_le_step hadj) _)
  have hu' := mem_cube.mp hu
  have hv' : r < rad v := lt_of_not_ge fun hh => hv (mem_cube.mpr hh)
  omega

private theorem escapeFlux_le_layer {p : ℝ} (hp : p ∈ Icc 0 1) (hτ : Summable (tau p)) (r : ℕ) :
    escapeFlux p r ≤ 20 * (∑' x : Sites, if rad x = r then tau p x else 0) := by
  let A := WP2.box (0 : Sites) r
  let f (u v : Sites) := if u ∈ A ∧ v ∉ A ∧ spreadAdj 1 u v then connectionIn A p 0 u else 0
  let layer (u : Sites) := if rad u = r then tau p u else 0
  have hlayer (u : Sites) : 0 ≤ layer u := by dsimp [layer]; split <;> simp [tau_nonneg]
  have hcap (u : Sites) : layer u ≤ tau p u := by dsimp [layer]; split <;> simp [tau_nonneg]
  have hsum : Summable layer := hτ.of_nonneg_of_le hlayer hcap
  have hf₀ (u v : Sites) : 0 ≤ f u v := by dsimp [f]; split <;> simp [connectionIn, measureReal_nonneg]
  have hle (u : Sites) : (∑' v, f u v) ≤ 20 * layer u := by
    let N := (unitSteps dd).image ((u + ·) : Sites → Sites)
    have hmem {v : Sites} (h : spreadAdj 1 u v) : v ∈ N :=
      Finset.mem_image.mpr ⟨v - u, mem_unitSteps.mpr ((adj_sub u v).mp h), by abel⟩
    rw [tsum_eq_sum (s := N) (fun v hv => by simp [f, show ¬ spreadAdj 1 u v from fun h => hv (hmem h)])]
    have hcard : N.card ≤ 20 := Finset.card_image_le.trans (by rw [card_unitSteps]; decide)
    have hterm (v : Sites) : f u v ≤ layer u := by
      dsimp [f]
      split
      · rename_i h
        have hu : u ∈ cube r := by
          change u ∈ (cube r : Set Sites)
          rw [coe_boxSites]
          exact h.1
        have hv : v ∉ cube r := by
          change v ∉ (cube r : Set Sites)
          rw [coe_boxSites]
          exact h.2.1
        rw [show layer u = tau p u by simp [layer, cube_inner_boundary hu hv h.2.2]]
        exact measureReal_mono (fun _ hω => hω.2.2.mono (fun _ _ he => he.2.2) _ _)
      · exact hlayer u
    calc
      _ ≤ ∑ v ∈ N, layer u := Finset.sum_le_sum fun v _ => hterm v
      _ = (N.card : ℝ) * layer u := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hlayer u)
  have hfSum := (hsum.mul_left 20).of_nonneg_of_le (fun u => tsum_nonneg (hf₀ u)) hle
  have h := hfSum.tsum_le_tsum hle (hsum.mul_left 20)
  rw [tsum_mul_left] at h
  change p * (∑' u, ∑' v, f u v) ≤ _
  exact (mul_le_of_le_one_left (tsum_nonneg fun u => tsum_nonneg (hf₀ u)) hp.2).trans h

private theorem flux_finset_sum {p : ℝ} (hp : p ∈ Icc 0 1) (hτ : Summable (tau p)) (s : Finset ℕ) :
    ∑ r ∈ s, escapeFlux p r ≤ 20 * chi p := by
  let layer (r : ℕ) (u : Sites) := if rad u = r then tau p u else 0
  have hsum (r : ℕ) : Summable (layer r) := hτ.of_nonneg_of_le
    (fun u => by dsimp [layer]; split <;> simp [tau_nonneg])
    (fun u => by dsimp [layer]; split <;> simp [tau_nonneg])
  calc
    _ ≤ ∑ r ∈ s, 20 * ∑' u, layer r u := Finset.sum_le_sum fun r _ => escapeFlux_le_layer hp hτ r
    _ = 20 * ∑' u, ∑ r ∈ s, layer r u := by
      rw [← Finset.mul_sum, Summable.tsum_finsetSum (fun r _ => hsum r)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left ((summable_sum (s := s) (fun r _ => hsum r)).tsum_le_tsum ?_ hτ) (by norm_num)
      intro u
      simp only [layer, Finset.sum_ite_eq]
      split <;> simp [tau_nonneg]

/-- [PROVED] Each inner boundary site contributes only at its own cube radius. Summing
over all integer radii gives at most the lattice degree times the susceptibility. -/
theorem summability_flux_sum {p : ℝ} (hp : p ∈ Icc 0 1) (hτ : Summable (tau p)) :
    Summable (escapeFlux p) ∧ (∑' r : ℕ, escapeFlux p r) ≤ 20 * chi p := by
  have hnonneg : 0 ≤ escapeFlux p := fun r => by
    rw [escapeFlux_eq_cutMass, cutMass]
    exact mul_nonneg hp.1 (tsum_nonneg fun _ => measureReal_nonneg)
  have hsum := summable_of_sum_le hnonneg (flux_finset_sum hp hτ)
  exact ⟨hsum, hsum.tsum_le_of_sum_le (flux_finset_sum hp hτ)⟩

private theorem exists_small_cube {p : ℝ} (hp : p ∈ Icc 0 1) (hτ : Summable (tau p)) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ 42 * chi p ∧ escapeFlux p r ≤ 1 / 2 := by
  let N := ⌊40 * chi p⌋₊ + 1
  have hχ := chi_one_le hτ
  have hNpos : 0 < N := by dsimp only [N]; omega
  have hN : 40 * chi p < (N : ℝ) := by
    dsimp only [N]
    exact_mod_cast Nat.lt_floor_add_one (40 * chi p)
  have hN' : (N : ℝ) ≤ 42 * chi p := by
    dsimp only [N]
    push_cast
    linarith only [Nat.floor_le (show 0 ≤ 40 * chi p by positivity), hχ]
  by_contra! hbad
  have hstrict : ∑ r ∈ Finset.Icc 1 N, (1 / 2 : ℝ) < ∑ r ∈ Finset.Icc 1 N, escapeFlux p r := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hNpos⟩⟩
    · intro r hr
      obtain ⟨hr₁, hrN⟩ := Finset.mem_Icc.mp hr
      exact hbad r hr₁ ((Nat.cast_le.mpr hrN).trans hN')
  have hsum := flux_finset_sum hp hτ (Finset.Icc 1 N)
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hstrict
  linarith only [hstrict, hsum, hN]

private theorem cube_decay {p : ℝ} (hp : p ∈ Icc 0 1) {r : ℕ} (hr : escapeFlux p r ≤ 1 / 2)
    (n : ℕ) (x : Sites) (hx : n * (r + 1) ≤ rad x) : tau p x ≤ (1 / 2 : ℝ) ^ n := by
  induction n generalizing x with
  | zero =>
    simpa only [pow_zero, tau] using (measureReal_le_one (μ := spreadLaw dd 1)
      (s := {ω | x ∈ spreadCluster ω p (0 : Sites)}))
  | succ n ih =>
    have h0 : (0 : Sites) ∈ cube r := mem_cube.mpr (by simp [WP2.rad])
    have hx' : x ∉ cube r := by intro hm; have := mem_cube.mp hm; rw [Nat.succ_mul] at hx; omega
    have he (e : Cut (cube r)) : rad e.val.2 ≤ r + 1 := by
      have hu := mem_cube.mp e.property.1
      have h := (rad_sub_add e.val.2 e.val.1).trans
        (Nat.add_le_add (rad_le_step e.property.2.2) hu)
      omega
    have hshift (e : Cut (cube r)) : n * (r + 1) ≤ rad (x - e.val.2) := by
      have := rad_sub_add x e.val.2
      have := he e
      rw [Nat.succ_mul] at hx
      omega
    let _ : Fintype (Cut (cube r)) := (finite_referenceExits 1 (cube r)).fintype
    let w (e : Cut (cube r)) := (spreadLaw dd 1).real (insideEvent (cube r) p 0 e.val.1) * p
    have hw (e : Cut (cube r)) : 0 ≤ w e := mul_nonneg measureReal_nonneg hp.1
    have hmass : ∑ e, w e ≤ 1 / 2 := by
      rw [escapeFlux_eq_cutMass, cutMass, tsum_fintype, Finset.mul_sum] at hr
      simpa only [w, mul_comm p] using hr
    calc
      tau p x ≤ ∑ e, w e * tau p (x - e.val.2) := by simpa only [tsum_fintype] using homogeneous_first_exit h0 hp hx'
      _ ≤ ∑ e, w e * (1 / 2 : ℝ) ^ n := Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (ih _ (hshift e)) (hw e)
      _ ≤ _ := by
        rw [← Finset.sum_mul, pow_succ, mul_comm ((1 / 2 : ℝ) ^ n)]
        exact mul_le_mul_of_nonneg_right hmass (by positivity)

private theorem tau_one (x : Sites) : tau 1 x = 1 := by
  have hall (ω : SpreadWgt dd 1) : x ∈ spreadCluster ω 1 (0 : Sites) := by
    refine (spreadAdj_reachable (by decide : 1 ≤ 1) x).mono (fun a b hab => ?_) _ _
    exact ⟨hab, by rw [spreadWeight_eq_label ω hab]; exact (ω _).property.2⟩
  rw [tau, show {ω | x ∈ spreadCluster ω 1 (0 : Sites)} = univ from eq_univ_of_forall hall]
  simp [measureReal_def]

private theorem cutMass_tendsto_from_above (W : Finset Sites) {s : ℕ → ℝ} {a : ℝ}
    (hs : Tendsto s atTop (𝓝 a)) (hanti : Antitone s) (hle : ∀ n, a ≤ s n) :
    Tendsto (fun n => cutMass W (s n)) atTop (𝓝 (cutMass W a)) := by
  let _ : Fintype (Cut W) := (finite_referenceExits 1 W).fintype
  rw [show (fun n => cutMass W (s n)) = fun n => ∑ e : Cut W,
      (spreadLaw dd 1).real (insideEvent W (s n) 0 e.val.1) by simp [cutMass, tsum_fintype], cutMass, tsum_fintype]
  apply tendsto_finsetSum
  intro e _
  let E (p : ℝ) := insideEvent W p 0 e.val.1
  have hmono : Monotone E := fun _ _ hab _ ⟨h0, hx, hr⟩ => ⟨h0, hx,
    hr.mono (fun _ _ he => ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.trans hab⟩) _ _⟩
  have hinter : (⋂ n, E (s n)) = E a := by
    apply Subset.antisymm _ (subset_iInter fun n => hmono (hle n))
    intro ω hω
    have hstable (u v : Sites) : ∀ᶠ n in atTop, spreadOpened ω (s n) u v → spreadOpened ω a u v := by
      by_cases hw : MSF.Highdim.spreadWeight ω u v ≤ a
      · exact Eventually.of_forall fun _ h => ⟨h.1, hw⟩
      · exact (hs.eventually (Iio_mem_nhds (lt_of_not_ge hw))).mono fun _ hn h => (h.2.not_gt (mem_Iio.mp hn)).elim
    obtain ⟨n, hn⟩ := (eventually_all_finite W.finite_toSet |>.mpr fun u _ =>
      eventually_all_finite W.finite_toSet |>.mpr fun v _ => hstable u v).exists
    obtain ⟨h0, hx, hr⟩ := mem_iInter.mp hω n
    exact ⟨h0, hx, hr.mono (fun u v he => ⟨he.1, he.2.1, hn u he.1 v he.2.1 he.2.2⟩) _ _⟩
  have ht := tendsto_measure_iInter_atTop (μ := spreadLaw dd 1)
    (fun n => (insideEvent_measurable W (s n) 0 e.val.1).nullMeasurableSet)
    (fun _ _ hab => hmono (hanti hab)) ⟨0, measure_ne_top _ _⟩
  rw [hinter] at ht
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht

private theorem nonpercolating_summable_le_pc {p : ℝ} (hp : p ∈ Icc 0 1) (hτ : Summable (tau p)) : p ≤ pc := by
  let t : unitInterval := ⟨p, hp⟩
  change t ≤ spreadPc dd 1
  unfold spreadPc
  apply le_sInf
  intro a ha
  by_contra! h
  have hτ' := hτ.of_nonneg_of_le (tau_nonneg (a : ℝ)) (tau_param_mono (show (a : ℝ) ≤ p from h.le))
  have hz : (spreadLaw dd 1) {ω | (spreadCluster ω (a : ℝ) (0 : Sites)).Infinite} = 0 := by
    have hfin : ∀ᵐ ω ∂spreadLaw dd 1, ¬ (spreadCluster ω (a : ℝ) (0 : Sites)).Infinite :=
      (cluster_finite_ae hτ').mono fun _ hω => (hω 0).not_infinite
    simpa only [not_not] using ae_iff.mp hfin
  exact ha.ne' hz

private theorem critical_tau_not_summable : ¬ Summable (tau pc) := by
  intro hτ
  have hpc₁ : pc < 1 := by
    by_contra! h
    have hpc : pc = 1 := le_antisymm (spreadPc dd 1).property.2 h
    rw [hpc] at hτ
    have hinf : Infinite Sites := Infinite.of_injective (fun n : ℤ => (Pi.single (0 : Fin dd) n : Sites))
      (fun _ _ h => by simpa using congrFun h (0 : Fin dd))
    rw [show tau 1 = fun _ => 1 from funext tau_one, summable_const_iff] at hτ
    exact one_ne_zero hτ
  obtain ⟨r, _, _, hcut⟩ := exists_small_cube (spreadPc dd 1).property hτ
  rw [escapeFlux_eq_cutMass] at hcut
  let s (n : ℕ) := pc + (1 - pc) * (1 / 2 : ℝ) ^ n
  have hgt (n : ℕ) : pc < s n := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hpc₁) (by positivity))
  have hanti : Antitone s := fun _ _ hab => add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab) (sub_nonneg.mpr hpc₁.le))
  have ht : Tendsto s atTop (𝓝 pc) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (show |(1 / 2 : ℝ)| < 1 by norm_num)
    simpa only [s, mul_zero, add_zero] using (hh.const_mul (1 - pc)).const_add pc
  have hlim := ht.mul (cutMass_tendsto_from_above (cube r) ht hanti fun n => (hgt n).le)
  obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds (hcut.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)))).exists
  have hs : s n ∈ Icc 0 1 := ⟨(spreadPc dd 1).property.1.trans (hgt n).le,
    (hanti (Nat.zero_le n)).trans (by simp [s])⟩
  have h0 : (0 : Sites) ∈ cube r := mem_cube.mpr (by simp [WP2.rad])
  exact (hgt n).not_ge (nonpercolating_summable_le_pc hs (summable_of_small_cut h0 hs hn))

private theorem exists_chi_eq {t : ℝ} (ht : chi pTwo ≤ t) : ∃ p ∈ Ico pTwo pc, chi p = t := by
  have hpc := claim05_proved.2.2
  have hunbounded : ∃ n, t ≤ chi (approachCritical pTwo n) := by
    by_contra! hb
    apply critical_tau_not_summable
    refine summable_of_sum_le (tau_nonneg pc) (c := t) fun s => ?_
    have hτ (x : Sites) := tau_tendsto_critical (approachCritical_mono hpc.le)
      (fun n => (approachCritical_mem hpc n).2.le) (approachCritical_tendsto pTwo) x
    refine le_of_tendsto (tendsto_finsetSum s fun x _ => hτ x) (Eventually.of_forall fun n => ?_)
    have hs := subcritical_tau_summable (summability_subcritical (approachCritical_mem hpc n))
    exact (hs.sum_le_tsum s (fun x _ => tau_nonneg _ x)).trans (hb n).le
  obtain ⟨n, hn⟩ := hunbounded
  let b := approachCritical pTwo n
  have hb : b ∈ Ico pTwo pc := approachCritical_mem hpc n
  have hcont : ContinuousOn chi (Icc pTwo b) := fun q hq =>
    (chi_differentiable ⟨hq.1, hq.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt
  obtain ⟨p, hp, he⟩ := (intermediate_value_Icc hb.1 hcont) (show t ∈ Icc (chi pTwo) (chi b) from ⟨ht, hn⟩)
  exact ⟨p, ⟨hp.1, hp.2.trans_lt hb.2⟩, he⟩

/-- [PROVED] At susceptibility `sqrt R` some cube of radius at most `42 * chi p` has
flux at most one half. Iterating first exit gives the bound at every site outside radius `R`. -/
theorem summability_subcritical_shell : ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧ ∀ R ≥ R₀,
    ∃ p ∈ Ico pTwo pc, ∃ r : ℕ, chi p = Real.sqrt R ∧ 1 ≤ r ∧ (r : ℝ) ≤ C * chi p ∧
      escapeFlux p r ≤ 1 / 2 ∧
      ∀ x : Sites, R ≤ (rad x : ℝ) → tau p x ≤ 2 * (1 / 2 : ℝ) ^ ⌊R / (r + 1)⌋₊ := by
  have hχ := chi_ge_one ⟨le_rfl, claim05_proved.2.2⟩
  refine ⟨42, chi pTwo ^ 2, by norm_num, one_le_pow₀ hχ, ?_⟩
  intro R hR
  have hR₀ : 0 ≤ R := (sq_nonneg _).trans hR
  obtain ⟨p, hp, hχp⟩ := exists_chi_eq ((Real.le_sqrt (zero_le_one.trans hχ) hR₀).mpr hR)
  have hp' := summability_subcritical hp
  have hpi : p ∈ Icc 0 1 := ⟨hp'.1.le, hp'.2.le.trans (spreadPc dd 1).property.2⟩
  obtain ⟨r, hr, hrad, hflux⟩ := exists_small_cube hpi (subcritical_tau_summable hp')
  refine ⟨p, hp, r, hχp, hr, hrad, hflux, fun x hx => ?_⟩
  have hr₀ : 0 < (r : ℝ) + 1 := by positivity
  have hn := (Nat.floor_le (div_nonneg hR₀ hr₀.le) : ((⌊R / ((r : ℝ) + 1)⌋₊ : ℕ) : ℝ) ≤ _)
  have hb := ((le_div_iff₀ hr₀).mp hn).trans hx
  have hn' : ⌊R / ((r : ℝ) + 1)⌋₊ * (r + 1) ≤ rad x := by exact_mod_cast hb
  exact (cube_decay hpi hflux _ _ hn').trans (le_mul_of_one_le_left (by positivity) (by norm_num))

private theorem rad_sq_le_normsq (x : Sites) : (rad x : ℝ) ^ 2 ≤ normsq x := by
  have hnorm : ‖x‖ ≤ Real.sqrt (normsq x) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Int.norm_eq_abs, Real.le_sqrt (abs_nonneg _) (normsq_nonneg _), sq_abs]
    exact coord_sq_le_normsq x i
  rw [← rad_eq_norm] at hnorm
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hnorm 2
  rwa [Real.sq_sqrt (normsq_nonneg _)] at h

private def shellSites (R : ℝ) : Finset Sites := (cube ⌊2 * R⌋₊).filter (· ∈ shell R)

private theorem mem_shellSites {R : ℝ} (hR : 0 ≤ R) {x : Sites} : x ∈ shellSites R ↔ x ∈ shell R := by
  rw [shellSites, Finset.mem_filter, mem_cube, Nat.le_floor_iff (by positivity), and_iff_right_iff_imp]
  exact fun h => h.2.le

private theorem shellSites_card {R : ℝ} (hR : 1 ≤ R) : ((shellSites R).card : ℝ) ≤ (5 * R) ^ 10 := by
  have hf := Nat.floor_le (show 0 ≤ 2 * R by linarith)
  have hc : ((shellSites R).card : ℝ) ≤ (↑(cube ⌊2 * R⌋₊).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_filter_le _ _)
  rw [boxSites_card] at hc
  push_cast at hc
  exact hc.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hf, hR]) 10)

private theorem shell_square_sum {R : ℝ} (hR : 0 ≤ R) (f : Sites → ℝ) :
    latticeL2Norm ((shell R).indicator f) = Real.sqrt (∑ x ∈ shellSites R, f x ^ 2) := by
  unfold latticeL2Norm
  rw [tsum_eq_sum (s := shellSites R)]
  · congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [indicator_of_mem ((mem_shellSites hR).mp hx)]
  · intro x hx
    rw [indicator_of_notMem (fun hm => hx ((mem_shellSites hR).mpr hm)), zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem shell_l2_of_uniform {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) (f : Sites → ℝ)
    (hf : ∀ x ∈ shell R, 0 ≤ f x ∧ f x ≤ M) :
    Real.sqrt (∑ x ∈ shellSites R, f x ^ 2) ≤ (5 * R) ^ 5 * M := by
  have hR₀ := zero_le_one.trans hR
  apply (Real.sqrt_le_left (by positivity)).mpr
  calc
    _ ≤ ∑ _x ∈ shellSites R, M ^ 2 := Finset.sum_le_sum fun x hx =>
      let h := hf x ((mem_shellSites hR₀).mp hx)
      pow_le_pow_left₀ h.1 h.2 2
    _ = ((shellSites R).card : ℝ) * M ^ 2 := by simp
    _ ≤ (5 * R) ^ 10 * M ^ 2 := mul_le_mul_of_nonneg_right (shellSites_card hR) (sq_nonneg _)
    _ = _ := by ring

private theorem finite_l2_add_le (s : Finset Sites) (f g : Sites → ℝ) :
    Real.sqrt (∑ x ∈ s, (f x + g x) ^ 2) ≤
      Real.sqrt (∑ x ∈ s, f x ^ 2) + Real.sqrt (∑ x ∈ s, g x ^ 2) := by
  apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
  have h := Real.sum_mul_le_sqrt_mul_sqrt s f g
  have hF := Real.sq_sqrt (Finset.sum_nonneg fun x (_ : x ∈ s) => sq_nonneg (f x))
  have hG := Real.sq_sqrt (Finset.sum_nonneg fun x (_ : x ∈ s) => sq_nonneg (g x))
  have he : (∑ x ∈ s, (f x + g x) ^ 2) =
      (∑ x ∈ s, f x ^ 2) + 2 * (∑ x ∈ s, f x * g x) + (∑ x ∈ s, g x ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [he]
  nlinarith only [h, hF, hG]

private theorem cube_decay_polynomial {C : ℝ} (hC : 0 < C) : ∃ A : ℝ, 0 < A ∧
    ∀ R : ℝ, 1 ≤ R → ∀ r : ℕ, (r : ℝ) ≤ C * Real.sqrt R →
      2 * (1 / 2 : ℝ) ^ ⌊R / (r + 1)⌋₊ ≤ A * R ^ (-(8 : ℝ)) := by
  let a := Real.log 2 / (C + 1)
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) (by linarith)
  let A := 4 * (Nat.factorial 16 : ℝ) / a ^ 16
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro R hR r hr
  let S := Real.sqrt R
  let t := R / ((r : ℝ) + 1)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hS : 0 < S := Real.sqrt_pos.mpr hR₀
  have hSsq : S ^ 2 = R := Real.sq_sqrt hR₀.le
  have hS₁ : 1 ≤ S := Real.one_le_sqrt.mpr hR
  have hr₀ : 0 < (r : ℝ) + 1 := by positivity
  have ht : S / (C + 1) ≤ t := by
    calc
      _ = R / ((C + 1) * S) := by rw [← hSsq]; field_simp [hS.ne', show C + 1 ≠ 0 by linarith]
      _ ≤ _ := div_le_div_of_nonneg_left hR₀.le hr₀ (by linarith only [hr, hS₁])
  have hf : t - 1 ≤ (⌊t⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one t]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (1 / 2 : ℝ) ^ ⌊t⌋₊ ≤ 2 * Real.exp (-a * S) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      show Real.log (1 / 2) = -Real.log 2 by simp [one_div, Real.log_inv]]
    calc
      _ ≤ Real.exp (Real.log 2 - a * S) := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_left (ht.trans (show t ≤ (⌊t⌋₊ : ℝ) + 1 by linarith)) hlog.le
        have he : Real.log 2 * (S / (C + 1)) = a * S := by dsimp [a]; ring
        rw [he] at hmul
        linarith only [hmul]
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), neg_mul]
  have hpoly := Real.pow_div_factorial_le_exp (a * S) (mul_nonneg ha.le hS.le) 16
  have hS16 : S ^ 16 = R ^ 8 := by rw [show S ^ 16 = (S ^ 2) ^ 8 by ring, hSsq]
  rw [mul_pow, hS16] at hpoly
  calc
    _ ≤ 4 * Real.exp (-a * S) := by linarith only [hpow]
    _ ≤ A * R ^ (-(8 : ℝ)) := by
      rw [neg_mul, Real.exp_neg, Real.rpow_neg hR₀.le, Real.rpow_ofNat]
      have h := inv_anti₀ (show 0 < a ^ 16 * R ^ 8 / (Nat.factorial 16 : ℝ) by positivity) hpoly
      refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
      dsimp only [A]
      rw [inv_div, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring

/-- [PROVED] The weighted increment and the subcritical decay bound give the critical
dyadic shell estimate with exponent `-9/4`. -/
theorem summability_l2_shell {B : ℝ} (hB : 0 ≤ B)
    (hdiff : ∀ p ∈ Ico pTwo pc,
      Summable (fun x => (normsq x * (tau pc x - tau p x)) ^ 2) ∧
      latticeL2Norm (fun x => normsq x * (tau pc x - tau p x)) ≤ B * chi p ^ (-1 / 2 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ≥ 1, latticeL2Norm ((shell R).indicator (tau pc)) ≤ C * R ^ (-9 / 4 : ℝ) := by
  obtain ⟨K, R₀, hK, hR₀, hsub⟩ := summability_subcritical_shell
  obtain ⟨A, hA, hpoly⟩ := cube_decay_polynomial hK
  let C₀ := (5 * R₀) ^ 5 * R₀ ^ (9 / 4 : ℝ)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀ + 5 ^ 5 * A + B, by positivity, ?_⟩
  intro R hR
  have hR₀' : 0 < R := zero_lt_one.trans_le hR
  rw [shell_square_sum hR₀'.le]
  by_cases hlarge : R₀ ≤ R
  · obtain ⟨p, hp, r, hχ, _, hr, _, hdecay⟩ := hsub R hlarge
    let f := tau p
    let g (x : Sites) := tau pc x - tau p x
    let w (x : Sites) := normsq x * g x
    have hg₀ (x : Sites) : 0 ≤ g x := sub_nonneg.mpr (tau_param_mono hp.2.le x)
    have hf : Real.sqrt (∑ x ∈ shellSites R, f x ^ 2) ≤ (5 ^ 5 * A) * R ^ (-9 / 4 : ℝ) := by
      refine (shell_l2_of_uniform hR (show 0 ≤ A * R ^ (-(8 : ℝ)) by positivity) f (fun x hx =>
        ⟨tau_nonneg p x, (hdecay x hx.1).trans (hpoly R hR r (hχ ▸ hr))⟩)).trans ?_
      calc
        _ = (5 ^ 5 * A) * R ^ (-(3 : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast R 5, Nat.cast_ofNat]
          calc
            _ = (5 ^ 5 * A) * (R ^ (5 : ℝ) * R ^ (-(8 : ℝ))) := by ring
            _ = _ := by rw [← Real.rpow_add hR₀']; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by norm_num)) (by positivity)
    have hg : Real.sqrt (∑ x ∈ shellSites R, g x ^ 2) ≤ B * R ^ (-9 / 4 : ℝ) := by
      have hscaled (x : Sites) (hx : x ∈ shellSites R) : g x ≤ (R ^ 2)⁻¹ * w x := by
        have hrx := ((mem_shellSites hR₀'.le).mp hx).1
        have hl := (pow_le_pow_left₀ hR₀'.le hrx 2).trans (rad_sq_le_normsq x)
        rw [mul_comm, ← div_eq_mul_inv]
        exact (le_div_iff₀ (pow_pos hR₀' 2)).mpr (by
          dsimp only [w]; rw [mul_comm (g x)]; exact mul_le_mul_of_nonneg_right hl (hg₀ x))
      have hdiffp := hdiff p hp
      calc
        _ ≤ Real.sqrt (∑ x ∈ shellSites R, ((R ^ 2)⁻¹ * w x) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun x hx => pow_le_pow_left₀ (hg₀ x) (hscaled x hx) 2)
        _ = (R ^ 2)⁻¹ * Real.sqrt (∑ x ∈ shellSites R, w x ^ 2) := by
          simp_rw [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ (R ^ 2)⁻¹)]
        _ ≤ (R ^ 2)⁻¹ * (B * chi p ^ (-1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt (hdiffp.1.sum_le_tsum _ (fun x _ => sq_nonneg (w x)))).trans hdiffp.2) (by positivity)
        _ = _ := by
          rw [hχ, Real.sqrt_eq_rpow, ← Real.rpow_mul hR₀'.le, ← Real.rpow_natCast R 2,
            Nat.cast_ofNat, ← Real.rpow_neg hR₀'.le]
          calc
            _ = B * (R ^ (-(2 : ℝ)) * R ^ (1 / 2 * (-1 / 2) : ℝ)) := by ring
            _ = _ := by rw [← Real.rpow_add hR₀']; norm_num
    have hfg (x : Sites) : tau pc x = f x + g x := by dsimp [f, g]; ring
    simp_rw [hfg]
    calc
      _ ≤ Real.sqrt (∑ x ∈ shellSites R, f x ^ 2) + Real.sqrt (∑ x ∈ shellSites R, g x ^ 2) :=
        finite_l2_add_le _ f g
      _ ≤ _ := by nlinarith only [hf, hg, mul_nonneg hC₀.le (Real.rpow_nonneg hR₀'.le (-9 / 4))]
  · have hsmall : R ≤ R₀ := (lt_of_not_ge hlarge).le
    have ht (x : Sites) : tau pc x ≤ 1 := measureReal_le_one
    calc
      _ ≤ (5 * R) ^ 5 * 1 := shell_l2_of_uniform hR zero_le_one _ (fun x _ => ⟨tau_nonneg pc x, ht x⟩)
      _ ≤ (5 * R₀) ^ 5 := by rw [mul_one]; exact pow_le_pow_left₀ (by positivity) (by linarith) 5
      _ ≤ C₀ * R ^ (-9 / 4 : ℝ) := by
        have hpow := Real.rpow_le_rpow hR₀'.le hsmall (by norm_num : (0 : ℝ) ≤ 9 / 4)
        rw [show (-9 / 4 : ℝ) = -(9 / 4) by ring, Real.rpow_neg hR₀'.le, ← div_eq_mul_inv]
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hR₀' _)).mpr (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 ^ 5) hA.le, hB]) (by positivity)

private def gaussianCoordinate (R : ℝ) (n : ℤ) : ℝ := Real.exp (-(n : ℝ) ^ 2 / (2 * R ^ 2))

private def latticeGaussian (R : ℝ) (x : Sites) : ℝ := Real.exp (-normsq x / (2 * R ^ 2))

private theorem gaussianCoordinate_nonneg (R : ℝ) (n : ℤ) : 0 ≤ gaussianCoordinate R n := (Real.exp_pos _).le

private theorem latticeGaussian_nonneg (R : ℝ) (x : Sites) : 0 ≤ latticeGaussian R x := (Real.exp_pos _).le

private def periodizedGaussian (R t : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-(R ^ 2 / 2) * (2 * Real.pi * n - t) ^ 2)

private theorem cast_natAbs_eq_abs (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := calc
  _ = ((n.natAbs : ℤ) : ℝ) := (Int.cast_natCast n.natAbs).symm
  _ = _ := by rw [Int.natCast_natAbs, Int.cast_abs]

private theorem summable_integer_gaussian {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hρ : Real.exp (-a) ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)⟩
  have hgeom : Summable (fun n : ℤ => Real.exp (-a) ^ n.natAbs) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    simpa using And.intro (summable_geometric_of_lt_one hρ.1.le hρ.2)
      (summable_geometric_of_lt_one hρ.1.le hρ.2)
  refine hgeom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hsq : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [← sq_abs, ← cast_natAbs_eq_abs]
    cases n.natAbs with
    | zero => norm_num
    | succ k => push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) k]
  nlinarith only [mul_le_mul_of_nonneg_left hsq ha.le]

private theorem gaussian_coordinate_summable {R : ℝ} (hR : 0 < R) : Summable (gaussianCoordinate R) := by
  convert summable_integer_gaussian (a := (2 * R ^ 2)⁻¹) (by positivity) using 1
  funext n
  unfold gaussianCoordinate
  congr 1
  ring

private theorem lattice_product_tsum (d : ℕ) (f : Fin d → ℤ → ℂ)
    (hf : ∀ i, Summable (fun n => ‖f i n‖)) :
    Summable (fun x : Site d => ‖∏ i, f i (x i)‖) ∧
      (∑' x : Site d, ∏ i, f i (x i)) = ∏ i, ∑' n, f i n := by
  induction d with
  | zero =>
    let _ : Subsingleton (Site 0) := ⟨fun _ _ => funext fun i => i.elim0⟩
    let _ : Fintype (Site 0) := Fintype.ofSubsingleton (0 : Site 0)
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact tsum_eq_single 0 (fun x hx => (hx (Subsingleton.elim x 0)).elim)
  | succ d ih =>
    let e := (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).symm
    obtain ⟨hs, he⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    have hsplit (x : Site (d + 1)) : (∏ i, f i (x i)) = f 0 (e x).1 * (∏ i, f i.succ ((e x).2 i)) := by
      rw [Fin.prod_univ_succ]
      rfl
    refine ⟨((summable_mul_of_summable_norm (hf 0) hs).norm.comp_injective e.injective).congr ?_, ?_⟩
    · intro x
      rw [hsplit]
      rfl
    · simp_rw [hsplit, e.tsum_eq (fun z => f 0 z.1 * (∏ i, f i.succ (z.2 i))),
        ← tsum_mul_tsum_of_summable_norm (hf 0) hs, he, Fin.prod_univ_succ]

private theorem gaussian_eq_prod (R : ℝ) (x : Sites) : latticeGaussian R x = ∏ i, gaussianCoordinate R (x i) := by
  simp only [latticeGaussian, gaussianCoordinate, ← Real.exp_sum, ← Finset.sum_div,
    ← Finset.sum_neg_distrib, normsq]

private theorem latticeGaussian_summable {R : ℝ} (hR : 0 < R) : Summable (latticeGaussian R) := by
  obtain ⟨h, _⟩ := lattice_product_tsum dd (fun _ n => (gaussianCoordinate R n : ℂ)) (fun _ => by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (gaussianCoordinate_nonneg _ _)] using
      gaussian_coordinate_summable hR)
  simpa only [← Complex.ofReal_prod, ← gaussian_eq_prod, Complex.norm_real,
    Real.norm_of_nonneg (latticeGaussian_nonneg _ _)] using h

private theorem gaussianCoordinate_fourier {R : ℝ} (hR : 0 < R) (t : ℝ) :
    (∑' n : ℤ, (gaussianCoordinate R n : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (n : ℂ))) =
      ((Real.sqrt (2 * Real.pi) * R * periodizedGaussian R t : ℝ) : ℂ) := by
  let a : ℝ := 1 / (2 * Real.pi * R ^ 2)
  let b : ℂ := Complex.I * (t : ℂ) / (2 * (Real.pi : ℂ))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : 0 < ((a : ℝ) : ℂ).re := by simpa only [Complex.ofReal_re] using ha
  have hpoisson := Complex.tsum_exp_neg_quadratic ha' b
  have hleft (n : ℤ) : Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * b * (n : ℂ)) =
      (gaussianCoordinate R n : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) := by
    rw [gaussianCoordinate, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp only [a, b]
    push_cast
    field_simp [Real.pi_ne_zero, hR.ne']
  have hb : Complex.I * b = -(t : ℂ) / (2 * (Real.pi : ℂ)) := by
    calc
      _ = (Complex.I * Complex.I) * (t : ℂ) / (2 * (Real.pi : ℂ)) := by dsimp only [b]; ring
      _ = _ := by rw [← pow_two, Complex.I_sq, neg_one_mul]
  have hright (n : ℤ) : Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2) =
      ((Real.exp (-(R ^ 2 / 2) * (2 * Real.pi * n - t) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, hb]
    congr 1
    dsimp only [a]
    push_cast
    field_simp [Real.pi_ne_zero, hR.ne']
    ring
  have hscale : 1 / a ^ (1 / 2 : ℝ) = Real.sqrt (2 * Real.pi) * R := by
    rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, show a⁻¹ = (2 * Real.pi) * R ^ 2 by simp [a],
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hR.le]
  have hpower : ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (a : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Complex.ofReal_cpow ha.le]
    push_cast
    rfl
  have hpref : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) * R : ℝ) : ℂ) := calc
    _ = ((1 / a ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div (1 : ℝ) (a ^ (1 / 2 : ℝ)), Complex.ofReal_one, hpower]
    _ = _ := congrArg Complex.ofReal hscale
  simp only [hleft, hright, hpref, ← Complex.ofReal_tsum, ← Complex.ofReal_mul] at hpoisson
  exact hpoisson

private theorem fourier_latticeGaussian {R : ℝ} (hR : 0 < R) (k : Frequency) :
    fourier (fun x => (latticeGaussian R x : ℂ)) k =
      ((∏ i, Real.sqrt (2 * Real.pi) * R * periodizedGaussian R (k i) : ℝ) : ℂ) := by
  let f (i : Fin dd) (n : ℤ) := (gaussianCoordinate R n : ℂ) * Complex.exp (Complex.I * (k i : ℂ) * (n : ℂ))
  have hnorm (i : Fin dd) (n : ℤ) : ‖f i n‖ = gaussianCoordinate R n := by
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussianCoordinate_nonneg R n), Complex.norm_exp]
    simp [Complex.mul_re]
  have hs (i : Fin dd) : Summable (fun n => ‖f i n‖) := by simpa only [hnorm] using gaussian_coordinate_summable hR
  unfold fourier
  calc
    _ = ∑' x : Sites, ∏ i, f i (x i) := by
      apply tsum_congr
      intro x
      simp only [f, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← gaussian_eq_prod,
        ← Complex.exp_sum, character, phase, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_intCast, Finset.mul_sum, mul_assoc]
    _ = ∏ i, ∑' n, f i n := (lattice_product_tsum dd f hs).2
    _ = _ := by simp only [f, gaussianCoordinate_fourier hR, Complex.ofReal_prod]

private theorem periodizedGaussian_nonneg (R t : ℝ) : 0 ≤ periodizedGaussian R t :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

private theorem periodizedGaussian_le {R t : ℝ} (hR : 1 ≤ R) (ht : |t| ≤ Real.pi) :
    periodizedGaussian R t ≤ (∑' n : ℤ, Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ 2)) *
      Real.exp (-(R ^ 2 / 4) * t ^ 2) := by
  let M (n : ℤ) := Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ 2) * Real.exp (-(R ^ 2 / 4) * t ^ 2)
  have hM : Summable M := (summable_integer_gaussian (by norm_num : (0 : ℝ) < 1 / 4)).mul_right _
  have hle (n : ℤ) : Real.exp (-(R ^ 2 / 2) * (2 * Real.pi * n - t) ^ 2) ≤ M n := by
    have hbounds : |t| ≤ |2 * Real.pi * n - t| ∧ |(n : ℝ)| ≤ |2 * Real.pi * n - t| := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn₁ : 1 ≤ |(n : ℝ)| := by
          rw [← cast_natAbs_eq_abs]
          exact_mod_cast Int.natAbs_pos.mpr hn
        have hπ := Real.pi_pos
        have hnπ : Real.pi ≤ Real.pi * |(n : ℝ)| := le_mul_of_one_le_right hπ.le hn₁
        have hsum := abs_add_le (2 * Real.pi * n - t) t
        rw [sub_add_cancel, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at hsum
        have hbound : Real.pi * |(n : ℝ)| ≤ |2 * Real.pi * n - t| := by linarith only [hsum, ht, hnπ]
        exact ⟨ht.trans (hnπ.trans hbound), (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans hbound⟩
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hbounds.1 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hbounds.2 2
    simp only [sq_abs] at h₁ h₂
    have hR₂ : 1 ≤ R ^ 2 := one_le_pow₀ hR
    dsimp only [M]
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg R), mul_le_mul_of_nonneg_left h₂ (sq_nonneg R),
      mul_le_mul_of_nonneg_right hR₂ (sq_nonneg (n : ℝ))]
  exact (((hM.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle).tsum_le_tsum hle hM)).trans_eq (tsum_mul_right)

private theorem gaussian_fourier_nonneg {R : ℝ} (hR : 0 < R) (k : Frequency) :
    0 ≤ fourierReal (latticeGaussian R) k := by
  rw [fourierReal, fourier_latticeGaussian hR, Complex.ofReal_re]
  exact Finset.prod_nonneg fun i _ => mul_nonneg (by positivity) (periodizedGaussian_nonneg R (k i))

private theorem gaussian_fourier_envelope : ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 1, ∀ k ∈ torusBox,
    fourierReal (latticeGaussian R) k ≤ (K * R) ^ 10 * Real.exp (-(R ^ 2 / 4) * ‖k‖ ^ 2) := by
  let S := ∑' n : ℤ, Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ 2)
  have hS : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  let K := Real.sqrt (2 * Real.pi) * (1 + S)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro R hR k hk
  have hR' := zero_lt_one.trans_le hR
  rw [fourierReal, fourier_latticeGaussian hR', Complex.ofReal_re]
  calc
    _ ≤ ∏ i, (K * R) * Real.exp (-(R ^ 2 / 4) * k i ^ 2) := by
      apply Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (periodizedGaussian_nonneg R (k i)))
      intro i _
      have h := periodizedGaussian_le hR (abs_le.mpr ⟨hk.1 i, hk.2 i⟩)
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        _ ≤ (Real.sqrt (2 * Real.pi) * R) * (1 + S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by dsimp only [K]; ring
    _ = (K * R) ^ 10 * Real.exp (-(R ^ 2 / 4) * ∑ i, k i ^ 2) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        dd, ← Real.exp_sum, ← Finset.mul_sum, mul_pow]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      exact mul_le_mul_of_nonpos_left (frequency_sq_le_sum k) (neg_nonpos.mpr (by positivity))

private def gaussianProfile (k : Frequency) : ℝ := (‖k‖ ^ 2)⁻¹ * Real.exp (-‖k‖ ^ 2 / 4)

private theorem gaussianProfile_nonneg (k : Frequency) : 0 ≤ gaussianProfile k := by
  unfold gaussianProfile
  positivity

private theorem gaussianProfile_integrable : Integrable gaussianProfile := by
  change Integrable (fun k : Frequency => (‖k‖ ^ 2)⁻¹ * Real.exp (-‖k‖ ^ 2 / 4))
  rw [integrable_fun_norm_addHaar volume (f := fun t : ℝ => (t ^ 2)⁻¹ * Real.exp (-t ^ 2 / 4)), frequency_finrank]
  refine (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := 7) (by norm_num)).congr_fun
    ?_ measurableSet_Ioi
  intro t ht
  have ht' := mem_Ioi.mp ht
  have hexp : -(1 / 4 : ℝ) * t ^ 2 = -t ^ 2 / 4 := by ring
  simp only [smul_eq_mul, ← mul_assoc]
  rw [hexp, ← Real.rpow_natCast t 9, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht'.le, ← Real.rpow_add ht']
  norm_num

private theorem gaussian_pairing {p R : ℝ} (hp : p ∈ Ico pTwo pc) (hR : 0 < R) :
    let F (k : Frequency) := fourierReal (tau p) k * fourierReal (latticeGaussian R) k
    Integrable F torusMeasure ∧ torusIntegral F = ∑' x : Sites, tau p x * latticeGaussian R x := by
  intro F
  have hτ := subcritical_tau_summable (summability_subcritical hp)
  have hg := latticeGaussian_summable hR
  let w := conv (tau p) (latticeGaussian R)
  have hg₀ (x : Sites) : 0 ≤ latticeGaussian R x := (Real.exp_pos _).le
  have hw₀ (x : Sites) : 0 ≤ w x := tsum_nonneg fun y => mul_nonneg (tau_nonneg _ _) (hg₀ _)
  have hw := summable_conv hτ hg (tau_nonneg p) hg₀
  have hw' : Summable (fun x : Sites => ‖(w x : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (hw₀ _)] using hw
  have hF (k : Frequency) : fourier (fun x => (w x : ℂ)) k = (F k : ℂ) := by
    rw [fourierConvolution _ _ (by simpa only [abs_of_nonneg (tau_nonneg p _)] using hτ)
      (by simpa only [abs_of_nonneg (hg₀ _)] using hg), fourier_of_even (tau_even p), fourier_latticeGaussian hR]
    simp only [F, fourierReal, fourier_latticeGaussian hR, Complex.ofReal_re, Complex.ofReal_mul]
  have hFn (k : Frequency) : 0 ≤ F k := mul_nonneg (tau_fourier_nonneg hτ k) (gaussian_fourier_nonneg hR k)
  have hint := (fourier_integrable hw').norm
  simp only [hF, Complex.norm_real, Real.norm_of_nonneg (hFn _)] at hint
  refine ⟨hint, ?_⟩
  have hcoeff := fourier_coefficient_zero hw'
  simp only [hF, torusIntegral, integral_complex_ofReal, Complex.ofReal_inj] at hcoeff
  exact hcoeff.trans (tsum_congr fun x => by simp only [zero_sub, tau_even])

private theorem gaussian_box_subcritical {L : ℝ} (hL : 0 ≤ L)
    (hIR : ∀ p ∈ Ico pTwo pc, InfraredBound p L) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Ico pTwo pc, ∀ R ≥ 1,
      ∑ x ∈ cube ⌊R⌋₊, tau p x ≤ C * R ^ 2 := by
  obtain ⟨K, hK, hKg⟩ := gaussian_fourier_envelope
  let D := L * K ^ 10 * (5 * Real.pi ^ 2)
  let I := ∫ k, gaussianProfile k
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hI : 0 ≤ I := integral_nonneg gaussianProfile_nonneg
  refine ⟨1 + Real.exp 5 * (D * I), by positivity, ?_⟩
  intro p hp R hR
  have hR': 0 < R := zero_lt_one.trans_le hR
  let F (k : Frequency) := fourierReal (tau p) k * fourierReal (latticeGaussian R) k
  obtain ⟨hF, hpair⟩ := gaussian_pairing hp hR'
  let M (k : Frequency) := (D * R ^ 12) * gaussianProfile (R • k)
  have hM : Integrable M := (gaussianProfile_integrable.comp_smul hR'.ne').const_mul _
  have hM₀ (k : Frequency) : 0 ≤ M k := mul_nonneg (by positivity) (gaussianProfile_nonneg _)
  have hFK : torusIntegral F ≤ (D * I) * R ^ 2 := calc
    _ ≤ ∫ k, M k ∂torusMeasure := by
      apply integral_mono_ae hF (hM.mono_measure torusMeasure_le_volume)
      filter_upwards [ae_mem_torus_punctured] with k ⟨hk, hk0⟩
      have hg := gaussian_fourier_nonneg hR' k
      have hIR' := hIR p hp k hk hk0
      have hm : 0 ≤ L * greenSymbol k := mul_nonneg hL (inv_nonneg.mpr (sub_nonneg.mpr (stepSymbol_le_one k)))
      have h1 := (mul_le_mul hIR' (hKg R hR k hk) hg hm)
      have h2 := mul_le_mul_of_nonneg_left (green_le_inv_norm_sq hk hk0) hL
      refine h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_)
      dsimp only [M, D, gaussianProfile]
      simp only [norm_smul, Real.norm_of_nonneg hR'.le, mul_pow, mul_inv]
      have hexp : -(R ^ 2 / 4) * ‖k‖ ^ 2 = -(R ^ 2 * ‖k‖ ^ 2) / 4 := by ring
      rw [hexp]
      field_simp [hR'.ne']
    _ ≤ ∫ k, M k := integral_mono_measure torusMeasure_le_volume (Eventually.of_forall hM₀) hM
    _ = _ := by
      rw [show (∫ k, M k) = (D * R ^ 12) * ∫ k, gaussianProfile (R • k) from integral_const_mul _ _,
        Measure.integral_comp_smul_of_nonneg volume gaussianProfile R (hR := hR'.le), frequency_finrank, smul_eq_mul]
      change (D * R ^ 12) * ((R ^ 10)⁻¹ * I) = _
      field_simp [hR'.ne']
  have htest (x : Sites) (hx : x ∈ cube ⌊R⌋₊) : Real.exp (-5) ≤ latticeGaussian R x := by
    have hcoord (i : Fin dd) : |(x i : ℝ)| ≤ R := by
      have hh := (rad_le_iff x _).mp (mem_cube.mp hx) i
      have hh' : ((x i).natAbs : ℝ) ≤ R := (Nat.cast_le.mpr hh).trans (Nat.floor_le hR'.le)
      rwa [cast_natAbs_eq_abs] at hh'
    have hsq : normsq x ≤ 10 * R ^ 2 := calc
      _ ≤ ∑ _i : Fin dd, R ^ 2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = _ := by simp [dd]
    apply Real.exp_le_exp.mpr
    change (-5 : ℝ) ≤ -normsq x / (2 * R ^ 2)
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hsq])
  have hsum : Summable (fun x => tau p x * latticeGaussian R x) := by
    apply (latticeGaussian_summable hR').of_nonneg_of_le
    · exact fun x => mul_nonneg (tau_nonneg _ _) (Real.exp_pos _).le
    · exact fun x => mul_le_of_le_one_left (Real.exp_pos _).le measureReal_le_one
  have htestsum : Real.exp (-5) * (∑ x ∈ cube ⌊R⌋₊, tau p x) ≤ (D * I) * R ^ 2 := calc
    _ = ∑ x ∈ cube ⌊R⌋₊, tau p x * Real.exp (-5) := by rw [Finset.mul_sum]; simp only [mul_comm]
    _ ≤ ∑ x ∈ cube ⌊R⌋₊, tau p x * latticeGaussian R x := Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (htest x hx) (tau_nonneg _ _)
    _ ≤ _ := (hsum.sum_le_tsum _ (fun x _ => mul_nonneg (tau_nonneg _ _) (Real.exp_pos _).le)).trans
      (hpair ▸ hFK)
  calc
    _ ≤ Real.exp 5 * ((D * I) * R ^ 2) := by
      have h := mul_le_mul_of_nonneg_left htestsum (Real.exp_pos 5).le
      rwa [← mul_assoc, ← Real.exp_add, show (5 : ℝ) + -5 = 0 by norm_num, Real.exp_zero, one_mul] at h
    _ ≤ _ := by nlinarith only [sq_nonneg R]

private theorem finset_indicator_tsum (s : Finset Sites) (f : Sites → ℝ) :
    (∑' x : Sites, (s : Set Sites).indicator f x) = ∑ x ∈ s, f x := by
  rw [tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun x hx => indicator_of_mem hx f
  · exact fun x hx => indicator_of_notMem hx f

/-- [PROVED] The positive periodized Fourier transform of the lattice Gaussian gives a
critical cube mass of order at most `R²` from the subcritical infrared bound. -/
theorem summability_l1_cube {L : ℝ} (hL : 0 ≤ L) (hIR : ∀ p ∈ Ico pTwo pc, InfraredBound p L) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ≥ 1,
      (∑' x : Sites, (WP2.box (0 : Sites) ⌊R⌋₊).indicator (tau pc) x) ≤ C * R ^ 2 := by
  obtain ⟨C, hC, hmass⟩ := gaussian_box_subcritical hL hIR
  refine ⟨C, hC, ?_⟩
  intro R hR
  have hpc := claim05_proved.2.2
  rw [← coe_boxSites, finset_indicator_tsum]
  have hτ (x : Sites) := tau_tendsto_critical (approachCritical_mono hpc.le)
    (fun n => (approachCritical_mem hpc n).2.le) (approachCritical_tendsto pTwo) x
  exact le_of_tendsto (tendsto_finsetSum _ fun x _ => hτ x) (Eventually.of_forall fun n =>
    hmass _ (approachCritical_mem hpc n) R hR)

private theorem shell_mass_le {A R : ℝ} (hR : 1 ≤ R)
    (hA : ∀ t ≥ 1, (∑' x : Sites, (WP2.box (0 : Sites) ⌊t⌋₊).indicator (tau pc) x) ≤ A * t ^ 2) :
    (∑ x ∈ shellSites R, tau pc x) ≤ (4 * A) * R ^ 2 := by
  have h := hA (2 * R) (by linarith)
  rw [← coe_boxSites, finset_indicator_tsum] at h
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => tau_nonneg _ _)).trans
    (h.trans_eq ?_)
  ring

private theorem interpolate_finset {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (s : Finset Sites)
    (f : Sites → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s, f x ^ q) ≤ (∑ x ∈ s, f x) ^ (2 - q) * (∑ x ∈ s, f x ^ 2) ^ (q - 1) := by
  let a := 2 - q
  let b := q - 1
  have ha : 0 < a := sub_pos.mpr hq2
  have hb : 0 < b := sub_pos.mpr hq1
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hc := Real.holderConjugate_one_div ha hb hab
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := s)
    (f := fun x => f x ^ a) (g := fun x => (f x ^ 2) ^ b) hc
    (fun x _ => Real.rpow_nonneg (hf x) _) (fun x _ => Real.rpow_nonneg (sq_nonneg (f x)) _)
  have ha' (x : Sites) : (f x ^ a) ^ (1 / a : ℝ) = f x := by
    rw [← Real.rpow_mul (hf x), mul_one_div, div_self ha.ne', Real.rpow_one]
  have hb' (x : Sites) : ((f x ^ 2) ^ b) ^ (1 / b : ℝ) = f x ^ 2 := by
    rw [← Real.rpow_mul (sq_nonneg (f x)), mul_one_div, div_self hb.ne', Real.rpow_one]
  have hq (x : Sites) : f x ^ a * (f x ^ 2) ^ b = f x ^ q := by
    rw [← Real.rpow_natCast (f x) 2, ← Real.rpow_mul (hf x),
      ← Real.rpow_add_of_nonneg (hf x) ha.le (by positivity)]
    congr 1
    dsimp [a, b]
    ring
  simpa only [ha', hb', one_div_div, div_one, hq] using h

private theorem summable_from_dyadic_shells {q E M : ℝ} (hq : 0 < q) (hE : E < 0)
    (h : ∀ R ≥ 1, (∑' x : Sites, (shell R).indicator (fun z => tau pc z ^ q) x) ≤ M * R ^ E) :
    Summable (fun x : Sites => tau pc x ^ q) := by
  let f (z : ℕ × Sites) := (shell ((2 : ℝ) ^ z.1)).indicator (fun x => tau pc x ^ q) z.2
  have hf₀ (z : ℕ × Sites) : 0 ≤ f z :=
    indicator_nonneg (fun x _ => Real.rpow_nonneg (tau_nonneg pc x) q) _
  have hpow (n : ℕ) : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hrow (n : ℕ) : Summable (fun x => f (n, x)) := by
    refine summable_of_ne_finset_zero (s := shellSites ((2 : ℝ) ^ n)) fun x hx => ?_
    exact indicator_of_notMem (fun hx' => hx ((mem_shellSites (by positivity)).mpr hx')) _
  have hgeo : Summable (fun n : ℕ => M * ((2 : ℝ) ^ E) ^ n) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hE)).mul_left M
  have hRows : Summable (fun n : ℕ => ∑' x : Sites, f (n, x)) := by
    refine hgeo.of_nonneg_of_le (fun n => tsum_nonneg fun x => hf₀ (n, x)) fun n => ?_
    exact (h _ (hpow n)).trans_eq (by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ E) n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm (n : ℝ) E])
  have hs : Summable f := (summable_prod_of_nonneg hf₀).mpr ⟨hrow, hRows⟩
  have hcol := (summable_prod_of_nonneg (f := fun z : Sites × ℕ => f z.swap)
    (fun z => hf₀ z.swap)).mp (hs.comp_injective (Equiv.prodComm _ _).injective)
  let orig (x : Sites) := if x = 0 then (1 : ℝ) else 0
  have horig : Summable orig := summable_of_ne_finset_zero (s := {0}) fun x hx => by
    simp only [Finset.mem_singleton] at hx
    simp [orig, hx]
  refine (horig.add hcol.2).of_nonneg_of_le (fun x => Real.rpow_nonneg (tau_nonneg pc x) q) fun x => ?_
  by_cases hx : x = 0
  · have hτ : tau pc x ≤ 1 := measureReal_le_one
    have h₁ := Real.rpow_le_rpow (tau_nonneg pc x) hτ hq.le
    rw [Real.one_rpow] at h₁
    exact h₁.trans (by simp only [orig, ite_eq_left hx]; exact le_add_of_nonneg_right (tsum_nonneg fun n => hf₀ (n, x)))
  · have hr : rad x ≠ 0 := by intro hr; exact hx (norm_eq_zero.mp (by rw [← rad_eq_norm, hr, Nat.cast_zero]))
    let n := Nat.log 2 (rad x)
    have hlow : (2 : ℕ) ^ n ≤ rad x := Nat.pow_log_le_self _ hr
    have hhigh : rad x < (2 : ℕ) ^ (n + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hm : x ∈ shell ((2 : ℝ) ^ n) := ⟨by exact_mod_cast hlow,
      by rw [mul_comm (2 : ℝ), ← pow_succ]; exact_mod_cast hhigh⟩
    have heq : f (n, x) = tau pc x ^ q := indicator_of_mem hm _
    rw [← heq]
    change f (n, x) ≤ orig x + ∑' j, f (j, x)
    rw [show orig x = 0 from ite_eq_right hx, zero_add]
    exact (hcol.1 x).le_tsum n (fun j _ => hf₀ (j, x))

/-- [PROVED] The dyadic shell exponent at `q = 21/16` is exactly `-1/42`. -/
theorem summability_exponent_at_21_div_16 : (17 / (2 * (21 / 16)) - 13 / 2 : ℝ) = -1 / 42 := by norm_num

/-- [PROVED] Interpolation between the cube mass and the square norm on each shell,
followed by dyadic summation, gives critical membership in the entire claimed range. -/
theorem summability_interpolation {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hmass : ∀ R ≥ 1, (∑' x : Sites, (WP2.box (0 : Sites) ⌊R⌋₊).indicator (tau pc) x) ≤ A * R ^ 2)
    (hshell : ∀ R ≥ 1, latticeL2Norm ((shell R).indicator (tau pc)) ≤ B * R ^ (-9 / 4 : ℝ)) :
    ∀ q : ℝ, 17 / 13 < q → q < 4 / 3 →
      (∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
        (∑' x : Sites, (shell R).indicator (fun z => tau pc z ^ q) x) ^ q⁻¹ ≤
          C * R ^ (17 / (2 * q) - 13 / 2)) ∧ Summable (fun x : Sites => tau pc x ^ q) := by
  intro q hq hq'
  have hq₁ : 1 < q := by linarith
  have hq₂ : q < 2 := by linarith
  have hq₀ : 0 < q := by linarith
  let a := 2 - q
  let b := q - 1
  let M := (4 * A) ^ a * B ^ (2 * b)
  let E := 17 / 2 - (13 / 2) * q
  have hE : E < 0 := by dsimp [E]; linarith only [hq]
  have hM : 0 < M := by dsimp only [M]; positivity
  have hraw (R : ℝ) (hR : 1 ≤ R) :
      (∑' x : Sites, (shell R).indicator (fun z => tau pc z ^ q) x) ≤ M * R ^ E := by
    have hR₀ := zero_lt_one.trans_le hR
    have hl := hshell R hR
    rw [shell_square_sum hR₀.le] at hl
    have hsq := (Real.sqrt_le_left (show 0 ≤ B * R ^ (-9 / 4 : ℝ) by positivity)).mp hl
    have hsum : (∑' x : Sites, (shell R).indicator (fun z => tau pc z ^ q) x) =
        ∑ x ∈ shellSites R, tau pc x ^ q := by
      rw [tsum_eq_sum (s := shellSites R)]
      · exact Finset.sum_congr rfl fun x hx => by rw [indicator_of_mem ((mem_shellSites hR₀.le).mp hx)]
      · exact fun x hx => indicator_of_notMem (fun hm => hx ((mem_shellSites hR₀.le).mpr hm)) _
    rw [hsum]
    calc
      _ ≤ (∑ x ∈ shellSites R, tau pc x) ^ a * (∑ x ∈ shellSites R, tau pc x ^ 2) ^ b :=
        interpolate_finset hq₁ hq₂ _ _ (tau_nonneg pc)
      _ ≤ ((4 * A) * R ^ 2) ^ a * ((B * R ^ (-9 / 4 : ℝ)) ^ 2) ^ b := by
        apply mul_le_mul
        · exact Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => tau_nonneg pc x)
            (shell_mass_le hR hmass) (by dsimp [a]; linarith)
        · exact Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => sq_nonneg (tau pc x)) hsq (by dsimp [b]; linarith)
        · positivity
        · positivity
      _ = _ := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_natCast (B * R ^ (-9 / 4 : ℝ)) 2,
          ← Real.rpow_mul (by positivity : 0 ≤ B * R ^ (-9 / 4 : ℝ))]
        simp only [Nat.cast_ofNat]
        rw [Real.mul_rpow (by positivity : 0 ≤ 4 * A) (by positivity : 0 ≤ R ^ (2 : ℝ)),
          Real.mul_rpow hB.le (by positivity : 0 ≤ R ^ (-9 / 4 : ℝ)),
          ← Real.rpow_mul hR₀.le, ← Real.rpow_mul hR₀.le]
        calc
          _ = M * (R ^ (2 * a) * R ^ ((-9 / 4) * (2 * b))) := by dsimp only [M]; ring
          _ = _ := by rw [← Real.rpow_add hR₀]; congr 2; dsimp [a, b, E]; ring
  refine ⟨⟨M ^ q⁻¹, Real.rpow_pos_of_pos hM _, ?_⟩, summable_from_dyadic_shells hq₀ hE hraw⟩
  intro R hR
  have hR₀ := zero_lt_one.trans_le hR
  refine (Real.rpow_le_rpow (tsum_nonneg fun x => indicator_nonneg
    (fun z _ => Real.rpow_nonneg (tau_nonneg pc z) q) x) (hraw R hR) (inv_nonneg.mpr hq₀.le)).trans_eq ?_
  rw [Real.mul_rpow hM.le (Real.rpow_nonneg hR₀.le _), ← Real.rpow_mul hR₀.le]
  congr 2
  dsimp only [E]
  field_simp [hq₀.ne']

/-- [PROVED] The full summability claim of Section 6, with the continuation and differential
inequalities as quantified in `claim17`. -/
theorem claim17_proved : claim17 := by
  intro coefficients majorants m c hm hc h
  have hcoeff p (hp : p ∈ Ico pTwo pc) := And.intro (h p hp).1 (h p hp).2.1
  have hode p (hp : p ∈ Ico pTwo pc) := (h p hp).2.2
  obtain ⟨D, hD, hlap⟩ := summability_laplacian_bound coefficients majorants hm hcoeff
  obtain ⟨S, hS, hSbound⟩ := summability_cutoff_integral
  have hweighted p (hp : p ∈ Ico pTwo pc) := summability_weighted_bound hD.le hp (hlap p hp)
  have hW p (hp : p ∈ Ico pTwo pc) :
      Summable (fun x => (normsq x * V p 2 1 x) ^ 2) ∧
        latticeL2Norm (fun x => normsq x * V p 2 1 x) ≤ (D * S) * chi p ^ (1 / 2 : ℝ) :=
    ⟨(hweighted p hp).1, (hweighted p hp).2.trans ((mul_le_mul_of_nonneg_left (hSbound p hp).2 hD.le).trans_eq (mul_assoc _ _ _).symm)⟩
  have hI p (hp : p ∈ Ico pTwo pc) := summability_chi_integral hp hc hode
  have hΔ p (hp : p ∈ Ico pTwo pc) := summability_weighted_increment hp hc (mul_nonneg hD.le hS.le) hode hW
  have hdiff p (hp : p ∈ Ico pTwo pc) :
      Summable (fun x => (normsq x * (tau pc x - tau p x)) ^ 2) ∧
        latticeL2Norm (fun x => normsq x * (tau pc x - tau p x)) ≤
          (20 * (D * S) * (2 / c)) * chi p ^ (-1 / 2 : ℝ) :=
    ⟨(hΔ p hp).1, (hΔ p hp).2.trans
      ((mul_le_mul_of_nonneg_left (hI p hp).2 (by positivity)).trans_eq (mul_assoc _ _ _).symm)⟩
  obtain ⟨B, hB, hBbound⟩ := summability_l2_shell (by positivity) hdiff
  have hL : 0 ≤ majorants.L := (majorants_nonneg (h pTwo ⟨le_rfl, claim05_proved.2.2⟩).1).2.2.2.2.2.2
  have hIR p (hp : p ∈ Ico pTwo pc) : InfraredBound p majorants.L := fun k hk hk0 =>
    ((h p hp).1.2.2.2.2.2.2 k hk hk0).2.1
  obtain ⟨A, hA, hAbound⟩ := summability_l1_cube hL hIR
  refine ⟨?_, summability_subcritical_shell, ?_, summability_interpolation hA hB hAbound hBbound⟩
  · let C := max D (max S (max (20 * (D * S)) (2 / c)))
    have hCD : D ≤ C := le_max_left _ _
    have hCS : S ≤ C := (le_max_left S _).trans (le_max_right D _)
    have hCΔ : 20 * (D * S) ≤ C := (le_max_left _ (2 / c)).trans
      ((le_max_right S _).trans (le_max_right D _))
    have hCI : 2 / c ≤ C := (le_max_right (20 * (D * S)) _).trans
      ((le_max_right S _).trans (le_max_right D _))
    refine ⟨C, hD.trans_le hCD, fun p hp => ?_⟩
    exact ⟨fun k hk => (hlap p hp k hk).trans (mul_le_mul_of_nonneg_right hCD (by
        have h := (cutoff_bounds hp hk).1
        exact pow_nonneg (by linarith) _)),
      (hweighted p hp).1, (hΔ p hp).1,
      (hweighted p hp).2.trans (mul_le_mul_of_nonneg_right hCD (Real.sqrt_nonneg _)),
      (hSbound p hp).2.trans (mul_le_mul_of_nonneg_right hCS (Real.rpow_nonneg (tsum_nonneg (tau_nonneg p)) _)),
      (hΔ p hp).2.trans (mul_le_mul_of_nonneg_right hCΔ (intervalIntegral.integral_nonneg_of_forall hp.2.le
        fun q => Real.rpow_nonneg (tsum_nonneg (tau_nonneg q)) _)),
      (hI p hp).2.trans (mul_le_mul_of_nonneg_right hCI (Real.rpow_nonneg (tsum_nonneg (tau_nonneg p)) _))⟩
  · exact ⟨max A B, hA.trans_le (le_max_left _ _), fun R hR =>
      ⟨(hBbound R hR).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
        (hAbound R hR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg R))⟩⟩

/-- [PROVED] The five-bin differential coefficient `15` suffices for the critical summability
conclusion once the uniform quotient coefficients and positive numerator are supplied. -/
theorem critical_tau_summable_of_continuation (coefficients : ℝ → QuotientData) (majorants : QuotientMajorants)
    {m q : ℝ} (hm : 0 < m)
    (hcoeff : ∀ p ∈ Ico pTwo pc, (coefficients p).ValidAt majorants p ∧
      ∀ k ∈ torusBox, m ≤ (coefficients p).Φ k)
    (hode : ∀ p ∈ Ico pTwo pc, 15 * chi p ^ 2 ≤ deriv chi p)
    (hq : 17 / 13 < q) (hq' : q < 4 / 3) : Summable (fun x : Sites => tau pc x ^ q) :=
  ((claim17_proved coefficients majorants m 15 hm (by norm_num) (fun p hp =>
    ⟨(hcoeff p hp).1, (hcoeff p hp).2, hode p hp⟩)).2.2.2 q hq hq').2

end MSF10
