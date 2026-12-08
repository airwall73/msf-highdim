import MSF10.Claim21Regularity
import MSF10.Bins

/-! Critical passage for a classical lace equation with convergent numerator symbols. -/

noncomputable section

namespace MSF10.ClassicalLace

open Filter MeasureTheory Set
open WP2 (Site)
open scoped Classical Topology

open private ae_mem_torus_punctured abs_stepSymbol_le_one J_neg J_nonneg J_summable
  fourier_of_even stepSymbol_continuous from MSF10.OdeBlock
open private tau_nonneg from MSF10.Subcritical
open private pTwo_pos from MSF10.Bins
open private approachCritical approachCritical_mem approachCritical_mono approachCritical_tendsto
  critical_tau_not_summable tau_tendsto_critical from MSF10.Summability
open private cosPhase_continuous fourierReal_tsum_cos green_nonneg integrable_cos_mul
  integrable_green_power inverseFourier_real_eq normsq_nonneg stepSymbol_cos from MSF10.Continuation
open private fourier_at_zero one_le_radius summable_radius_stepKernel from MSF10.Claim21Regularity

private abbrev Sites := Site dd

private theorem continuous_symbol {f : Sites → ℝ} (hf : Summable (fun x => |f x|)) :
    Continuous (fourierReal f) := by
  rw [show fourierReal f = fun k => ∑' x, f x * Real.cos (phase k x) from funext (fourierReal_tsum_cos hf)]
  exact continuous_tsum (fun x => continuous_const.mul (cosPhase_continuous x)) hf fun x k => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem susceptibility_tendsto (hpc : pTwo < pc) :
    Tendsto (fun n => chi (approachCritical pTwo n)) atTop atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  have hτ (x : Sites) := tau_tendsto_critical (approachCritical_mono hpc.le)
    (fun n => (approachCritical_mem hpc n).2.le) (approachCritical_tendsto pTwo) x
  obtain ⟨s, hs⟩ : ∃ s : Finset Sites, M < ∑ x ∈ s, tau pc x := by
    by_contra! h
    exact critical_tau_not_summable (summable_of_sum_le (tau_nonneg pc) h)
  refine ((tendsto_finsetSum s fun x _ => hτ x).eventually (Ioi_mem_nhds hs)).mono fun n hn => ?_
  have hp := approachCritical_mem hpc n
  exact hn.le.trans ((subcritical_tau_summable ⟨pTwo_pos.trans_le hp.1, hp.2⟩).sum_le_tsum s
    (fun x _ => tau_nonneg _ x))

private theorem step_at_zero : stepSymbol 0 = 1 := by simp [stepSymbol_cos, dd]

private theorem step_gap_quadratic {k : Frequency} (hk : k ∈ torusBox) :
    (∑ i, k i ^ 2) / (5 * Real.pi ^ 2) ≤ 1 - stepSymbol k := by
  have h : ∑ i, (2 / Real.pi ^ 2 * k i ^ 2) ≤ ∑ i, (1 - Real.cos (k i)) :=
    Finset.sum_le_sum fun i _ => by
      linarith only [Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨hk.1 i, hk.2 i⟩)]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at h
  rw [stepSymbol_cos]
  calc
    _ = (2 / Real.pi ^ 2 * ∑ i, k i ^ 2) / 10 := by ring
    _ ≤ _ := by linarith only [h]

private theorem frequencySquare_pos {k : Frequency} (hk : k ≠ 0) : 0 < ∑ i, k i ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i))

private theorem numerator_summable {lace : Sites → ℝ} (h : Summable fun x => |lace x|) :
    Summable fun x => |Hara.numerator lace x| := by
  have hδ : Summable (fun x : Sites => if x = 0 then (1 : ℝ) else 0) := (hasSum_ite_eq _ _).summable
  refine (hδ.add h).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
  simpa only [Hara.numerator, abs_of_nonneg (show 0 ≤ (if x = 0 then (1 : ℝ) else 0) by split <;> norm_num)]
    using abs_add_le ((if x = 0 then 1 else 0) : ℝ) (lace x)

private theorem step_moment {lace : Sites → ℝ} (h : Summable fun x => |lace x|)
    (h₂ : Summable fun x => normsq x * |lace x|) :
    Summable (fun x => |Hara.stepKernel lace x|) ∧
    Summable (fun x => normsq x * |Hara.stepKernel lace x|) := by
  let g := Hara.numerator lace
  have hg₂ : Summable (fun x => normsq x * |g x|) := by
    apply h₂.congr
    intro x
    by_cases hx : x = 0
    · subst x
      simp [normsq]
    · simp [g, Hara.numerator, hx]
  have hg : Summable (fun x => (1 + latticeNorm x) ^ 2 * |g x|) := by
    refine (((numerator_summable h).add hg₂).mul_left 2).of_nonneg_of_le
      (fun x => mul_nonneg (sq_nonneg _) (abs_nonneg _)) fun x => ?_
    have hs : latticeNorm x ^ 2 = normsq x := Real.sq_sqrt (normsq_nonneg x)
    have hb : (1 + latticeNorm x) ^ 2 ≤ 2 * (1 + normsq x) := by
      nlinarith only [hs, sq_nonneg (1 - latticeNorm x)]
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_eq (by ring)
  have hs := summable_radius_stepKernel 2 hg
  refine ⟨hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_,
    hs.of_nonneg_of_le (fun x => mul_nonneg (normsq_nonneg x) (abs_nonneg _)) fun x => ?_⟩
  · exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (one_le_radius x))
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [← Real.sq_sqrt (normsq_nonneg x)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left zero_le_one) 2

private theorem step_symbol_eq {lace : Sites → ℝ} (h : Summable fun x => |lace x|)
    (k : Frequency) : fourierReal (Hara.stepKernel lace) k =
    20 * pc * stepSymbol k * fourierReal (Hara.numerator lace) k := by
  have hJ : Summable (fun x => |J x|) := by
    simpa only [abs_of_nonneg (J_nonneg _)] using J_summable
  have hFourier : fourier (fun x => (Hara.stepKernel lace x : ℂ)) k =
      (↑(20 * pc) : ℂ) * fourier (fun x => (conv J (Hara.numerator lace) x : ℂ)) k := by
    simp only [Hara.stepKernel, fourier, Complex.ofReal_mul, mul_assoc, tsum_mul_left]
  rw [fourierReal, hFourier, fourierConvolution_proved J _ hJ (numerator_summable h),
    fourier_of_even J_neg]
  simp [stepSymbol, fourierReal, Complex.mul_re, mul_assoc]

private theorem symbol_gap_upper {f : Sites → ℝ} (hf : Summable fun x => |f x|)
    (h₂ : Summable fun x => normsq x * |f x|) (k : Frequency) :
    fourierReal f 0 - fourierReal f k ≤ (∑' x, normsq x * |f x|) * (∑ i, k i ^ 2) := by
  let Q : ℝ := ∑ i, k i ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcos (x : Sites) : 0 ≤ 1 - Real.cos (phase k x) := sub_nonneg.mpr (Real.cos_le_one _)
  have hbound (x : Sites) : 1 - Real.cos (phase k x) ≤ normsq x * Q := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := phase k x / 2)) 2
    rw [sq_abs, sq_abs] at hs
    have hcs : phase k x ^ 2 ≤ Q * normsq x :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ k (fun i => (x i : ℝ))
    have he := Real.cos_two_mul_eq_one_sub (phase k x / 2)
    rw [show 2 * (phase k x / 2) = phase k x by ring] at he
    nlinarith only [hs, hcs, he, mul_nonneg hQ (normsq_nonneg x)]
  have hSeries : Summable (fun x => f x * Real.cos (phase k x)) := by
    apply Summable.of_norm
    refine hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [fourierReal, fourier_at_zero, Complex.ofReal_re, fourierReal_tsum_cos hf,
    ← hf.of_abs.tsum_sub hSeries, ← tsum_mul_right]
  refine (hf.of_abs.sub hSeries).tsum_le_tsum (fun x => ?_) (h₂.mul_right _)
  calc
    f x - f x * Real.cos (phase k x) = f x * (1 - Real.cos (phase k x)) := by ring
    _ ≤ |f x| * (1 - Real.cos (phase k x)) := mul_le_mul_of_nonneg_right (le_abs_self _) (hcos x)
    _ ≤ |f x| * (normsq x * Q) := mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg _)
    _ = _ := by ring

/-- [PROVED] The Fourier part of Hara v3, Proposition 1.3, (1.18)–(1.25) and (1.30),
follows from the subcritical lace equations and convergence of their numerator symbols.
The subcritical equation gives a positive denominator by continuity and a quantitative
lower bound by the infrared comparison. The critical second moment gives the upper
bound, and Fourier inversion passes to the limit by dominated convergence as in (A.2). -/
theorem criticalExpansion_of_laceEquations {lace : Sites → ℝ} (hpc : pTwo < pc)
    (hIR : ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k)
    (hAbs : Summable fun x => |lace x|) (h₂ : Summable fun x => normsq x * |lace x|)
    (hTerms : ∃ h : ℕ → Sites → ℝ, (∀ n x, 0 ≤ h n x) ∧
      Summable (fun nx : ℕ × Sites => h nx.1 nx.2) ∧
      ∀ x, lace x = ∑' n, (-1 : ℝ) ^ n * h n x)
    (g : ℕ → Frequency → ℝ) (hg : ∀ n, Continuous (g n))
    (hEq : ∀ n k, (1 - 20 * approachCritical pTwo n * stepSymbol k * g n k) *
      fourierReal (tau (approachCritical pTwo n)) k = g n k)
    (hLimit : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 (fourierReal (Hara.numerator lace) k))) :
    Hara.CriticalExpansion lace := by
  let p := approachCritical pTwo
  let U (n : ℕ) := fourierReal (tau (p n))
  let D (n : ℕ) (k : Frequency) := 1 - 20 * p n * stepSymbol k * g n k
  let K := fourierReal (Hara.stepKernel lace)
  let u := Hara.criticalSymbol lace
  let A : ℝ := (5 / 4) * alpha
  let M : ℝ := 2 + 20 * pc * A
  have hA : 0 < A := by norm_num [A, alpha]
  have hp (n : ℕ) := approachCritical_mem hpc n
  have hp₀ (n : ℕ) : 0 < p n := pTwo_pos.trans_le (hp n).1
  have hτ (n : ℕ) := subcritical_tau_summable ⟨hp₀ n, (hp n).2⟩
  have hpc₀ : 0 < pc := pTwo_pos.trans hpc
  have hM : 0 < M := by dsimp [M]; positivity
  have hχ₀ (n : ℕ) : 0 ≤ chi (p n) := tsum_nonneg (tau_nonneg _)
  have hF₀ (n : ℕ) : 0 < 1 + 20 * p n * chi (p n) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg (by norm_num) (hp₀ n).le) (hχ₀ n))
  have hProd (n : ℕ) (k : Frequency) : D n k * (1 + 20 * p n * stepSymbol k * U n k) = 1 := by
    have he : D n k * U n k = g n k := hEq n k
    dsimp only [D] at he ⊢
    linear_combination (20 * p n * stepSymbol k) * he
  have hD₀ (n : ℕ) : D n 0 = (1 + 20 * p n * chi (p n))⁻¹ := by
    have h := hProd n 0
    have hAtZero : U n 0 = chi (p n) := by simp [U, fourierReal, fourier_at_zero, chi]
    rw [step_at_zero, mul_one, hAtZero] at h
    rw [← one_div]
    exact (eq_div_iff (hF₀ n).ne').mpr h
  have hDpos (n : ℕ) (k : Frequency) : 0 < D n k := by
    have h₀ : 0 < D n 0 := by rw [hD₀]; exact inv_pos.mpr (hF₀ n)
    by_contra! hk
    have hc : Continuous (D n) := continuous_const.sub
      ((continuous_const.mul stepSymbol_continuous).mul (hg n))
    obtain ⟨l, _, hl⟩ := isPreconnected_univ.intermediate_value (mem_univ k) (mem_univ 0)
      hc.continuousOn (show (0 : ℝ) ∈ Icc (D n k) (D n 0) from ⟨hk, h₀.le⟩)
    simpa [hl] using hProd n l
  have hDt (k : Frequency) : Tendsto (fun n => D n k) atTop (𝓝 (1 - K k)) := by
    rw [show K k = 20 * pc * stepSymbol k * fourierReal (Hara.numerator lace) k from step_symbol_eq hAbs k]
    exact tendsto_const_nhds.sub (((approachCritical_tendsto pTwo).const_mul 20).mul
      tendsto_const_nhds |>.mul (hLimit k))
  have hMass : K 0 = 1 := by
    have hχ : Tendsto (fun n => 1 + 20 * p n * chi (p n)) atTop atTop := by
      refine tendsto_atTop.mpr fun c => ?_
      refine ((tendsto_atTop.mp (susceptibility_tendsto hpc) (c / (20 * pTwo)))).mono fun n hn => ?_
      have hB := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 20) pTwo_pos)).mp hn
      have hC := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp n).1
        (by norm_num : (0 : ℝ) ≤ 20)) (hχ₀ n)
      linarith only [hB, hC]
    have hzero := (tendsto_inv_atTop_zero.comp hχ).congr fun n => (hD₀ n).symm
    linarith only [tendsto_nhds_unique (hDt 0) hzero]
  have hGap (n : ℕ) {k : Frequency} (hk : k ∈ torusBox) (hk₀ : k ≠ 0) :
      (1 - stepSymbol k) / M ≤ D n k := by
    let j := stepSymbol k
    have hj₀ : 0 < 1 - j := (div_pos (frequencySquare_pos hk₀) (by positivity)).trans_le
      (step_gap_quadratic hk)
    have hj := abs_le.mp (abs_stepSymbol_le_one k)
    have hU₀ : 0 ≤ U n k := tau_fourier_nonneg (hτ n) k
    have hU : U n k ≤ A * greenSymbol k := (le_abs_self _).trans (hIR _ (hp n) k hk hk₀)
    have hb : 20 * p n * j * U n k ≤ (20 * pc) * (A * greenSymbol k) := calc
      _ ≤ 20 * p n * U n k := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (mul_nonneg (by norm_num) (hp₀ n).le) hj.2) hU₀
      _ ≤ (20 * pc) * (A * greenSymbol k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hp n).2.le (by norm_num)) hU hU₀ (by positivity)
    have hs : (1 - j) * greenSymbol k = 1 := mul_inv_cancel₀ hj₀.ne'
    have hF : (1 - j) * (1 + 20 * p n * j * U n k) ≤ M := calc
      _ ≤ (1 - j) * (1 + (20 * pc) * (A * greenSymbol k)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hb 1) hj₀.le
      _ = 1 - j + 20 * pc * A := by linear_combination (20 * pc * A) * hs
      _ ≤ M := by dsimp [M, j]; linarith only [hj.1]
    apply (div_le_iff₀ hM).mpr
    calc
      _ = D n k * ((1 - j) * (1 + 20 * p n * j * U n k)) := by
        linear_combination -(1 - j) * hProd n k
      _ ≤ D n k * M := mul_le_mul_of_nonneg_left hF (hDpos n k).le
  have hCriticalGap (k : Frequency) (hk : k ∈ torusBox) (hk₀ : k ≠ 0) :
      (1 - stepSymbol k) / M ≤ 1 - K k :=
    ge_of_tendsto (hDt k) (Eventually.of_forall fun n => hGap n hk hk₀)
  have hLow (k : Frequency) (hk : k ∈ torusBox) (hk₀ : k ≠ 0) :
      (1 / (5 * Real.pi ^ 2 * M)) * (∑ i, k i ^ 2) ≤ 1 - K k := by
    convert (div_le_div_of_nonneg_right (step_gap_quadratic hk) hM.le).trans (hCriticalGap k hk hk₀) using 1
    field_simp [Real.pi_ne_zero, hM.ne']
  have huLim (k : Frequency) (hk : k ∈ torusBox) (hk₀ : k ≠ 0) :
      Tendsto (fun n => U n k) atTop (𝓝 (u k)) := by
    have hpos : 0 < 1 - K k := (mul_pos (by positivity) (frequencySquare_pos hk₀)).trans_le (hLow k hk hk₀)
    refine ((hLimit k).div (hDt k) hpos.ne').congr fun n => ?_
    exact (div_eq_iff (hDpos n k).ne').mpr ((hEq n k).symm.trans (mul_comm (D n k) (U n k)))
  have hu₀ (k : Frequency) (hk : k ∈ torusBox) (hk₀ : k ≠ 0) : 0 ≤ u k :=
    ge_of_tendsto (huLim k hk hk₀) (Eventually.of_forall fun n => tau_fourier_nonneg (hτ n) k)
  have huBound (k : Frequency) (hk : k ∈ torusBox) (hk₀ : k ≠ 0) : u k ≤ A * greenSymbol k :=
    le_of_tendsto' (huLim k hk hk₀) fun n => (le_abs_self _).trans (hIR _ (hp n) k hk hk₀)
  have hGint : Integrable (fun k => A * greenSymbol k) torusMeasure := by
    simpa only [pow_one] using (integrable_green_power (n := 1) (by decide)).const_mul A
  obtain ⟨hK, hK₂⟩ := step_moment hAbs h₂
  have huI : Integrable u torusMeasure := by
    have hm : Measurable u := (continuous_symbol (numerator_summable hAbs)).measurable.div
      (continuous_const.sub (continuous_symbol hK)).measurable
    refine hGint.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_mem_torus_punctured] with k ⟨hk, hk₀⟩
    simpa only [Real.norm_of_nonneg (hu₀ k hk hk₀)] using huBound k hk hk₀
  let S : ℝ := ∑' x, normsq x * |Hara.stepKernel lace x|
  have hS : 0 ≤ S := tsum_nonneg fun x => mul_nonneg (normsq_nonneg x) (abs_nonneg _)
  let C := 1 + S + A * (5 * Real.pi ^ 2)
  have hSA : 0 ≤ A * (5 * Real.pi ^ 2) := by positivity
  refine ⟨hAbs, h₂, hTerms, ?_, huI, hMass,
    1 / (5 * Real.pi ^ 2 * M), C, by positivity, by dsimp [C]; linarith, ?_⟩
  · intro x
    have hUabs (n : ℕ) : Summable (fun y => |tau (p n) y|) := by
      simpa only [abs_of_nonneg (tau_nonneg _ _)] using hτ n
    have hInv (n : ℕ) : tau (p n) x = torusIntegral (fun k => U n k * Real.cos (phase k x)) := by
      obtain ⟨hI, he⟩ := fourierInversion (fun y => (tau (p n) y : ℂ))
        (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hUabs n)
      have hFour : fourier (fun y => (tau (p n) y : ℂ)) = fun k => (U n k : ℂ) :=
        funext (fourier_of_even (tau_even _))
      rw [hFour] at hI he
      exact (congrArg Complex.re (he x)).symm.trans (inverseFourier_real_eq (U n)
        (by simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hI.re) x)
    have hInt : Tendsto (fun n => torusIntegral (fun k => U n k * Real.cos (phase k x))) atTop
        (𝓝 (torusIntegral (fun k => u k * Real.cos (phase k x)))) := by
      refine tendsto_integral_of_dominated_convergence (fun k => A * greenSymbol k) ?_ hGint ?_ ?_
      · intro n
        exact ((continuous_symbol (hUabs n)).mul (cosPhase_continuous x)).aestronglyMeasurable
      · intro n
        filter_upwards [ae_mem_torus_punctured] with k ⟨hk, hk₀⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hIR _ (hp n) k hk hk₀)
      · filter_upwards [ae_mem_torus_punctured] with k ⟨hk, hk₀⟩
        exact (huLim k hk hk₀).mul_const _
    rw [inverseFourier_real_eq u huI]
    exact tendsto_nhds_unique (tau_tendsto_critical (approachCritical_mono hpc.le)
      (fun n => (hp n).2.le) (approachCritical_tendsto pTwo) x) (hInt.congr fun n => (hInv n).symm)
  · intro k hk hk₀
    have hQ := frequencySquare_pos hk₀
    refine ⟨hLow k hk hk₀, ?_, hu₀ k hk hk₀, ?_⟩
    · have hUpper := symbol_gap_upper hK hK₂ k
      change K 0 - K k ≤ _ at hUpper
      rw [hMass] at hUpper
      exact hUpper.trans (mul_le_mul_of_nonneg_right (show S ≤ C by dsimp [C]; linarith) hQ.le)
    · have hGreen : greenSymbol k ≤ (5 * Real.pi ^ 2) / (∑ i, k i ^ 2) := by
        unfold greenSymbol
        convert inv_anti₀ (div_pos hQ (by positivity)) (step_gap_quadratic hk) using 1
        exact (inv_div _ _).symm
      calc
        _ ≤ A * greenSymbol k := huBound k hk hk₀
        _ ≤ A * ((5 * Real.pi ^ 2) / (∑ i, k i ^ 2)) := mul_le_mul_of_nonneg_left hGreen hA.le
        _ = (A * (5 * Real.pi ^ 2)) / (∑ i, k i ^ 2) := (mul_div_assoc _ _ _).symm
        _ ≤ _ := div_le_div_of_nonneg_right (show A * (5 * Real.pi ^ 2) ≤ C by dsimp [C]; linarith) hQ.le

end MSF10.ClassicalLace
