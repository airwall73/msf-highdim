import MSF10.ClassicalLaceDiagrams
import MSF10.ClassicalLaceFourier
import MSF10.ClassicalLacePivotal

/-! Passing from the finite pivotal expansion to the critical Fourier representation. -/

noncomputable section

namespace MSF10.ClassicalLace

open Filter MeasureTheory Set
open MSF.Highdim (spreadPc)
open WP2 (Site)
open scoped Classical ENNReal Topology

open private approachCritical approachCritical_mem from MSF10.Summability
open private pTwo_pos from MSF10.Bins
open private tau_nonneg from MSF10.Subcritical
open private conv_nonneg fourier_of_even fourier_summable J_neg J_nonneg J_summable summable_conv
  from MSF10.OdeBlock
open private continuous_symbol numerator_summable from MSF10.ClassicalLaceFourier
open private fourierReal_tsum_cos from MSF10.Continuation

private abbrev Sites := Site dd
private abbrev criticalProbability : unitInterval := spreadPc dd 1

/-- The approach to `pc` used in the subcritical continuation, viewed in the probability interval. -/
def approachProbability (hpc : pTwo < pc) (i : ℕ) : unitInterval :=
  ⟨approachCritical pTwo i, pTwo_pos.le.trans (approachCritical_mem hpc i).1,
    (approachCritical_mem hpc i).2.le.trans criticalProbability.property.2⟩

/-- The real classical lace coefficient truncated after order `m` as in BCHSS v1, (3.10). -/
def partialCoefficient (p : unitInterval) (m : ℕ) (x : Sites) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), (-1 : ℝ) ^ n * (pivotalCoefficient p n x).toReal

private def signedTerm (p : unitInterval) (n : ℕ) (x : Sites) : ℝ :=
  (-1 : ℝ) ^ n * (pivotalCoefficient p n x).toReal

private theorem abs_signedTerm (p : unitInterval) (n : ℕ) (x : Sites) :
    |signedTerm p n x| = (pivotalCoefficient p n x).toReal := by
  simp [signedTerm, abs_mul, abs_pow, abs_of_nonneg ENNReal.toReal_nonneg]

private theorem summable_majorant_columns
    (h : (∑' nx : ℕ × Sites, diagramMajorant nx.1 nx.2) < ∞) :
    Summable (fun x => ∑' n, (diagramMajorant n x).toReal) := by
  have hPair : Summable (fun nx : ℕ × Sites => (diagramMajorant nx.1 nx.2).toReal) :=
    ENNReal.summable_toReal h.ne
  have hSum : Summable (fun xn : Sites × ℕ => (diagramMajorant xn.2 xn.1).toReal) :=
    hPair.comp_injective (i := fun xn : Sites × ℕ => (xn.2, xn.1)) fun _ _ he =>
      Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  exact ((summable_prod_of_nonneg (fun _ => ENNReal.toReal_nonneg)).mp hSum).2

private theorem summable_majorant_column
    (h : (∑' nx : ℕ × Sites, diagramMajorant nx.1 nx.2) < ∞) (x : Sites) :
    Summable (fun n => (diagramMajorant n x).toReal) :=
  (ENNReal.summable_toReal h.ne).comp_injective (i := fun n : ℕ => (n, x))
    (fun _ _ he => congrArg Prod.fst he)

private theorem diagramMajorant_ne_top
    (h : (∑' nx : ℕ × Sites, diagramMajorant nx.1 nx.2) < ∞) (n : ℕ) (x : Sites) :
    diagramMajorant n x ≠ ∞ := ((ENNReal.le_tsum (f := fun nx : ℕ × Sites =>
      diagramMajorant nx.1 nx.2) (n, x)).trans_lt h).ne

private theorem signedTerm_summable
    (h : (∑' nx : ℕ × Sites, diagramMajorant nx.1 nx.2) < ∞) {p : unitInterval}
    (hDom : ∀ n x, pivotalCoefficient p n x ≤ diagramMajorant n x) (x : Sites) :
    Summable (fun n => |signedTerm p n x|) := by
  exact (summable_majorant_column h x).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => by
    rw [abs_signedTerm]
    exact ENNReal.toReal_mono (diagramMajorant_ne_top h n x) (hDom n x)

private theorem coefficient_abs_le (h : (∑' nx : ℕ × Sites, diagramMajorant nx.1 nx.2) < ∞)
    {p : unitInterval} (hDom : ∀ n x, pivotalCoefficient p n x ≤ diagramMajorant n x) (x : Sites) :
    |coefficient p x| ≤ ∑' n, (diagramMajorant n x).toReal := by
  have hs := signedTerm_summable h hDom x
  change |∑' n, signedTerm p n x| ≤ _
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs)).trans
    (hs.tsum_le_tsum (fun n => by
      rw [Real.norm_eq_abs, abs_signedTerm]
      exact ENNReal.toReal_mono (diagramMajorant_ne_top h n x) (hDom n x))
      (summable_majorant_column h x))

private theorem partialCoefficient_abs_le
    (h : (∑' nx : ℕ × Sites, diagramMajorant nx.1 nx.2) < ∞)
    {p : unitInterval} (hDom : ∀ n x, pivotalCoefficient p n x ≤ diagramMajorant n x) (m : ℕ) (x : Sites) :
    |partialCoefficient p m x| ≤ ∑' n, (diagramMajorant n x).toReal := by
  change |∑ n ∈ Finset.range (m + 1), signedTerm p n x| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun n _ => by
    rw [abs_signedTerm]
    exact ENNReal.toReal_mono (diagramMajorant_ne_top h n x) (hDom n x)).trans
      ((summable_majorant_column h x).sum_le_tsum _ (fun _ _ => ENNReal.toReal_nonneg))

private theorem partialCoefficient_tendsto
    (h : (∑' nx : ℕ × Sites, diagramMajorant nx.1 nx.2) < ∞)
    {p : unitInterval} (hDom : ∀ n x, pivotalCoefficient p n x ≤ diagramMajorant n x) (x : Sites) :
    Tendsto (fun m => partialCoefficient p m x) atTop (𝓝 (coefficient p x)) := by
  exact ((signedTerm_summable h hDom x).of_abs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

private theorem numerator_symbol_tendsto {f : ℕ → Sites → ℝ} {a L : Sites → ℝ}
    (hL : Summable L) (hf : ∀ m x, |f m x| ≤ L x) (ha : ∀ x, |a x| ≤ L x)
    (hlim : ∀ x, Tendsto (fun m => f m x) atTop (𝓝 (a x))) (k : Frequency) :
    Tendsto (fun m => fourierReal (Hara.numerator (f m)) k) atTop
      (𝓝 (fourierReal (Hara.numerator a) k)) := by
  have hfSum (m : ℕ) := hL.of_nonneg_of_le (fun _ => abs_nonneg _) (hf m)
  have haSum := hL.of_nonneg_of_le (fun _ => abs_nonneg _) ha
  simp only [fourierReal_tsum_cos (numerator_summable (hfSum _)),
    fourierReal_tsum_cos (numerator_summable haSum)]
  let δ (x : Sites) : ℝ := if x = 0 then 1 else 0
  have hδ : Summable δ := (hasSum_ite_eq _ _).summable
  have hδ₀ (x : Sites) : 0 ≤ δ x := by dsimp [δ]; split <;> norm_num
  refine tendsto_tsum_of_dominated_convergence (hδ.add hL)
    (fun x => ((hlim x).const_add (δ x)).mul_const _) (Eventually.of_forall fun m x => ?_)
  change ‖(δ x + f m x) * Real.cos (phase k x)‖ ≤ δ x + L x
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    ((abs_add_le _ _).trans (add_le_add (abs_of_nonneg (hδ₀ x)).le (hf m x)))

private theorem remainder_tendsto
    (h : (∑' nx : ℕ × Sites, diagramMajorant nx.1 nx.2) < ∞) {p : unitInterval}
    (hDom : ∀ n x, pivotalCoefficient p n x ≤ diagramMajorant n x)
    (hR : ∀ m : ℕ, (∑' x, pivotalRemainder p (m + 1) x) ≤ ENNReal.ofReal (20 * (p : ℝ) * chi p) *
      (∑' x, pivotalCoefficient p (m + 1) x)) (k : Frequency) :
    (∀ m : ℕ, Summable (fun x => |(-1 : ℝ) ^ (m + 2) * (pivotalRemainder p (m + 1) x).toReal|)) ∧
    Tendsto (fun m => fourierReal (fun x => (-1 : ℝ) ^ (m + 2) *
      (pivotalRemainder p (m + 1) x).toReal) k) atTop (𝓝 0) := by
  let d (m : ℕ) := ∑' x, diagramMajorant (m + 1) x
  have hsum : (∑' m, d m) < ∞ := by
    rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable] at h
    exact (le_add_left le_rfl : (∑' m, d m) ≤ _).trans_lt h
  have hd (m : ℕ) : d m ≠ ∞ := ((ENNReal.le_tsum (f := d) m).trans_lt hsum).ne
  let c : ℝ≥0∞ := ENNReal.ofReal (20 * (p : ℝ) * chi p)
  have hTotal (m : ℕ) : (∑' x, pivotalRemainder p (m + 1) x) ≤ c * d m :=
    (hR m).trans (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun x => hDom _ x))
  have hFin (m : ℕ) : (∑' x, pivotalRemainder p (m + 1) x) ≠ ∞ :=
    ((hTotal m).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (hd m)))).ne
  have hLim : Tendsto (fun m => c.toReal * (d m).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, ENNReal.toReal_zero, mul_zero] using
      (((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum.ne)).const_mul c.toReal)
  let r (m : ℕ) (x : Sites) := (-1 : ℝ) ^ (m + 2) * (pivotalRemainder p (m + 1) x).toReal
  have hAbs (m : ℕ) (x : Sites) : |r m x| = (pivotalRemainder p (m + 1) x).toReal := by
    simp [r, abs_mul, abs_pow, abs_of_nonneg ENNReal.toReal_nonneg]
  have hs (m : ℕ) : Summable (fun x => |r m x|) := by simpa only [hAbs] using ENNReal.summable_toReal (hFin m)
  refine ⟨hs, squeeze_zero_norm (fun m => ?_) hLim⟩
  have hb (x : Sites) : ‖r m x * Real.cos (phase k x)‖ ≤ |r m x| := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  change ‖fourierReal (r m) k‖ ≤ _
  rw [fourierReal_tsum_cos (hs m)]
  calc
    _ ≤ ∑' x, |r m x| := (norm_tsum_le_tsum_norm ((hs m).of_nonneg_of_le (fun _ => norm_nonneg _) hb)).trans
      (((hs m).of_nonneg_of_le (fun _ => norm_nonneg _) hb).tsum_le_tsum hb (hs m))
    _ = (∑' x, pivotalRemainder p (m + 1) x).toReal := by
      simp only [hAbs, ENNReal.tsum_toReal_eq (fun x => ne_top_of_le_ne_top (hFin m) (ENNReal.le_tsum x))]
    _ ≤ _ := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hd m)) (hTotal m)

private theorem finite_fourier_of_spatial {p : ℝ} {g R : Sites → ℝ}
    (hτ : Summable (tau p)) (hg : Summable fun x => |g x|) (hR : Summable fun x => |R x|)
    (hSpatial : ∀ x, tau p x = g x + (20 * p) * conv (conv J (tau p)) g x + R x) (k : Frequency) :
    (1 - 20 * p * stepSymbol k * fourierReal g k) * fourierReal (tau p) k =
      fourierReal g k + fourierReal R k := by
  let q := conv J (tau p)
  have hτ' : Summable (fun x => |tau p x|) := by simpa only [abs_of_nonneg (tau_nonneg p _)] using hτ
  have hJ : Summable (fun x => |J x|) := by simpa only [abs_of_nonneg (J_nonneg _)] using J_summable
  have hq : Summable (fun x => |q x|) := by
    simpa only [q, abs_of_nonneg (conv_nonneg J_nonneg (tau_nonneg p) _)] using
      summable_conv J_summable hτ J_nonneg (tau_nonneg p)
  have hSum (f : Sites → ℝ) (hf : Summable (fun x => |f x|)) :
      Summable (fun x => (f x : ℂ) * character k x) :=
    (fourier_summable (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf) k).of_norm
  have hft : fourier (fun x => (tau p x : ℂ)) k - fourier (fun x => (g x : ℂ)) k -
      fourier (fun x => (R x : ℂ)) k = ↑(20 * p) * fourier (fun x => (conv q g x : ℂ)) k := by
    unfold fourier
    rw [← (hSum (tau p) hτ').tsum_sub (hSum g hg),
      ← ((hSum (tau p) hτ').sub (hSum g hg)).tsum_sub (hSum R hR), ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [hSpatial x]
    change (↑(g x + (20 * p) * conv q g x + R x) : ℂ) * character k x - _ - _ = _
    push_cast
    ring
  rw [fourierConvolution_proved _ _ hq hg, show q = conv J (tau p) from rfl,
    fourierConvolution_proved _ _ hJ hτ', fourier_of_even J_neg, fourier_of_even (tau_even p)] at hft
  have hRe := congrArg Complex.re hft
  simp only [← Complex.ofReal_mul, mul_assoc, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hRe
  change fourierReal (tau p) k - fourierReal g k - fourierReal R k =
    20 * (p * (stepSymbol k * (fourierReal (tau p) k * fourierReal g k))) at hRe
  linear_combination hRe

/-- [PROVED] The signed series of the classical pivotal terms gives the full critical
expansion once the finite-order identities, remainder comparison, initial second
moment, and fixed-order critical limits are supplied. The double series is dominated
by the common lattice majorant of BCHSS v1, (4.21) and (4.34). -/
theorem criticalExpansion_of_classicalTerms (hpc : pTwo < pc)
    (hIR : ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k)
    (hMajorant : (∑' nx : ℕ × Sites, diagramMajorant nx.1 nx.2) < ∞)
    (hDom : ∀ p : unitInterval, p ≤ criticalProbability → ∀ n x,
      pivotalCoefficient p n x ≤ diagramMajorant n x)
    (hCont : ∀ n x, Tendsto (fun i => (pivotalCoefficient (approachProbability hpc i) n x).toReal)
      atTop (𝓝 (pivotalCoefficient criticalProbability n x).toReal))
    (hSecond : Summable (fun x => normsq x * |coefficient criticalProbability x|))
    (hR : ∀ i m : ℕ, let p := approachProbability hpc i
      (∑' x, pivotalRemainder p (m + 1) x) ≤ ENNReal.ofReal (20 * (p : ℝ) * chi p) *
        (∑' x, pivotalCoefficient p (m + 1) x))
    (hFinite : ∀ i m x, let p := approachProbability hpc i
      let g := Hara.numerator (partialCoefficient p (m + 1))
      tau p x = g x + (20 * (p : ℝ)) * conv (conv J (tau p)) g x +
        (-1 : ℝ) ^ (m + 2) * (pivotalRemainder p (m + 1) x).toReal) :
    Hara.CriticalExpansion (coefficient criticalProbability) := by
  let p := approachProbability hpc
  let g (i : ℕ) := fourierReal (Hara.numerator (coefficient (p i)))
  have hSub (i : ℕ) : p i ≤ criticalProbability := (approachCritical_mem hpc i).2.le
  have hL := summable_majorant_columns hMajorant
  have hAbs (q : unitInterval) (hq : q ≤ criticalProbability) :=
    hL.of_nonneg_of_le (fun _ => abs_nonneg _) (coefficient_abs_le hMajorant (hDom q hq))
  have hg (i : ℕ) : Continuous (g i) := continuous_symbol (numerator_summable (hAbs _ (hSub i)))
  have hEq (i : ℕ) (k : Frequency) :
      (1 - 20 * (p i : ℝ) * stepSymbol k * g i k) * fourierReal (tau (p i)) k = g i k := by
    have hG := numerator_symbol_tendsto hL
      (fun m => partialCoefficient_abs_le hMajorant (hDom _ (hSub i)) (m + 1))
      (coefficient_abs_le hMajorant (hDom _ (hSub i)))
      (fun x => (partialCoefficient_tendsto hMajorant (hDom _ (hSub i)) x).comp (tendsto_add_atTop_nat 1)) k
    have hl := ((hG.const_mul (20 * (p i : ℝ) * stepSymbol k)).const_sub 1).mul_const
      (fourierReal (tau (p i)) k)
    obtain ⟨hRSum, hRlim⟩ := remainder_tendsto hMajorant (hDom _ (hSub i)) (hR i) k
    have hr := hG.add hRlim
    rw [add_zero] at hr
    refine tendsto_nhds_unique hl (hr.congr fun m => ?_)
    have hp := approachCritical_mem hpc i
    have hτ := subcritical_tau_summable ⟨pTwo_pos.trans_le hp.1, hp.2⟩
    have hPartial := hL.of_nonneg_of_le (fun _ => abs_nonneg _)
      (partialCoefficient_abs_le hMajorant (hDom _ (hSub i)) (m + 1))
    exact (finite_fourier_of_spatial hτ (numerator_summable hPartial) (hRSum m) (hFinite i m) k).symm
  have hG (k : Frequency) : Tendsto (fun i => g i k) atTop
      (𝓝 (fourierReal (Hara.numerator (coefficient criticalProbability)) k)) := by
    refine numerator_symbol_tendsto hL (fun i => coefficient_abs_le hMajorant (hDom _ (hSub i)))
      (coefficient_abs_le hMajorant (hDom _ le_rfl)) (fun x => ?_) k
    refine tendsto_tsum_of_dominated_convergence (summable_majorant_column hMajorant x)
      (fun n => (hCont n x).const_mul ((-1 : ℝ) ^ n)) (Eventually.of_forall fun i n => ?_)
    rw [show (-1 : ℝ) ^ n * (pivotalCoefficient (p i) n x).toReal = signedTerm (p i) n x from rfl,
      Real.norm_eq_abs, abs_signedTerm]
    exact ENNReal.toReal_mono (diagramMajorant_ne_top hMajorant n x) (hDom _ (hSub i) _ _)
  have hTerms : Summable (fun nx : ℕ × Sites => (pivotalCoefficient criticalProbability nx.1 nx.2).toReal) :=
    (ENNReal.summable_toReal hMajorant.ne).of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) fun nx =>
      ENNReal.toReal_mono (diagramMajorant_ne_top hMajorant _ _) (hDom _ le_rfl _ _)
  exact criticalExpansion_of_laceEquations hpc hIR (hAbs _ le_rfl) hSecond
    ⟨fun n x => (pivotalCoefficient criticalProbability n x).toReal, fun _ _ => ENNReal.toReal_nonneg,
      hTerms, fun _ => rfl⟩ g hg hEq hG

end MSF10.ClassicalLace
