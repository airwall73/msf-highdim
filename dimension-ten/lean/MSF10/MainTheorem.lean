import MSF10.FourierPackage
import MSF10.ClassicalTriangle
import MSF10.TwoBond
import MSF10.CriticalPassage
import MSF10.Claim20Arithmetic
import MSF10.ClassicalLaceAssembly
import MSF10.Claim21Regularity
import MSF10.Claim22Transfer
import MSF10.FiniteSource
import MSF.Highdim.MainTheorem

/-! Conditional assembly of `thm:dimension-ten` in the Dec6 manuscript. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open WP2 (Site)
open scoped Classical ENNReal Topology

open private forestAdj infinitelyManyTrees from MSF.Highdim.StatementsA
open private nearestLabels nearestLabels_preserving from MSF10.FiniteSource
open private nearestForestConnected_iff piInv_eq_nearestProb tauF_eq_nearestProb
  from MSF10.Claim22Transfer
open private bin_row_bounds binFourierCap_bound binImproved_lt_assumed mem_some_bin pTwo_pos
  from MSF10.Bins
open private normsq_nonneg tau_moment V_moment V_nonneg w2_nonneg moment_of_nonneg
  integrable_green_power integrable_cos_mul inverseFourier_real_eq from MSF10.Continuation
open private approachCritical approachCritical_mem approachCritical_mono approachCritical_tendsto
  tau_tendsto_critical from MSF10.Summability
open private ae_mem_torus_punctured econv econv_comm econv_assoc econv_ofReal econv_delta_right
  cpow_summable cpow_fourier fourier_of_even summable_conv J_nonneg J_summable J_sum conv_comm
  from MSF10.OdeBlock
open private spreadLaw_probability from MSF.Highdim.ProofForestLower
open private tau_nonneg tau_param_mono from MSF10.Subcritical
open private criticalSquareSup from MSF10.Statements
open private triangleWithLastLeg from MSF10.InputDefinitions

attribute [local instance] spreadLaw_probability

/-- [PROPOSITION] The four assertions of `thm:dimension-ten`. The law is the product
law of uniform continuous edge labels, and `latticeNorm` is the Euclidean norm. -/
def paperThmD10 : Prop :=
  infinitelyManyTrees dd 1 ∧
  (∃ a : ℝ, 0 < a ∧ Tendsto (fun z : Site dd => tau pc z / latticeNorm z ^ (-8 : ℤ))
    (cocompact (Site dd)) (𝓝 a)) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y : Site dd,
    c * (1 + latticeNorm (y - x)) ^ (-6 : ℤ) ≤ piInv x y ∧
    piInv x y ≤ C * (1 + latticeNorm (y - x)) ^ (-6 : ℤ)) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y : Site dd,
    c * (1 + latticeNorm (y - x)) ^ (-4 : ℤ) ≤ tauF x y ∧
    tauF x y ≤ C * (1 + latticeNorm (y - x)) ^ (-4 : ℤ))

private theorem infinitelyManyTrees_of_nearest
    (h : ∀ᵐ ω ∂WP2.law dd, ∀ m : ℕ, ∃ seeds : Fin m → Site dd,
      ∀ i j, i ≠ j → ¬ WP2.connected univ (WP2.forest ω) (seeds i) (seeds j)) :
    infinitelyManyTrees dd 1 := by
  unfold infinitelyManyTrees
  filter_upwards [nearestLabels_preserving.quasiMeasurePreserving.ae h] with ω hω
  intro m
  obtain ⟨seeds, hseeds⟩ := hω m
  exact ⟨seeds, fun i j hij hc => hseeds i j hij ((nearestForestConnected_iff ω _ _).mpr hc)⟩

private theorem criticalAsymptotic_ratio (h : criticalAsymptotic) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun z : Site dd => tau pc z / latticeNorm z ^ (-8 : ℤ))
      (cocompact (Site dd)) (𝓝 a) := by
  obtain ⟨a, ha, hlimit⟩ := h
  refine ⟨a, ha, ?_⟩
  rw [cocompact_eq_cofinite]
  have hsq (z : Site dd) : latticeNorm z ^ 2 = normsq z :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  convert hlimit using 1
  funext z
  rw [zpow_neg, div_inv_eq_mul]
  change tau pc z * latticeNorm z ^ (8 : ℕ) = _
  rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, hsq]

private theorem bounded_F3_of_box
    (hBox : ∀ p ∈ Ico pTwo pc, ∀ i, box p i ≤ 1) :
    BddAbove (range fun p : Ico pTwo pc => F3 p.val (fun _ => 1)) := by
  refine ⟨1, ?_⟩
  rintro v ⟨⟨p, hp⟩, rfl⟩
  have hp' : p ∈ Ico (0 : ℝ) pc := ⟨pTwo_pos.le.trans hp.1, hp.2⟩
  have hWeight := (moment_of_nonneg (tau_moment hp') (tau_nonneg p)).2
  have hFar (n l : ℕ) (hCap : offOriginSup (W p n l) ≤ 1) :
      sSup (W p n l '' {x | 1 < normsq x}) ≤ 1 := by
    have hSum := summable_conv (moment_of_nonneg (V_moment hp' n l) (V_nonneg p n l)).1
      hWeight (V_nonneg p n l) (w2_nonneg p)
    have hNonneg (x : Site dd) : 0 ≤ W p n l x :=
      tsum_nonneg fun _ => mul_nonneg (V_nonneg p n l _) (w2_nonneg p _)
    have hBound : BddAbove (W p n l '' ({0}ᶜ : Set (Site dd))) := by
      refine ⟨∑' x, W p n l x, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      exact hSum.le_tsum x fun y _ => hNonneg y
    apply Real.sSup_le _ zero_le_one
    rintro _ ⟨x, hx, rfl⟩
    have hne : x ∈ ({0}ᶜ : Set (Site dd)) := by
      intro hz
      have he : x = 0 := hz
      norm_num [he, normsq] at hx
    exact (le_csSup hBound (mem_image_of_mem _ hne)).trans hCap
  unfold F3
  apply csSup_le (range_nonempty _)
  rintro _ ⟨i, rfl⟩
  simp only [div_one]
  fin_cases i
  · exact hBox p hp 0
  · exact hFar 0 0 (hBox p hp 1)
  · exact hFar 1 0 (hBox p hp 2)
  · exact hFar 1 1 (hBox p hp 3)
  · exact hFar 1 2 (hBox p hp 4)
  · exact hFar 1 3 (hBox p hp 5)

private theorem critical_power_le {n : ℕ} (hn : n ≤ 4) (hpc : pTwo < pc)
    (hIR : ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k) (x : Site dd) :
    positivePower pc n x ≤ ENNReal.ofReal (((5 / 4) * alpha) ^ n * torusIntegral (fun k => greenSymbol k ^ n)) := by
  rw [positivePower_critical hpc, iSup_apply]
  refine iSup_le fun i => ?_
  have hp := approachCritical_mem hpc i
  have hτ := subcritical_tau_summable ⟨pTwo_pos.trans_le hp.1, hp.2⟩
  rw [positivePower_of_summable hτ, Function.comp_apply]
  exact ENNReal.ofReal_le_ofReal (subcritical_power_le hτ hn (hIR _ hp) x)

private theorem triangleWithLastLeg_eq (p : ℝ) (last : Site dd → ℝ≥0∞) :
    triangleWithLastLeg p last = ⨆ a, econv (positivePower p 2) last a := by
  rw [triangleWithLastLeg]
  congr 1
  funext a
  rw [econv_comm (positivePower p 2) last]
  change _ = econv last (econv (positivePower p 1) (ENNReal.ofReal ∘ tau p)) a
  simp only [positivePower_one, econv, Function.comp_apply]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro y
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun x => by ac_rfl

private theorem criticalSquareSup_eq : criticalSquareSup = ⨆ a, positivePower pc 4 a := by
  let f := ENNReal.ofReal ∘ tau pc
  have he : positivePower pc 4 = econv f (econv f (econv f f)) := by
    change econv (econv (econv (positivePower pc 1) f) f) f = _
    simp only [positivePower_one, f, econv_assoc]
  simp only [criticalSquareSup, he, econv, Function.comp_apply, f]
  congr 1
  funext a
  conv_lhs =>
    rw [ENNReal.tsum_comm]
    enter [1, y]
    rw [ENNReal.tsum_comm]
  rw [ENNReal.tsum_comm]
  simp_rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun z => tsum_congr fun y => tsum_congr fun x => by ac_rfl

private theorem criticalDiagram_finite (hpc : pTwo < pc)
    (hIR : ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k) :
    BCHSS.plainTriangle pc < ∞ ∧ BCHSS.openTriangle pc < ∞ ∧ criticalSquareSup < ∞ := by
  let C (n : ℕ) := ENNReal.ofReal (((5 / 4) * alpha) ^ n * torusIntegral (fun k => greenSymbol k ^ n))
  have h3 (a : Site dd) : positivePower pc 3 a ≤ C 3 := critical_power_le (by decide) hpc hIR a
  have h4 (a : Site dd) : positivePower pc 4 a ≤ C 4 := critical_power_le (by decide) hpc hIR a
  have hFinite (n : ℕ) : C n < ∞ := ENNReal.ofReal_lt_top
  refine ⟨?_, ?_, ?_⟩
  · rw [BCHSS.plainTriangle, triangleWithLastLeg_eq]
    exact (iSup_le h3).trans_lt (hFinite 3)
  · let step := ENNReal.ofReal ∘ J
    let b := ENNReal.ofReal (20 * pc)
    have hStep (z : Site dd) : ENNReal.ofReal (20 * pc * conv J (tau pc) z) =
        b * econv (ENNReal.ofReal ∘ tau pc) step z := by
      rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (pTwo_pos.le.trans hpc.le)), conv_comm J]
      congr 1
      rw [conv, econv, ENNReal.ofReal_tsum_of_nonneg (fun t => mul_nonneg (tau_nonneg pc _) (J_nonneg t))]
      · simp_rw [step, Function.comp_apply, ENNReal.ofReal_mul (tau_nonneg pc _)]
      · exact J_summable.of_nonneg_of_le (fun t => mul_nonneg (tau_nonneg pc _) (J_nonneg t))
          (fun t => mul_le_of_le_one_left (J_nonneg t) measureReal_le_one)
    rw [BCHSS.openTriangle, triangleWithLastLeg_eq]
    simp_rw [hStep]
    have hMass : (∑' z, step z) = 1 := by
      rw [show (∑' z, step z) = ENNReal.ofReal (∑' z, J z) from
        (ENNReal.ofReal_tsum_of_nonneg J_nonneg J_summable).symm, J_sum, ENNReal.ofReal_one]
    suffices h : (⨆ a, econv (positivePower pc 2)
        (fun z => b * econv (ENNReal.ofReal ∘ tau pc) step z) a) ≤ b * C 3 from
      h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFinite 3))
    apply iSup_le
    intro a
    have he (f g : Site dd → ℝ≥0∞) : econv f (fun z => b * g z) a = b * econv f g a := by
      simp only [econv, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun z => mul_left_comm _ _ _
    rw [he, ← econv_assoc]
    refine mul_le_mul' le_rfl ?_
    change (∑' z, positivePower pc 3 (a - z) * step z) ≤ C 3
    calc
      _ ≤ ∑' z, C 3 * step z := ENNReal.tsum_le_tsum fun z => mul_le_mul' (h3 (a - z)) le_rfl
      _ = C 3 := by rw [ENNReal.tsum_mul_left, hMass, mul_one]
  · rw [criticalSquareSup_eq]
    exact (iSup_le h4).trans_lt (hFinite 4)

/-- [PROVED] The four assertions of `thm:dimension-ten` follow from the numerical
certificate and the literature inputs. The NoBLE identification supplies the
subcritical Fourier comparisons. The critical coefficient is the signed pivotal
series, with the remaining marked estimates supplied at the certified ladder ratio. -/
theorem main_of_hypotheses (cert : NumericCertificate) (noble : NoBLEIdentificationInput)
    (bchss : BCHSSInput) (hara : HaraCertifiedInput)
    (percolation : MSF.Highdim.paperLemPercolationInputs)
    (meeting : MSF.Highdim.ForestMeetingInput) : paperThmD10 := by
  have fourier := continuationFourierHypotheses_of_identification cert noble
  -- Claim 16 gives the critical window.
  have h02 := claim02_proved subcriticalSharpnessInput_proved
  have h16 := claim16_of_fourier h02 cert fourier.initial fourier.improve
  obtain ⟨hpc, _⟩ := critical_window_of_claim16 h16
  obtain ⟨_, _, _, hLastBin, _, _⟩ := h16

  -- The §5 bin estimates give the uniform infrared and weighted bounds.
  have hBin (p : ℝ) (hp : p ∈ Ico pTwo pc) : ∃ row : Fin 5,
      ∀ i, binValues p i ≤ binImproved row i := by
    obtain ⟨row, _, hrow⟩ := mem_some_bin (n := 5) (by decide) (by decide)
      ⟨hp.1, (hp.2.trans hLastBin).le⟩
    exact ⟨row, bin_row_bounds h02 cert fourier.initial fourier.improve row p ⟨hrow, hp⟩⟩
  have hIR (p : ℝ) (hp : p ∈ Ico pTwo pc) (k : Frequency) (hk : k ∈ torusBox) (hk₀ : k ≠ 0) :
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k := by
    obtain ⟨row, hrow⟩ := hBin p hp
    have hτ := subcritical_tau_summable ⟨pTwo_pos.trans_le hp.1, hp.2⟩
    have hF2 : F2 p ≤ 5 / 4 := (hrow 1).trans
      ((binImproved_lt_assumed row 1).le.trans (binFourierCap_bound row))
    simpa only [abs_of_nonneg (tau_fourier_nonneg hτ k), mul_comm alpha] using
      infraredBound_of_F2_le hτ hF2 k hk hk₀
  have hBox (p : ℝ) (hp : p ∈ Ico pTwo pc) (i : Fin 6) : box p i ≤ 1 := by
    obtain ⟨row, hrow⟩ := hBin p hp
    have hCap : binAssumed row i.succ.succ ≤ 1 := by
      fin_cases row <;> fin_cases i <;> norm_num [binAssumed]
    exact (hrow i.succ.succ).trans ((binImproved_lt_assumed row i.succ.succ).le.trans hCap)
  have hF3 := bounded_F3_of_box hBox

  -- The certificate and the diagram bounds assemble the signed pivotal series.
  obtain ⟨hPlain, hOpen, hSquare⟩ := criticalDiagram_finite hpc hIR
  have hLadders := classicalLace_ladders bchss hPlain hOpen
  obtain ⟨_, _, hBubble, _, hHdiagram⟩ :=
    claim20_closing hPlain (fun _ => 1) (fun _ => zero_lt_one) hpc hF3
  have hH := hHdiagram hSquare
  have coefficients := classicalLaceCoefficients_of_certified_marks hara hpc hPlain hSquare hBubble
  obtain ⟨lace, hExpansion, hMarked, hSymmetry⟩ :=
    coefficients hIR (classicalLace_smallness cert) hLadders hH

  -- The critical asymptotic gives the mean-field premise of the forest criterion.
  obtain ⟨_, hAsymptotic⟩ := claim21_criticalAsymptotic hara.toHaraInput hExpansion hMarked hH hSymmetry
  obtain ⟨hMF, _, hTransfer⟩ := claim22_proved hAsymptotic
  have hTrees := (MSF.Highdim.criterion_of_literature percolation meeting dd 1 hMF).2
  obtain ⟨c, C, hc, hcC, hBounds⟩ := hTransfer percolation meeting
  refine ⟨hTrees, criticalAsymptotic_ratio hAsymptotic, ⟨c, C, hc, hc.trans_le hcC, ?_⟩,
    ⟨c, C, hc, hc.trans_le hcC, ?_⟩⟩
  · intro x y
    simpa only [piInv_eq_nearestProb] using (hBounds x y).1
  · intro x y
    simpa only [tauF_eq_nearestProb] using (hBounds x y).2

end MSF10
