import MSF10.Bins
import MSF10.InitialWeightIdentities
import MSF10.Inputs

/-! The transfer from NoBLE coefficient enclosures to the continuation hypotheses. -/

noncomputable section

namespace MSF10

open Set
open scoped Classical

open private binEndpoint_lower binEndpoint_mono binEndpoint_zero binFourierCap_bound binFourierCap_mono
  binImproved_lt_assumed bin_row_bounds mem_some_bin pTwo_pos from MSF10.Bins
open private binStartCaps from MSF10.Numeric
open private fourier_difference_le fourierReal_zero_kernel zero_mem_torusBox
  from MSF10.BootstrapContinuity
open private abs_stepSymbol_le_one from MSF10.OdeBlock
open private green_nonneg from MSF10.Continuation

/-- [PROPOSITION] The Fourier improvements required by the five bins in `claim16`,
and the uniform quotient estimates required by the summability argument in `claim17`. -/
structure ContinuationFourierHypotheses : Prop where
  initial : F2 pTwo < 1126388 / 10^6
  improve : ∀ row p, BinBootstrap row p → F2 p ≤ binImproved row 1
  quotient : ∃ (coefficients : ℝ → QuotientData) (majorants : QuotientMajorants) (m : ℝ),
    0 < m ∧ ∀ p ∈ Ico pTwo pc, (coefficients p).ValidAt majorants p ∧
      ∀ k ∈ torusBox, m ≤ (coefficients p).Φ k

/-- [PROVED] A split of the limiting NoBLE symbols inherits the Fourier equation from
Fitzner–van der Hofstad v2, Proposition 2.1, §3 and (2.29), through the existing limit input.
The positive bounds include the geometric inverse condition of the general method v2,
Assumption 4.3 and Proposition 4.5. -/
theorem NoBLE.Coefficients.fourierEquationAt_of_symbols
    (input : NoBLEExpansionInput) {p I : ℝ} (hp : p ∈ Ico pTwo pc)
    {c : NoBLE.Coefficients} (hfinite : c.FiniteExpansion p) (hpositive : c.PositiveBounds p I)
    {data : QuotientData} (hsymbols : ∀ k ∈ torusBox,
      (data.F k : ℂ) = (c.symbols p k).1 ∧ (data.Φ k : ℂ) = (c.symbols p k).2) :
    data.FourierEquationAt p := by
  have hp' : p ∈ Ioo (0 : ℝ) pc := ⟨pTwo_pos.trans_le hp.1, hp.2⟩
  have hτ := subcritical_tau_summable hp'
  obtain ⟨_, _, _, _, _, witness, _, heq, _, _, hwitness⟩ :=
    input.limitExpansion p hp' c I hτ hfinite hpositive
  intro k hk
  have hF : data.F k = witness.F k :=
    Complex.ofReal_injective ((hsymbols k hk).1.trans (hwitness k hk).1.symm)
  have hΦ : data.Φ k = witness.Φ k :=
    Complex.ofReal_injective ((hsymbols k hk).2.trans (hwitness k hk).2.symm)
  rw [hF, hΦ]
  exact heq k hk

private theorem QuotientEnclosure.numerator_bounds {e : QuotientEnclosure}
    {data : QuotientData} {p : ℝ} (h : e.FourierAt data p) (k : Frequency) :
    e.numeratorLower ≤ data.Φ k ∧ data.Φ k ≤ e.numeratorUpper := by
  have hstep : |data.stepΦ * stepSymbol k| ≤ e.b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_stepSymbol_le_one k)).trans h.stepΦAbs
  have hrem := fourier_difference_le (g := fun _ => 0) h.summableΦ (by simp) k
  simp only [fourierReal_zero_kernel, sub_zero] at hrem
  have hrem' := abs_le.mp (hrem.trans h.remainderΦMass)
  rw [(h.split k).2]
  have hlo := h.constantΦLower
  have hhi := h.constantΦUpper
  unfold numeratorLower numeratorUpper
  constructor <;> linarith only [hlo, hhi, (abs_le.mp hstep).1, (abs_le.mp hstep).2, hrem'.1, hrem'.2]

private theorem QuotientEnclosure.fourier_bounds {e : QuotientEnclosure}
    {data : QuotientData} {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc)
    (h : e.FourierAt data p) (hgap : 0 < e.gap) (hm : 0 < e.numeratorLower) :
    F2 p ≤ e.fourierCap ∧
      (∀ k ∈ torusBox, fourierReal (tau p) k = data.Φ k / (1 - data.F k) ∧
        |data.Φ k| ≤ e.numeratorUpper) ∧
      ∀ k ∈ torusBox, k ≠ 0 →
        0 < (1 - data.F k)⁻¹ ∧ (1 - data.F k)⁻¹ ≤ e.gap⁻¹ * greenSymbol k := by
  have hpos (k : Frequency) : 0 < data.Φ k := hm.trans_le (numerator_bounds h k).1
  have hcap (k : Frequency) : |data.Φ k| ≤ e.numeratorUpper := by
    rw [abs_of_pos (hpos k)]
    exact (numerator_bounds h k).2
  obtain ⟨_, _, _, hquot, hF2, hinv⟩ :=
    claim15_proved p hp (subcritical_tau_summable hp) data e.aMinus e.sMinus
      h.split h.equation h.summableΦ h.stepFLower hgap h.remainderFDifference (fun k _ => hpos k)
  have hsup : sSup ((fun k => |data.Φ k|) '' torusBox) ≤ e.numeratorUpper := by
    apply csSup_le (Nonempty.image _ ⟨0, zero_mem_torusBox⟩)
    rintro _ ⟨k, _, rfl⟩
    exact hcap k
  refine ⟨hF2.trans (div_le_div_of_nonneg_right hsup (mul_nonneg ?_ hgap.le)),
    fun k hk => ⟨(hquot k hk).1, hcap k⟩, hinv⟩
  norm_num [alpha]

private theorem initial_fourier_of_quotient_inequalities {data : QuotientData}
    (h : initialQuotientEnclosure.FourierAt data pTwo)
    (hgap : 0 < initialQuotientTable.gap) (hm : 0 < initialQuotientTable.numeratorLower)
    (hcap : initialQuotientTable.fourierCap < 1126388 / 10^6) : F2 pTwo < 1126388 / 10^6 := by
  have hgap : 0 < initialQuotientEnclosure.gap := by
    rw [initialQuotientEnclosure, ← QuotientEnclosure.cast_gap]
    exact Rat.cast_pos.mpr hgap
  have hm : 0 < initialQuotientEnclosure.numeratorLower := by
    rw [initialQuotientEnclosure, ← QuotientEnclosure.cast_numeratorLower]
    exact Rat.cast_pos.mpr hm
  refine (QuotientEnclosure.fourier_bounds ⟨pTwo_pos, claim05_proved.2.2⟩ h hgap hm).1.trans_lt ?_
  rw [initialQuotientEnclosure, ← QuotientEnclosure.cast_fourierCap]
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using (Rat.cast_lt (K := ℝ)).mpr hcap

/-- [PROVED] The signed coefficient comparisons at `pTwo` give the stronger Fourier
threshold used to start the five-bin induction. -/
theorem initial_fourier_of_quotient_enclosure {data : QuotientData}
    (h : initialQuotientEnclosure.FourierAt data pTwo) : F2 pTwo < 1126388 / 10^6 := by
  apply initial_fourier_of_quotient_inequalities h <;>
    norm_num [initialQuotientTable, notebookEnclosure, QuotientEnclosure.gap,
      QuotientEnclosure.numeratorLower, QuotientEnclosure.numeratorUpper, QuotientEnclosure.fourierCap]

/-- [PROVED] The starting Fourier bound used in the bins gives the Fourier conjunct
of `claim06`. The weighted Green identities and certificate supply its other conjuncts. -/
theorem claim06_of_initial_fourier (input : GeneralizedNoBLEInput) (cert : NumericCertificate)
    (hinit : F2 pTwo < 1126388 / 10^6) : claim06 :=
  (claim06_iff_initial_fourier input cert).mpr (hinit.trans (by norm_num))

private def continuationMajorants : QuotientMajorants where
  L := alpha * (5 / 4)
  K := 100 / 89
  M := 103 / 100
  a := 107 / 100
  b := 1 / 500
  rF := 8 / 25
  rΦ := 1 / 4

private theorem bin_enclosure_arithmetic (cert : NumericCertificate) (row : Fin 5) :
    let e := binQuotientEnclosure row
    0 < e.aMinus ∧ 89 / 100 ≤ e.gap ∧ 969 / 1000 ≤ e.numeratorLower ∧
    e.fourierCap < binImproved row 1 ∧ e.numeratorUpper ≤ continuationMajorants.M ∧
    e.a ≤ continuationMajorants.a ∧ e.b ≤ continuationMajorants.b ∧
    e.rF ≤ continuationMajorants.rF ∧ e.rΦ ≤ continuationMajorants.rΦ := by
  obtain ⟨_, _, hstep, hgap, hnum, hcap, hM, ha, hb, hrF, hrΦ⟩ := cert.noble_bins row
  dsimp only [binQuotientEnclosure, binImproved, continuationMajorants]
  rw [← QuotientEnclosure.cast_gap, ← QuotientEnclosure.cast_numeratorLower,
    ← QuotientEnclosure.cast_numeratorUpper, ← QuotientEnclosure.cast_fourierCap]
  dsimp only [QuotientEnclosure.toReal]
  refine ⟨Rat.cast_pos.mpr hstep, ?_, ?_, Rat.cast_lt.mpr hcap, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hgap
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hnum
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hM
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr ha
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hb
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrF
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrΦ

/-- [PROVED] The numerical certificate gives six strict weighted improvements on
every admissible bin prefix. -/
theorem bin_weight_improvements (cert : NumericCertificate) {row : Fin 5} {p : ℝ}
    (h : BinBootstrap row p) : ∀ i : Fin 6, box p i < binImproved row i.succ.succ := by
  fin_cases row
  · exact cert.bin_1 p h
  · exact cert.bin_2 p h
  · exact cert.bin_3 p h
  · exact cert.bin_4 p h
  · exact cert.bin_5 p h

/-- [PROVED] The local quotient enclosure improves `F2` and the certificate improves
the six weighted slots on the same subcritical bin prefix. -/
theorem bin_improvement_of_quotient_enclosure (cert : NumericCertificate)
    {row : Fin 5} {p : ℝ} {data : QuotientData} (h : BinBootstrap row p)
    (hdata : (binQuotientEnclosure row).FourierAt data p) :
    F2 p < binImproved row 1 ∧ ∀ i : Fin 6, box p i < binImproved row i.succ.succ := by
  obtain ⟨_, hgap, hm, hcap, _⟩ := bin_enclosure_arithmetic cert row
  have hp : p ∈ Ioo (0 : ℝ) pc := ⟨pTwo_pos.trans_le h.1.2.1, h.1.2.2⟩
  have hf := (QuotientEnclosure.fourier_bounds hp hdata
    ((by norm_num : (0 : ℝ) < 89 / 100).trans_le hgap)
    ((by norm_num : (0 : ℝ) < 969 / 1000).trans_le hm)).1
  exact ⟨hf.trans_lt hcap, bin_weight_improvements cert h⟩

private theorem bin_validAt (cert : NumericCertificate) {row : Fin 5} {p : ℝ} {data : QuotientData}
    (hp : p ∈ Ico pTwo pc) (hdata : (binQuotientEnclosure row).FourierAt data p)
    (hmom : (binQuotientEnclosure row).MomentBounds data) :
    data.ValidAt continuationMajorants p ∧ ∀ k ∈ torusBox, 969 / 1000 ≤ data.Φ k := by
  obtain ⟨hstep, hgap, hm, hcap, hM, ha, hb, hrF, hrΦ⟩ := bin_enclosure_arithmetic cert row
  have hp' : p ∈ Ioo (0 : ℝ) pc := ⟨pTwo_pos.trans_le hp.1, hp.2⟩
  have hgap₀ : (0 : ℝ) < 89 / 100 := by norm_num
  obtain ⟨hf, hquot, hinv⟩ := QuotientEnclosure.fourier_bounds hp' hdata (hgap₀.trans_le hgap)
    ((by norm_num : (0 : ℝ) < 969 / 1000).trans_le hm)
  have hF2 : F2 p ≤ 5 / 4 :=
    (hf.trans hcap.le).trans ((binImproved_lt_assumed row 1).le.trans (binFourierCap_bound row))
  have hτ := subcritical_tau_summable hp'
  have hIR := infraredBound_of_F2_le hτ hF2
  have hK : (binQuotientEnclosure row).gap⁻¹ ≤ continuationMajorants.K :=
    (inv_anti₀ hgap₀ hgap).trans_eq (by norm_num [continuationMajorants])
  refine ⟨⟨?_, hdata.stepΦAbs.trans hb, ?_, ?_, hdata.split, ?_, ?_⟩,
    fun k _ => hm.trans (QuotientEnclosure.numerator_bounds hdata k).1⟩
  · rw [abs_of_nonneg (hstep.le.trans hdata.stepFLower)]
    exact hmom.stepFUpper.trans ha
  · exact ⟨hmom.remainderF.1, hmom.remainderF.2.1, hmom.remainderF.2.2.trans hrF⟩
  · exact ⟨hmom.remainderΦ.1, hmom.remainderΦ.2.1, hmom.remainderΦ.2.2.trans hrΦ⟩
  · intro k hk
    exact ⟨(hquot k hk).1, (hquot k hk).2.trans hM⟩
  · intro k hk hk₀
    have hd := hinv k hk hk₀
    exact ⟨tau_fourier_nonneg hτ k, hIR k hk hk₀, hd.1,
      hd.2.trans (mul_le_mul_of_nonneg_right hK (green_nonneg k))⟩

private theorem binBootstrap_of_continuation (cert : NumericCertificate)
    (hinit : F2 pTwo < 1126388 / 10^6)
    (hfourier : ∀ row p, BinBootstrap row p → F2 p ≤ binImproved row 1)
    {row : Fin 5} {p : ℝ}
    (hp : p ∈ Icc (binEndpoint row.val) (binEndpoint (row.val + 1)) ∩ Ico pTwo pc) :
    BinBootstrap row p := by
  have hbounds := bin_row_bounds (claim02_proved subcriticalSharpnessInput_proved) cert hinit hfourier
  refine ⟨hp, ?_, ?_, ?_⟩
  · cases row using Fin.cases with
    | zero =>
      simpa only [binStartCaps, Fin.cases_zero, Fin.val_zero, binEndpoint_zero] using
        fun i => (cert.initial_caps i).le
    | succ r =>
      have ha : binEndpoint (r.castSucc.val + 1) ∈ Ico pTwo pc :=
        ⟨binEndpoint_lower _, hp.1.1.trans_lt hp.2.2⟩
      have hb := right_mem_Icc.mpr (binEndpoint_mono (Nat.le_succ r.castSucc.val))
      intro i
      exact (hbounds r.castSucc _ ⟨hb, ha⟩ i.succ.succ).trans
        (binImproved_lt_assumed r.castSucc i.succ.succ).le
  · intro s hs i
    have hmem : s ∈ Icc (binEndpoint row.val) (binEndpoint (row.val + 1)) ∩ Ico pTwo pc :=
      ⟨⟨hs.1, hs.2.trans hp.1.2⟩, (binEndpoint_lower _).trans hs.1, hs.2.trans_lt hp.2.2⟩
    exact (hbounds row s hmem i).trans (binImproved_lt_assumed row i).le
  · intro s hs
    obtain ⟨prev, hprev, hmem⟩ := mem_some_bin (n := row.val + 1)
      row.isLt (Nat.succ_pos _) ⟨hs.1, hs.2.trans hp.1.2⟩
    have hf := hbounds prev s ⟨hmem, hs.1, hs.2.trans_lt hp.2.2⟩ 1
    have hmono := binFourierCap_mono (show prev ≤ row from Nat.lt_succ_iff.mp hprev)
    exact (hf.trans (binImproved_lt_assumed prev 1).le).trans hmono

/-- [PROVED] Coefficient comparisons for the notebook split at the pivot and on
every admissible bin prefix suffice for all three Fourier hypotheses. The five-bin
proof gives coverage of `[pTwo, pc)`, where a single set of majorants works for
the chosen quotient at each parameter. -/
theorem continuationFourierHypotheses_of_quotient_enclosures (cert : NumericCertificate)
    (initial : (∀ i, box pTwo i < initialWeightCaps i) →
      (∀ i, box pTwo i ≤ tightInitialWeightCaps i) →
      ∃ data : QuotientData, initialQuotientEnclosure.FourierAt data pTwo)
    (bins : ∀ row p, BinBootstrap row p → ∃ data : QuotientData,
      (binQuotientEnclosure row).FourierAt data p ∧ (binQuotientEnclosure row).MomentBounds data) :
    ContinuationFourierHypotheses := by
  obtain ⟨initialData, hinitialData⟩ := initial cert.initial_caps (initial_box_tight_caps cert)
  obtain ⟨_, _, hgap, hnum, hcap⟩ := cert.noble_initial
  have hinit := initial_fourier_of_quotient_inequalities hinitialData hgap hnum hcap
  have himprove (row p) (h : BinBootstrap row p) : F2 p ≤ binImproved row 1 := by
    obtain ⟨data, hdata, _⟩ := bins row p h
    exact (bin_improvement_of_quotient_enclosure cert h hdata).1.le
  obtain ⟨_, _, _, hLastBin, _, _⟩ :=
    claim16_of_fourier (claim02_proved subcriticalSharpnessInput_proved) cert hinit himprove
  have hlocal (p : ℝ) (hp : p ∈ Ico pTwo pc) : ∃ data : QuotientData,
      data.ValidAt continuationMajorants p ∧ ∀ k ∈ torusBox, 969 / 1000 ≤ data.Φ k := by
    obtain ⟨row, _, hrow⟩ := mem_some_bin (n := 5) (by decide) (by decide)
      ⟨hp.1, (hp.2.trans hLastBin).le⟩
    have hboot := binBootstrap_of_continuation cert hinit himprove ⟨hrow, hp⟩
    obtain ⟨data, hdata, hmom⟩ := bins row p hboot
    exact ⟨data, bin_validAt cert hp hdata hmom⟩
  let coefficients (p : ℝ) : QuotientData :=
    if hp : p ∈ Ico pTwo pc then (hlocal p hp).choose else initialData
  refine ⟨hinit, himprove, coefficients, continuationMajorants, 969 / 1000, by norm_num, ?_⟩
  intro p hp
  simpa only [coefficients, dite_eq_left hp] using (hlocal p hp).choose_spec

/-- [PROVED] The identification input and the rational comparisons in the certificate
give the three Fourier hypotheses for the continuation. -/
theorem continuationFourierHypotheses_of_identification (cert : NumericCertificate)
    (input : NoBLEIdentificationInput) :
    ContinuationFourierHypotheses :=
  continuationFourierHypotheses_of_quotient_enclosures cert input.initial_fourier input.bin_fourier

/-- [PROVED] Every parameter in `[pTwo, pc)` has a bin whose diagram comparisons
apply at that parameter. -/
theorem NoBLEIdentificationInput.diagramBounds (input : NoBLEIdentificationInput)
    (cert : NumericCertificate) {p : ℝ} (hp : p ∈ Ico pTwo pc) :
    ∃ row : Fin 5, NoBLE.DiagramBounds (NoBLE.binDiagramEnclosure row) p := by
  have fourier := continuationFourierHypotheses_of_identification cert input
  have h16 := claim16_of_fourier
    (claim02_proved subcriticalSharpnessInput_proved) cert fourier.initial fourier.improve
  rw [← NoBLE.subcriticalBins_cover h16] at hp
  obtain ⟨row, hrow⟩ := mem_iUnion.mp hp
  have hboot := binBootstrap_of_continuation cert fourier.initial fourier.improve hrow
  exact ⟨row, (input.bins row p hboot).1⟩

/-- [PROVED] The positive diagram bounds give `PositiveBounds` throughout `[pTwo, pc)`. -/
theorem NoBLEIdentificationInput.positiveBounds (input : NoBLEIdentificationInput)
    (cert : NumericCertificate) {p : ℝ} (hp : p ∈ Ico pTwo pc) :
    ∃ row : Fin 5, (NoBLE.percolationCoefficients p).PositiveBounds p
      (NoBLE.binDiagramEnclosure row).directedMass := by
  obtain ⟨row, h⟩ := input.diagramBounds cert hp
  exact ⟨row, h.positiveBounds ⟨pTwo_pos.trans_le hp.1, hp.2⟩
    (cert.noble_bins row).1 (cert.noble_bins row).2.1⟩

end MSF10
