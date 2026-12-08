import MSF10.NoBLEComparison

/-! Literature inputs and the identification of the dimension-ten NoBLE tables. -/

noncomputable section

namespace MSF10

open Set
open private pTwo_pos from MSF10.Bins

namespace NoBLE

open private step from MSF10.InputDefinitions

/-- [PROPOSITION] A positive diagram majorant at each order, with a rational
ceiling on the total of the diagram series. -/
def DiagramSeriesBound (terms : ℕ → ℝ) (ceiling : ℚ) : Prop :=
  ∃ diagrams : ℕ → ℝ, Summable diagrams ∧ (∑' n, diagrams n) ≤ (ceiling : ℝ) ∧
    ∀ n, 0 ≤ terms n ∧ terms n ≤ diagrams n

/-- [PROPOSITION] The five positive mass and moment comparisons for the normalized
event coefficients and the inverse comparison using the row's directed mass ceiling. -/
structure DiagramBounds (e : DiagramEnclosure) (p : ℝ) : Prop where
  mass : DiagramSeriesBound (fun n => ∑' x, (percolationCoefficients p).xi n x) e.mass
  moment : DiagramSeriesBound (fun n => ∑' x, normsq x * (percolationCoefficients p).xi n x) e.moment
  directedMass : ∀ ι, DiagramSeriesBound
    (fun n => ∑' x, (percolationCoefficients p).directedXi n ι x) e.directedMass
  directedMoment : ∀ ι, DiagramSeriesBound
    (fun n => ∑' x, normsq x * (percolationCoefficients p).directedXi n ι x) e.directedMoment
  directedShiftedMoment : ∀ ι, DiagramSeriesBound
    (fun n => ∑' x, normsq (x - step ι) * (percolationCoefficients p).directedXi n ι x)
    e.directedShiftedMoment
  inverseRatio : 20 * p * (e.directedMass : ℝ) / (1 - mu p) ≤ (e.inverseRatio : ℝ)

/-- [PROPOSITION] Both symbols of the spatial split agree with the alternating
event-defined series on the frequency box. -/
def AgreesWithSymbols (data : QuotientData) (p : ℝ) : Prop :=
  ∀ k ∈ torusBox, (data.F k : ℂ) = ((percolationCoefficients p).symbols p k).1 ∧
    (data.Φ k : ℂ) = ((percolationCoefficients p).symbols p k).2

private theorem DiagramSeriesBound.sum_le {terms : ℕ → ℝ} {ceiling : ℚ}
    (h : DiagramSeriesBound terms ceiling) : Summable terms ∧ (∑' n, terms n) ≤ (ceiling : ℝ) := by
  obtain ⟨diagrams, hsum, htotal, hterm⟩ := h
  have hle n := (hterm n).2
  have hterms := hsum.of_nonneg_of_le (fun n => (hterm n).1) hle
  exact ⟨hterms, (hterms.tsum_le_tsum hle hsum).trans htotal⟩

/-- [PROVED] The positive series comparisons and the rational inverse test
give `PositiveBounds` for the event coefficients. -/
theorem DiagramBounds.positiveBounds {e : DiagramEnclosure} {p : ℝ}
    (h : DiagramBounds e p) (hp : p ∈ Ioo (0 : ℝ) pc)
    (hMass : 0 ≤ e.directedMass) (hRatio : e.inverseRatio < 1) :
    (percolationCoefficients p).PositiveBounds p (e.directedMass : ℝ) := by
  refine (percolationCoefficients_positiveBounds_iff hp).mpr
    ⟨Rat.cast_nonneg.mpr hMass, h.inverseRatio.trans_lt (by
        simpa only [Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hRatio),
      h.mass.sum_le.1, h.moment.sum_le.1, fun ι => ?_⟩
  obtain ⟨hDirected, hTotal⟩ := (h.directedMass ι).sum_le
  exact ⟨hDirected, (h.directedMoment ι).sum_le.1, (h.directedShiftedMoment ι).sum_le.1, hTotal⟩

end NoBLE

/-- [PROPOSITION] Literature input for the normalized event-defined NoBLE coefficients
on `[pTwo, pc)`, starting at `pTwo` and using the enclosures on every admissible
subcritical bin prefix. The positive diagram majorants include the directed
low-order mass bounds for orders zero and one of Fitzner–van der Hofstad,
arXiv:1506.07977v2, §3 and Lemmas 4.3 and 5.2. For orders `N ≥ 2` they use
Propositions 5.5–5.6 with the dimension-ten diagram estimates. The spatial split
uses §3.4 and the general method, arXiv:1506.07969v2, (4.17)–(4.25),
Proposition 4.5(ii) and Appendix D. This input supplies the analytic identification
with the diagram and quotient tables. The rational endpoints are numeric enclosures. -/
structure NoBLEIdentificationInput : Prop where
  /-- [PROPOSITION] The positive diagram comparisons and identified Fourier split at `pTwo`. -/
  initial : (∀ i, box pTwo i < initialWeightCaps i) →
    (∀ i, box pTwo i ≤ tightInitialWeightCaps i) →
    NoBLE.DiagramBounds NoBLE.initialDiagramEnclosure pTwo ∧
    ∃ data : QuotientData, initialQuotientEnclosure.FourierAt data pTwo ∧
      NoBLE.AgreesWithSymbols data pTwo
  /-- [PROPOSITION] The positive diagram comparisons and the same split's Fourier
and moment enclosures on each subcritical prefix. -/
  bins : ∀ row p, BinBootstrap row p →
    NoBLE.DiagramBounds (NoBLE.binDiagramEnclosure row) p ∧
    ∃ data : QuotientData,
      (binQuotientEnclosure row).FourierAt data p ∧ (binQuotientEnclosure row).MomentBounds data ∧
      NoBLE.AgreesWithSymbols data p

/-- [PROVED] The initial Fourier statement in the identification input. -/
theorem NoBLEIdentificationInput.initial_fourier (input : NoBLEIdentificationInput)
    (hCaps : ∀ i, box pTwo i < initialWeightCaps i)
    (hTight : ∀ i, box pTwo i ≤ tightInitialWeightCaps i) :
    ∃ data : QuotientData, initialQuotientEnclosure.FourierAt data pTwo :=
  (input.initial hCaps hTight).2.imp fun _ h => h.1

/-- [PROVED] The Fourier and moment statements on a subcritical bin prefix. -/
theorem NoBLEIdentificationInput.bin_fourier (input : NoBLEIdentificationInput)
    (row : Fin 5) (p : ℝ) (h : BinBootstrap row p) :
    ∃ data : QuotientData,
      (binQuotientEnclosure row).FourierAt data p ∧ (binQuotientEnclosure row).MomentBounds data :=
  (input.bins row p h).2.imp fun _ hData => ⟨hData.1, hData.2.1⟩

/-- [PROVED] The event coefficients satisfy `PositiveBounds` at the pivot
using the initial diagram comparisons and the rational inverse test. -/
theorem NoBLEIdentificationInput.initial_positiveBounds (input : NoBLEIdentificationInput)
    (cert : NumericCertificate) : (NoBLE.percolationCoefficients pTwo).PositiveBounds pTwo
      (NoBLE.initialDiagramEnclosure.directedMass : ℝ) :=
  (input.initial cert.initial_caps (initial_box_tight_caps cert)).1.positiveBounds
    ⟨pTwo_pos, claim05_proved.2.2⟩ cert.noble_initial.1 cert.noble_initial.2.1

/-- [PROVED] The event coefficients satisfy `PositiveBounds` on every admissible
subcritical bin prefix using the row's comparisons and rational inverse test. -/
theorem NoBLEIdentificationInput.bin_positiveBounds (input : NoBLEIdentificationInput)
    (cert : NumericCertificate) {row : Fin 5} {p : ℝ} (h : BinBootstrap row p) :
    (NoBLE.percolationCoefficients p).PositiveBounds p (NoBLE.binDiagramEnclosure row).directedMass :=
  (input.bins row p h).1.positiveBounds ⟨pTwo_pos.trans_le h.1.2.1, h.1.2.2⟩
    (cert.noble_bins row).1 (cert.noble_bins row).2.1

end MSF10
