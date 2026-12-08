import MSF10.ClassicalLaceSecondMoment

/-! Assembly of the critical classical coefficient with the marked-diagram input. -/

noncomputable section

namespace MSF10

open Set
open WP2 (Site)
open scoped Classical ENNReal

open private criticalLadderMass criticalSquareSup from MSF10.Statements
open private criticalProbability from MSF10.ClassicalLaceSeries
open private ladderRatio ratio_le ratio_nonneg ρ from MSF10.ClassicalLaceSecondMoment

/-- [PROPOSITION] The remaining marked estimates for the actual signed pivotal
series at the certified ladder ratio. The pointwise argument is Hara v3,
Lemma 1.7, §3.5, (3.16) and Figure 5(d). The moment argument is Lemma 1.8(ii),
§3.4, (3.14)–(3.15). Their conclusions in the remaining exponent ranges
are assumed here at the concrete geometric rate `811 / 1000`. -/
structure HaraCertifiedInput : Prop extends HaraInput where
  /-- [PROPOSITION] The two ranges beyond the initial absolute second moment.
  The ladder premise is the bound in both directions after summing diagram types.
  The square is the unbarred version of the diagram used in Hara v3, §3.5. -/
  markedEstimatesAtCertifiedRatio :
    let lace := ClassicalLace.coefficient criticalProbability
    Hara.CriticalExpansion lace →
    (∀ reverse (a : Site dd × Site dd) (r : ℕ),
      criticalLadderMass reverse (List.replicate r none) a ≤ ρ ^ r) →
    Hara.bubble 2 0 < ∞ → Hara.hDiagram 2 < ∞ → criticalSquareSup < ∞ →
    (∀ a : ℝ, 1 < a → a < 10 →
      (∃ C : ℝ, 0 < C ∧ ∀ x, tau pc x ≤ C * max 1 (latticeNorm x) ^ (-a)) →
      ∃ C : ℝ, 0 < C ∧ ∀ x, x ≠ 0 → |lace x| ≤ C * max 1 (latticeNorm x) ^ (-2 * a)) ∧
    (∀ β γ : ℝ, 0 ≤ β → 0 ≤ γ → 2 < β + γ → Hara.bubble β γ < ∞ →
      Hara.triangle 0 γ < ∞ → Hara.hDiagram β < ∞ → Hara.Moment lace (β + γ))

/-- [PROVED] The signed pivotal series supplies the symmetric critical expansion.
Its second moment handles the low exponents and the certified marked-diagram input
handles the remaining exponents of Hara v3, Lemmas 1.7 and 1.8(ii). -/
theorem classicalLaceCoefficients_of_certified_marks (hara : HaraCertifiedInput) (hpc : pTwo < pc)
    (hPlain : BCHSS.plainTriangle pc < ∞) (hSquare : criticalSquareSup < ∞)
    (hBubble : Hara.bubble 2 0 < ∞) : ClassicalLaceCoefficients := by
  unfold ClassicalLaceCoefficients
  intro hIR
  dsimp only
  intro hSmall hLadders hH
  let lace := ClassicalLace.coefficient criticalProbability
  have hExpansion : Hara.CriticalExpansion lace :=
    ClassicalLace.criticalExpansion_of_classicalLace hpc hIR hPlain hBubble hH hSmall
      (hLadders false) (hLadders true)
  have hCertified (reverse : Bool) (a : Site dd × Site dd) (r : ℕ) :
      criticalLadderMass reverse (List.replicate r none) a ≤ ρ ^ r := by
    refine (hLadders reverse a r).trans ?_
    change ENNReal.ofReal (ladderRatio ^ r) ≤ ρ ^ r
    rw [ENNReal.ofReal_pow ratio_nonneg]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (ratio_le hSmall)) r
  obtain ⟨hDecay, hMoment⟩ :=
    hara.markedEstimatesAtCertifiedRatio hExpansion hCertified hBubble hH hSquare
  refine ⟨lace, hExpansion, ⟨?_, ?_⟩, ClassicalLace.coefficient_symmetric criticalProbability⟩
  · intro a _ ha hTau
    by_cases h : a ≤ 1
    · obtain ⟨C, hC, hBound⟩ := ClassicalLace.criticalExpansion_decay_le_one hExpansion h
      exact ⟨C, hC, fun x _ => hBound x⟩
    · exact hDecay a (lt_of_not_ge h) ha hTau
  · intro β γ hβ hγ hW hT hWeightedH
    by_cases h : β + γ ≤ 2
    · exact ClassicalLace.criticalExpansion_moment_le_two hExpansion ⟨add_nonneg hβ hγ, h⟩
    · exact hMoment β γ hβ hγ (lt_of_not_ge h) hW hT hWeightedH

end MSF10
