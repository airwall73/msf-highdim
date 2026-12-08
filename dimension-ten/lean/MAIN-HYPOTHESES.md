# Hypotheses of the conditional dimension-ten theorem

[PROVED] The six rows list the arguments of `MSF10.main_of_hypotheses` in declaration order.
[Lean declaration](MSF10/MainTheorem.lean)

[PROVED] The assembly constructs the symmetric critical coefficient from the signed pivotal series.
The finite plain triangle and square come from the infrared bound, and `claim20_closing` gives the
finite weighted bubble and `H`-diagram. The intact ladder bounds from `classicalLace_ladders` and the
strict product bound from `classicalLace_smallness` give the rate `811 / 1000` for
`HaraCertifiedInput.markedEstimatesAtCertifiedRatio`. [Assembly](MSF10/ClassicalLaceAssembly.lean)
[Ladder proof](MSF10/ClassicalLaceDiagrams.lean) [Claim 20 proof](MSF10/Claim20Closing.lean)

| Argument | Claim and remaining proof | Estimated discharge | Report |
| --- | --- | --- | --- |
| `cert : NumericCertificate` | [NUMERICAL] The subcritical and critical enclosures computed by the checkers in `support/`. `noble_initial` and `noble_bins` give rational inequalities for the inverse, Fourier and moment comparisons at the pivot and in the five rows. | Numerical enclosures | [Certificate](MSF10/Numeric.lean), [Diagram ceilings](MSF10/NoBLETables.lean), [Quotient tables](MSF10/QuotientEnclosure.lean) |
| `noble : NoBLEIdentificationInput` | [PROPOSITION] For the event-defined coefficients, assume the comparisons with the five summable positive diagram series and the inverse bound at the pivot and on every admissible subcritical prefix. Assume a split agreeing with both event-defined symbols, with `FourierAt` at the pivot and both `FourierAt` and `MomentBounds` for the same split on each prefix. | Explicit literature input | [Input](MSF10/Inputs.lean), [Review](../review/codex-noble6.md), [Fitzner–van der Hofstad v2, §3 and Lemmas 4.3 and 5.2](https://arxiv.org/pdf/1506.07977v2#page=30), [Propositions 5.5–5.6](https://arxiv.org/pdf/1506.07977v2#page=53), [General method v2, Proposition 4.5](https://arxiv.org/pdf/1506.07969v2#page=39) |
| `bchss : BCHSSInput` | [PROPOSITION] Supply the lattice positive-sum bounds for a single forward or reverse ladder block of each type. | Literature input | [BCHSS v1, (4.45)–(4.47) and the reverse chain after (4.57)](https://arxiv.org/pdf/math/0401070v1#page=30) |
| `hara : HaraCertifiedInput` | [PROPOSITION] Extend `HaraInput` with the marked estimates for the signed critical pivotal series at rate `811 / 1000`. The new field covers pointwise exponents `1 < a < 10` and total moment weights `2 < β + γ` under the corresponding Hara premises. | The quantitative field is an explicit literature input. [PROVED] The two separated cuts and the remaining low exponent ranges are checked in Lean. | [Hara v3, Lemmas 1.7–1.8, §§3.4–3.5](https://arxiv.org/pdf/math-ph/0504021v3#page=32), [Marked estimates review](../review/codex-classicallace5.md) |
| `percolation : MSF.Highdim.paperLemPercolationInputs` | [PROPOSITION] Supply the near-critical one-arm, critical half-space, and finite-domain boundary-flux estimates under the released criterion's mean-field premise. | Open literature input | [Bai–Gu–Peres, claim-v0.1.0, Lemma 7](https://github.com/airwall73/msf-highdim/blob/claim-v0.1.0/paper/main.tex#L546-L564) |
| `meeting : MSF.Highdim.ForestMeetingInput` | [PROPOSITION] Supply the almost-sure equivalence between forest connectivity and meeting of the two invasions. | Open literature input | [Bai–Gu–Peres, claim-v0.1.0, Proposition 6, proof Step 3](https://github.com/airwall73/msf-highdim/blob/claim-v0.1.0/paper/main.tex#L513-L523) |

[PROPOSITION] The separate `claim19_proved` uses `classicalGreenEnclosures`. The four `green_I…`
fields of `NumericCertificate` contain coarser integral bounds. The assembly uses the certificate's
existing bounds on the critical triangles directly. [Green enclosures](MSF10/Statements.lean#L448)
[Numerical certificate](MSF10/Numeric.lean#L200)

[PROVED] The classical triangle comparisons in `claim19_proved` follow from the tight Green
enclosures and the following results.

- `alphaCompare_proved`: `τ_{p₂}^{*3}(x) ≤ α³ I₃(x)` for every `x`, from `p₂ < p_c` and
  `τ_{p₂} ≤ αG`. The three-fold real Green series is never needed — `econv_three_green` shows its
  `ENNReal` counterpart is `ofReal (cpow G 3)`, hence finite, and `summable_of_econv_ne_top` turns
  that into the real summability that `cpow_three_le_alpha_cpow_G` consumes;
- `openCompare_proved`: `T ≤ classicalOpenMajorant`, from the critical `l = 1` increment
  (`V_three_one_le_critical`, which carries the two-bond diagram the manuscript uses), the point
  comparison, `greenStep_le_unit` and `20 p_c ≤ 20 p₂ + δ`;
- `barCompare_of`: `B ≤ classicalBarMajorant`, split at the origin;
- both diagram bounds, the shell bound, the smallness comparisons and the arithmetic ceilings.

[PROVED] `continuationFourierHypotheses_of_identification` uses `NoBLEIdentificationInput` for
the two analytic enclosure statements and uses `noble_initial` and `noble_bins` for the rational
threshold comparisons. `NoBLE.DiagramBounds.positiveBounds` uses the inverse comparisons in
the same certificate fields to obtain `PositiveBounds`. [Fourier transfer](MSF10/FourierPackage.lean)
[Positive bounds](MSF10/Inputs.lean)

[PROVED] The continuation gives `pc < binEndpoint 5` after the initial and per-bin Fourier
improvements. `subcriticalBins_cover` then covers `[pTwo, pc)` by the five rational bins
intersected with that interval. The local improvements use the hypotheses of `BinBootstrap row p`,
which include `p < pc`. `NoBLEIdentificationInput.positiveBounds` obtains a row's `PositiveBounds`
at each `p` in the interval. [Continuation](MSF10/Bins.lean#L442) [Bin hypotheses](MSF10/Numeric.lean)
[Endpoint obstruction](../review/codex-noble3.md#positive-diagram-bounds)

[PROVED] The assembly obtains the critical asymptotic from `claim21_criticalAsymptotic`, using
Hara v3, Lemmas 1.7–1.9, (1.62), and Corollary 1.6. `claim22_proved` derives the mean-field
premise and transfers the released criterion's origin bounds to every pair of sites. The assembly
uses the same mean-field premise and literature inputs in the criterion for almost-sure
existence of infinitely many forest trees. [Lean declaration](MSF10/MainTheorem.lean)
[Claim 22 proof](MSF10/Claim22Transfer.lean) [Review](../review/codex-claim22.md)
[Hara v3, Corollary 1.6](https://arxiv.org/pdf/math-ph/0504021v3#page=9)
[Bai–Gu–Peres, claim-v0.1.0, Theorem 2](https://github.com/airwall73/msf-highdim/blob/claim-v0.1.0/paper/main.tex#L106)

[PROVED] The `claim21` cutoff is impossible at `η = 1` because `ContDiff ℝ ⊤` requires real
analyticity in the pinned Mathlib. The identity theorem forces a cutoff that vanishes near the
origin to vanish throughout the frequency space. [Review](../review/codex-claim21b.md)

[PROPOSITION] The separate summability-to-invasion proof of `claim18` still has probabilistic
obligations. [R4o](R4o-report.md#remaining-proof)
