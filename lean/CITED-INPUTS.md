> Numbers, labels and line ranges in this file are those of the 2026-12-06 revision,
> the revision the formalization is stated against. The 2026-12-13 exposition rewrite,
> retained in the current 2026-12-29 revision, renumbers the results; the 2026-12-29
> revision also strengthens Theorem 1 (nearest-neighbour $d\ge 7$, citing Bai–Peres,
> `hexagon:2612.11418v2`), which this formalization does not yet reflect. See `README.md`
> for the correspondence.

# CITED-INPUTS — what this formalization rests on

Every numbered result of the manuscript is a theorem here: thirty-four of them, plus the
dependency skeleton and the collapsed composition. Nothing from the paper remains a
hypothesis. The inputs that survive are exactly the results the paper cites from the
literature.

`lake env lean MainAxioms.lean` prints the axiom profile of every entry point; each line
reports `propext`, `Classical.choice`, `Quot.sound` and nothing else. There is no `sorry`
and no `axiom` declaration in this tree.

Result numbers and line ranges below refer to the 2026-12-06 revision of `paper/main.tex`,
the revision the formalization is stated against (not the current numbering). See
`README.md` for how they differ from the current revision.

## The final statement

```lean
MSF.Highdim.main_of_literature :
  paperLemPercolationInputs → ForestMeetingInput →
  FitznerVanderHofstadInput → HaraVanderHofstadSladeInput → paperThmMain

MSF.Highdim.criterion_of_literature :
  paperLemPercolationInputs → ForestMeetingInput → paperThmCriterion
```

Theorem 1 and Theorem 2 as formalized here follow from these four inputs and from nothing
else. The 2026-12-29 manuscript strengthens Theorem 1 (nearest-neighbour $d\ge 7$) and
cites Bai–Peres, `hexagon:2612.11418v2`, for that extension; the Lean statements have not
been updated to it.

## The four literature inputs

| Input | Paper | What it supplies | Source |
|---|---|---|---|
| `FitznerVanderHofstadInput` | `thm:main` proof, lines 3042–3043 | `(eq:MF)` on `Z^d` for every `d ≥ 11` | Fitzner–van der Hofstad, *Mean-field behavior for nearest-neighbor percolation in d > 10*, arXiv:1506.07977v2, **Theorem 1.4** |
| `HaraVanderHofstadSladeInput` | `thm:main` proof, lines 3044–3047 | `(eq:MF)` on `G_d(R)` for every `d > 6` once `R ≥ R₀(d)` | Hara–van der Hofstad–Slade, *Critical two-point functions and the lace expansion for spread-out high-dimensional percolation and related models*, Definition 1.1 and the percolation case of **Theorem 1.2** |
| `paperLemPercolationInputs` (result 4) | 450–468, used at 470–497 | subcritical arm; finite-range half-space estimate; arbitrary-set pioneer flux bound; and, at `δ = 0`, almost-sure finiteness of critical clusters | Hutchcroft–Michta–Slade, *Ann. Probab.* **51** (2023), **Theorem 1.2**; Panis–Schapira, arXiv:2512.13624v2, **Theorem 1.4 (1.8)**; Panis–Schapira, arXiv:2605.30299v1, **Theorem 1.4** |
| `ForestMeetingInput` (inside result 8) | 655–663 | on `G_d(R)`, two seeds lie in one forest tree iff their invasion vertex sets meet | Alexander, *Ann. Probab.* **23** (1995), Prop. 2.1 and Thm 4.2(i),(iii); Lyons–Peres–Schramm, *Ann. Probab.* **34** (2006), Props. 3.3, 3.4, 3.5(c) |

## What each result consumes

Every numbered result is proved; this table records which of the inputs above each proof
actually touches. Eleven of the thirty-four need nothing at all.

| Result | Declaration | Inputs used |
|---|---|---|
| 3 `cor:volume` | `corVolume_proved` | 4, 7, forest meeting |
| 5 `lem:local` | `local_proved` | 4 |
| 6 `prop:point` | `propPoint_of_inputs` | 22, 9, 25, 26, 5 |
| 7 `lem:unused-labels` | `unusedLabels_proved` | none |
| 8 `prop:upper` | `propUpper_of_inputs` | 4, 6, 7, forest meeting |
| 9 `lem:exploration` | `exploration_proved` | none |
| 10 `lem:count-cap` | `lemCountCap` | none |
| 11 `lem:soft-far-hit` | `softFarHit_proved` | none |
| 12 `lem:reference-exits` | `referenceExits_proved` | none |
| 13 `lem:weak-escape` | `weakEscape_proved` | 12 |
| 14 `lem:target-many-edges` | `targetManyEdges_proved` | none |
| 15 `lem:target-few-edges` | `targetFewEdges_proved` | none |
| 16 `prop:prefix-transfer` | `prefixTransfer_of_inputs` | 13, 14, 15 |
| 17 `lem:local-tests` | `localTests_proved` | 4 |
| 18 `lem:target-density` | `targetDensity_proved` | 4, 17 |
| 19 `lem:capacity-volume` | `capacityVolume_of_prefixTransfer` | 16 |
| 20 `lem:flagged-cubes` | `flaggedCubes_proved` | none |
| 21 `lem:prefix-energy` | `prefixEnergy_of_inputs` | 4, 20 |
| 22 `prop:exact-moment` | `exactMoment_of_lemmas` | 16, 21, 18 |
| 23 `cor:prefix-energy` | `corPrefixEnergy_of_inputs` | 21, 22 |
| 24 `lem:cluster-tests` | `clusterTests_of_inputs` | 4, 22 |
| 25 `prop:prefix-radius` | `prefixRadius_of_inputs` | 4, 24, 22 |
| 26 `lem:dyadic-density` | `dyadicDensity_of_exploration_and_radius` | 9, 22, 25 |
| 27 `lem:completed-law` | `completedLaw_proved` | none |
| 28 `lem:completed-location` | `completedLocation_proved` | 4, 22 |
| 29 `lem:completed-prefix` | `completedPrefix_proved` | 4, 22 |
| 30 `lem:two-soft-sets` | `twoSoftSets_proved` | none |
| 31 `lem:one-soft-set` | `oneSoftSet_proved` | none |
| 32 `lem:competing` | `competing_of_percolationInputs` | 4 |
| 33 `prop:forest-lower` | `forestLower_of_inputs` | 4, 27–32 |
| 34 `prop:invasion-lower` | `invasionLower_of_inputs` | 4, 27, 28, 29, 31, 32 |

The skeleton is `criterion_of_upper_and_lowers` and `main_of_criterion`; the collapsed form
is `criterion_of_literature` and `main_of_literature`.

## Repairs made while formalizing

Three statements were stronger than the manuscript proves and were restricted to the
witnesses the paper constructs: `paperLemDyadicDensity` (26), `paperLemPrefixEnergy` (21),
`paperPropExactMoment` (22); the extension from a proved cutoff to a larger one is the
proved lemma `isVolumeExponent_two_extend_cutoff`. Four dependencies the statements left
implicit were added with their paper lines: 26 needs 25, 25 needs 22, 24 needs 22, and 6
needs 5 as well as 9 and 25.

These are recorded because a per-statement verification is supposed to catch exactly this
kind of defect: a statement that quietly assumes more than the paper proves, or silently
omits a premise the paper's proof uses.
