# Lean formalization of the high-dimensional MSF paper

A Lean 4 / Mathlib formalization of results from

> Tianyi Bai, Chenlin Gu, Yuval Peres,
> *The minimal spanning forest is disconnected in high dimensions*.
> [arXiv:2612.09960](https://arxiv.org/abs/2612.09960) [math.PR]

This directory is the publication copy. Its only lake dependency is Mathlib, pinned in
`lake-manifest.json`. One file, `MSF/Highdim/BK.lean`, is the van den Berg–Kesten module
vendored from `lattice-probability` under its Apache-2.0 licence (`BK.LICENSE`); nothing
else comes from outside this tree, and nothing here imports a private development.

## Status

Every numbered result of the manuscript is a theorem proved by the kernel (33 of
34), except result 4, which is the bundle of percolation estimates the paper
cites from the literature and is therefore an explicit hypothesis (1 of 34).
No result is left unproved.

There is no `sorry` and no `axiom` declaration in this directory. Run
`lake env lean MainAxioms.lean` to see the axiom profile of every entry point: each line
reports `propext`, `Classical.choice`, `Quot.sound` and nothing else.

The main theorem is **not unconditional**: it follows from four literature inputs, listed
in [`CITED-INPUTS.md`](CITED-INPUTS.md), which is exactly what the manuscript states.

```lean
MSF.Highdim.main_of_literature :
  paperLemPercolationInputs → ForestMeetingInput →
  FitznerVanderHofstadInput → HaraVanderHofstadSladeInput → paperThmMain
```

## Manuscript revision

The formalization was checked against the 2026-12-05 revision of `paper/main.tex`. The
repository now carries the 2026-12-06 revision, which re-typesets the paper: section 2 and
section 3 were exchanged, the two proofs that stood in the introduction moved to a final
section, and five statements were copy-edited.

The correspondence is unaffected. All 34 result labels are present in both revisions and
none was added, removed or renamed; 29 of the 34 statement bodies are byte-identical after
whitespace normalisation, and the other five (`thm:main`, `thm:criterion`, `cor:volume`,
`lem:unused-labels`, `lem:flagged-cubes`) were reworded without change of content. The
result *numbering* did change, but only for the first block: results 4–8 were permuted,
and results 9–34 keep their old numbers. The table below is numbered against the current
revision, and the dependency columns have been renumbered to match.

**Line citations are current.** The 269 citations of the form `Paper lines N–M` in the
docstrings of 25 modules under `MSF/Highdim/` were remapped to the 2026-12-06 revision. They
are comments only — no declaration's meaning depends on them — but they were remapped
rather than offset, because sections 2 and 3 were exchanged and the two introduction proofs
moved to the end, so no single shift would have been correct. Every cited endpoint was
checked to land on live text; none points at a blank or commented-out line.

The citations count lines in `paper/main.tex` as released here. That file is an editorial
revision of the source submitted to arXiv, so its line numbering is not the arXiv v1 one;
`../PRIORITY.md` records both hashes and says what changed.

## Results

| # | Paper | Lines | Lean declaration | Status |
|---|---|---|---|---|
| 1 | `thm:main` (theorem) | 122–135 | ``main_of_literature`` | **PROVED** (from the four literature inputs) |
| 2 | `thm:criterion` (theorem) | 145–149 | ``criterion_of_literature`` | **PROVED** (from 4, forest meeting) |
| 3 | corollary, expected volumes | 152–158 | ``corVolume_proved`` | **PROVED** |
| 4 | `lem:percolation-inputs` | 450–468 | ``paperLemPercolationInputs`` | INPUT |
| 5 | `lem:local` | 511–517 | ``local_proved`` | **PROVED** (from 4) |
| 6 | `prop:point` | 569–576 | ``propPoint_of_inputs`` | **PROVED** (from 22,9,25,26,5) |
| 7 | `lem:unused-labels` | 579–585 | ``unusedLabels_proved`` | **PROVED** |
| 8 | `prop:upper` | 607–613 | ``propUpper_of_inputs`` | **PROVED** (from 4,6,7,forest-meeting) |
| 9 | `lem:exploration` | 1266–1275 | ``exploration_proved`` | **PROVED** (no input needed) |
| 10 | `lem:count-cap` | 1373–1378 | ``lemCountCap`` | **PROVED** |
| 11 | `lem:soft-far-hit` | 1388–1400 | ``softFarHit_proved`` | **PROVED** (no input) |
| 12 | `lem:reference-exits` | 1534–1554 | ``referenceExits_proved`` | **PROVED** |
| 13 | `lem:weak-escape` | 1599–1614 | ``weakEscape_proved`` | **PROVED** (from 12) |
| 14 | `lem:target-many-edges` | 1673–1679 | ``targetManyEdges_proved`` | **PROVED** |
| 15 | `lem:target-few-edges` | 1703–1710 | ``targetFewEdges_proved`` | **PROVED** |
| 16 | `prop:prefix-transfer` | 1736–1743 | ``prefixTransfer_of_inputs`` | **PROVED** (from 13,14,15) |
| 17 | `lem:local-tests` | 1798–1806 | ``localTests_proved`` | **PROVED** (from 4) |
| 18 | `lem:target-density` | 1845–1856 | ``targetDensity_proved`` | **PROVED** (from 4, 17) |
| 19 | `lem:capacity-volume` | 1917–1925 | ``capacityVolume_of_prefixTransfer`` | **PROVED** (from 16) |
| 20 | `lem:flagged-cubes` | 1948–1966 | ``flaggedCubes_proved`` | **PROVED** (no input) |
| 21 | `lem:prefix-energy` | 2005–2015 | ``prefixEnergy_of_inputs`` | **PROVED** (from 4, 20) |
| 22 | `prop:exact-moment` | 2089–2096 | ``exactMoment_of_lemmas`` | **PROVED** (from 16, 21, 18) |
| 23 | `cor:prefix-energy` | 2133–2142 | ``corPrefixEnergy_of_inputs`` | **PROVED** (from 21,22) |
| 24 | `lem:cluster-tests` | 2164–2174 | ``clusterTests_of_inputs`` | **PROVED** (from 4, 22) |
| 25 | `prop:prefix-radius` | 2234–2241 | ``prefixRadius_of_inputs`` | **PROVED** (from 4,24,22) |
| 26 | `lem:dyadic-density` | 2322–2327 | ``dyadicDensity_of_exploration_and_radius`` | **PROVED** (from 9, 22, 25) |
| 27 | `lem:completed-law` | 2485–2491 | ``completedLaw_proved`` | **PROVED** (no input) |
| 28 | `lem:completed-location` | 2504–2509 | ``completedLocation_proved`` | **PROVED** (from 4, 22) |
| 29 | `lem:completed-prefix` | 2551–2566 | ``completedPrefix_proved`` | **PROVED** (from 4, 22) |
| 30 | `lem:two-soft-sets` | 2601–2620 | ``twoSoftSets_proved`` | **PROVED** (no input) |
| 31 | `lem:one-soft-set` | 2708–2725 | ``oneSoftSet_proved`` | **PROVED** (no input) |
| 32 | `lem:competing` | 2784–2797 | ``competing_of_percolationInputs`` | **PROVED** (from 4) |
| 33 | `prop:forest-lower` | 2926–2930 | ``forestLower_of_inputs`` | **PROVED** (from 4,27–32) |
| 34 | `prop:invasion-lower` | 2995–2999 | ``invasionLower_of_inputs`` | **PROVED** (from 4,27,28,29,31,32) |

## Build

Lean and Mathlib are pinned by `lean-toolchain` and `lake-manifest.json`
(Lean `v4.35.0-rc2`).

```sh
lake exe cache get                # Mathlib's precompiled cache, about 3 minutes
lake build                        # this library
lake env lean MainAxioms.lean     # the axiom profile of every entry point
```

The build is memory-hungry: each module compiles against all of Mathlib and peaks around
6 GB, so on a small machine build one target at a time rather than everything at once.

## Layout

| Path | Contents |
|---|---|
| `MSF/Highdim/Vocabulary.lean` | the lattice vocabulary, copied verbatim from the older development so this tree stands alone |
| `MSF/Highdim/Defs.lean` | the objects of the paper: spread-out graph, kernels, the weak-exit invasion, the stopping sets, the capacity |
| `MSF/Highdim/StatementsA.lean`, `StatementsB.lean` | the statements of the 34 numbered results, each with the paper's label, line range and quoted text |
| `MSF/Highdim/Skeleton.lean`, `Criterion.lean` | the proved implications that assemble the criterion from the three propositions |
| `MSF/Highdim/MainTheorem.lean` | the collapsed form: the main theorem from the four literature inputs |
| `MSF/Highdim/Proof*.lean` | the results themselves |
| `MSF/Highdim/BK.lean` | the vendored van den Berg–Kesten inequality (Apache-2.0, `BK.LICENSE`) |
| `MSF/Highdim/AxiomAudit.lean`, `MainAxioms.lean` | the axiom profile of the entry points |

## What is proved

All of it, modulo the four literature inputs. The development was built bottom-up: each
result is proved from the results it depends on, and the only hypotheses that survive at the
top are the citations. `CITED-INPUTS.md` records, per result, which of those inputs it
actually consumes — eleven results need none at all.
