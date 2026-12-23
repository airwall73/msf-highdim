# Lean formalization of the high-dimensional MSF paper

A Lean 4 / Mathlib formalization of results from

> Tianyi Bai, Chenlin Gu, Yuval Peres,
> *The minimal spanning forest is disconnected in high dimensions*.
> [arXiv:2612.09960](https://arxiv.org/abs/2612.09960) [math.PR]

This directory is the publication copy. Its only lake dependency is Mathlib, pinned in
`lake-manifest.json`. One file, `MSF/Highdim/BK.lean`, is the van den Berg–Kesten module
vendored from `lattice-probability` under its Apache-2.0 licence (`BK.LICENSE`); nothing
else comes from outside this tree, and nothing here imports a private development.

The sources use Lean's module system. For Palomar preparation this directory also carries
`Challenge.lean` (standalone, Mathlib-only statements for `MSF.Highdim.criterion_of_literature`
and `MSF.Highdim.main_of_literature`), `Solution.lean`, `comparator.json`, and
`formalization.yaml`. The supporting proof modules were mechanically ported to
`public import` and `@[expose] public section`; there are no `sorry` or `axiom` declarations
in `MSF/`. The only `sorry` holes are the two deliberate statement holes in `Challenge.lean`.

## Status

The Lean sources are stated against the 2026-12-06 revision, which has 34 numbered
results. Of these, 33 are theorems proved by the kernel, and result 4 — the bundle of
percolation estimates the paper cites from the literature — is an explicit hypothesis.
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

The formalization was checked against the 2026-12-05 revision and documented against the
2026-12-06 revision. The repository now carries the 2026-12-23 revision. Its numbered
results and line ranges are unchanged from the 2026-12-13 exposition rewrite, which the
authors describe as follows: it has 33 numbered results instead of 34, the labels
`cor:volume` and `lem:count-cap` are no longer attached to numbered results (they appear
as a remark item and as equation `eq:count-cap`, and remain proved by `corVolume_proved`
and `lemCountCap`), the old lemma `lem:unused-labels` is presented as Lemma
`lem:cond-product` plus Corollary `cor:unused-labels` (the Lean entry point
`unusedLabels_proved` proves the special case used downstream), and several labels were
renamed (`prefix-*` to `seg-*`). Statement texts were reworded but the mathematical claims
are the same. The 2026-12-23 revision updates the related-work remarks and the declaration
on the use of AI; it does not alter the numbered results.

**Line citations are for the 2026-12-06 revision.** The 269 `Paper lines N–M` citations in
the docstrings of 25 modules under `MSF/Highdim/` still count lines in the 2026-12-06
revision. They are comments only; no declaration's meaning depends on them. The table
below uses the current 2026-12-23 numbering and line ranges.

The citations count lines in `paper/main.tex` as released at version 0.3.0, which is an
editorial revision of the source submitted to arXiv; `../PRIORITY.md` records the hashes
of each released revision and says what changed.

## Results

Numbering and line ranges follow the 2026-12-23 revision of `paper/main.tex`; they are
unchanged from the 2026-12-13 numbering. The Lean declarations were written against the
2026-12-06 numbering; the paragraph above gives the correspondence.

| # | Paper | Lines | Lean declaration | Status |
|---|---|---|---|---|
| 1 | `thm:main` (theorem) | 102–115 | ``main_of_literature`` | **PROVED** (from the four literature inputs) |
| 2 | `thm:criterion` (theorem) | 126–132 | ``criterion_of_literature`` | **PROVED** (from 3, forest meeting) |
| 3 | `lem:percolation-inputs` | 244–261 | ``paperLemPercolationInputs`` | INPUT |
| 4 | `lem:local` | 287–299 | ``local_proved`` | **PROVED** (from 3) |
| 5 | `prop:point` | 363–370 | ``propPoint_of_inputs`` | **PROVED** (from 21,9,24,25,4) |
| 6 | `lem:cond-product` | 374–386 | no separate declaration | **PROVED** as the conditioning step of result 7 (special case) |
| 7 | `cor:unused-labels` | 388–398 | ``unusedLabels_proved`` | **PROVED** |
| 8 | `prop:upper` | 405–410 | ``propUpper_of_inputs`` | **PROVED** (from 3,5,7,forest-meeting) |
| 9 | `lem:exploration` | 596–607 | ``exploration_proved`` | **PROVED** (no input needed) |
| 10 | `lem:soft-far-hit` | 695–713 | ``softFarHit_proved`` | **PROVED** (no input) |
| 11 | `lem:reference-exits` | 826–852 | ``referenceExits_proved`` | **PROVED** |
| 12 | `lem:weak-escape` | 909–924 | ``weakEscape_proved`` | **PROVED** (from 11) |
| 13 | `lem:target-many-edges` | 1004–1010 | ``targetManyEdges_proved`` | **PROVED** |
| 14 | `lem:target-few-edges` | 1029–1036 | ``targetFewEdges_proved`` | **PROVED** |
| 15 | `prop:seg-transfer` | 1059–1066 | ``prefixTransfer_of_inputs`` | **PROVED** (from 12,13,14) |
| 16 | `lem:local-tests` | 1124–1138 | ``localTests_proved`` | **PROVED** (from 3) |
| 17 | `lem:target-density` | 1187–1200 | ``targetDensity_proved`` | **PROVED** (from 3, 16) |
| 18 | `lem:capacity-volume` | 1296–1303 | ``capacityVolume_of_prefixTransfer`` | **PROVED** (from 15) |
| 19 | `lem:flagged-cubes` | 1333–1344 | ``flaggedCubes_proved`` | **PROVED** (no input) |
| 20 | `lem:seg-energy` | 1375–1385 | ``prefixEnergy_of_inputs`` | **PROVED** (from 3, 19) |
| 21 | `prop:exact-moment` | 1457–1464 | ``exactMoment_of_lemmas`` | **PROVED** (from 15, 20, 17) |
| 22 | `cor:seg-energy` | 1488–1495 | ``corPrefixEnergy_of_inputs`` | **PROVED** (from 20,21) |
| 23 | `lem:cluster-tests` | 1517–1527 | ``clusterTests_of_inputs`` | **PROVED** (from 3, 21) |
| 24 | `prop:seg-radius` | 1624–1635 | ``prefixRadius_of_inputs`` | **PROVED** (from 3,23,21) |
| 25 | `lem:dyadic-density` | 1724–1729 | ``dyadicDensity_of_exploration_and_radius`` | **PROVED** (from 9, 21, 24) |
| 26 | `lem:completed-law` | 1836–1838 | ``completedLaw_proved`` | **PROVED** (no input) |
| 27 | `lem:completed-location` | 1840–1843 | ``completedLocation_proved`` | **PROVED** (from 3, 21) |
| 28 | `lem:completed-seg` | 1884–1892 | ``completedPrefix_proved`` | **PROVED** (from 3, 21) |
| 29 | `lem:two-soft-sets` | 1953–1967 | ``twoSoftSets_proved`` | **PROVED** (no input) |
| 30 | `lem:one-soft-set` | 2027–2040 | ``oneSoftSet_proved`` | **PROVED** (no input) |
| 31 | `lem:competing` | 2092–2099 | ``competing_of_percolationInputs`` | **PROVED** (from 3) |
| 32 | `prop:forest-lower` | 2180–2185 | ``forestLower_of_inputs`` | **PROVED** (from 3,26–31) |
| 33 | `prop:invasion-lower` | 2268–2273 | ``invasionLower_of_inputs`` | **PROVED** (from 3,26,27,28,30,31) |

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
