# Lean formalization of the high-dimensional MSF paper

A Lean 4 / Mathlib formalization of results from

> Tianyi Bai, Chenlin Gu, Yuval Peres,
> *The minimal spanning forest is disconnected in high dimensions*.

This directory is the publication copy. Its only lake dependency is Mathlib, pinned in
`lake-manifest.json`. One file, `MSF/Highdim/BK.lean`, is the van den Berg–Kesten module
vendored from `lattice-probability` under its Apache-2.0 licence (`BK.LICENSE`); nothing
else comes from outside this tree, and nothing here imports a private development.

## Status

Every numbered result of the manuscript is a theorem proved by the kernel (33 of
34), except result 7, which is the bundle of percolation estimates the paper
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

## Results

| # | Paper | Lines | Lean declaration | Status |
|---|---|---|---|---|
| 1 | `thm:main` (theorem) | 89–104 | ``main_of_literature`` | **PROVED** (from the four literature inputs) |
| 2 | `thm:criterion` (theorem) | 106–114 | ``criterion_of_literature`` | **PROVED** (from 7, forest meeting) |
| 3 | corollary, expected volumes | 137–144 | ``corVolume_proved`` | **PROVED** |
| 4 | `prop:point` | 428–435 | ``propPoint_of_inputs`` | **PROVED** (from 22,9,25,26,8) |
| 5 | `lem:unused-labels` | 437–445 | ``unusedLabels_proved`` | **PROVED** |
| 6 | `prop:upper` | 465–471 | ``propUpper_of_inputs`` | **PROVED** (from 4,5,7,forest-meeting) |
| 7 | `lem:percolation-inputs` | 546–564 | ``paperLemPercolationInputs`` | INPUT |
| 8 | `lem:local` | 605–611 | ``local_proved`` | **PROVED** (from 7) |
| 9 | `lem:exploration` | 748–757 | ``exploration_proved`` | **PROVED** (no input needed) |
| 10 | `lem:count-cap` | 855–860 | ``lemCountCap`` | **PROVED** |
| 11 | `lem:soft-far-hit` | 870–882 | ``softFarHit_proved`` | **PROVED** (no input) |
| 12 | `lem:reference-exits` | 1016–1036 | ``referenceExits_proved`` | **PROVED** |
| 13 | `lem:weak-escape` | 1081–1096 | ``weakEscape_proved`` | **PROVED** (from 12) |
| 14 | `lem:target-many-edges` | 1155–1161 | ``targetManyEdges_proved`` | **PROVED** |
| 15 | `lem:target-few-edges` | 1185–1192 | ``targetFewEdges_proved`` | **PROVED** |
| 16 | `prop:prefix-transfer` | 1218–1225 | ``prefixTransfer_of_inputs`` | **PROVED** (from 13,14,15) |
| 17 | `lem:local-tests` | 1279–1287 | ``localTests_proved`` | **PROVED** (from 7) |
| 18 | `lem:target-density` | 1326–1337 | ``targetDensity_proved`` | **PROVED** (from 7, 17) |
| 19 | `lem:capacity-volume` | 1398–1406 | ``capacityVolume_of_prefixTransfer`` | **PROVED** (from 16) |
| 20 | `lem:flagged-cubes` | 1429–1445 | ``flaggedCubes_proved`` | **PROVED** (no input) |
| 21 | `lem:prefix-energy` | 1484–1494 | ``prefixEnergy_of_inputs`` | **PROVED** (from 7, 20) |
| 22 | `prop:exact-moment` | 1568–1575 | ``exactMoment_of_lemmas`` | **PROVED** (from 16, 21, 18) |
| 23 | `cor:prefix-energy` | 1612–1621 | ``corPrefixEnergy_of_inputs`` | **PROVED** (from 21,22) |
| 24 | `lem:cluster-tests` | 1643–1653 | ``clusterTests_of_inputs`` | **PROVED** (from 7, 22) |
| 25 | `prop:prefix-radius` | 1713–1720 | ``prefixRadius_of_inputs`` | **PROVED** (from 7,24,22) |
| 26 | `lem:dyadic-density` | 1801–1806 | ``dyadicDensity_of_exploration_and_radius`` | **PROVED** (from 9, 25) |
| 27 | `lem:completed-law` | 1963–1969 | ``completedLaw_proved`` | **PROVED** (no input) |
| 28 | `lem:completed-location` | 1982–1987 | ``completedLocation_proved`` | **PROVED** (from 7, 22) |
| 29 | `lem:completed-prefix` | 2029–2044 | ``completedPrefix_proved`` | **PROVED** (from 7, 22) |
| 30 | `lem:two-soft-sets` | 2079–2098 | ``twoSoftSets_proved`` | **PROVED** (no input) |
| 31 | `lem:one-soft-set` | 2186–2203 | ``oneSoftSet_proved`` | **PROVED** (no input) |
| 32 | `lem:competing` | 2263–2276 | ``competing_of_percolationInputs`` | **PROVED** (from 7) |
| 33 | `prop:forest-lower` | 2405–2409 | ``forestLower_of_inputs`` | **PROVED** (from 7,27–32) |
| 34 | `prop:invasion-lower` | 2474–2478 | ``invasionLower_of_inputs`` | **PROVED** (from 7,27,28,29,31,32) |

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
