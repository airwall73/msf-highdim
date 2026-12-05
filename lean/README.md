# Lean formalization of the high-dimensional MSF paper

A Lean 4 / Mathlib formalization of results from

> Tianyi Bai, Chenlin Gu, Yuval Peres,
> *The minimal spanning forest is disconnected in high dimensions*.

This directory is the publication copy. It is **self-contained**: the only
dependency is Mathlib, pinned in `lake-manifest.json`. Nothing here imports a private
development.

## Status

Every numbered result of the manuscript has a Lean statement. A statement is either
**proved** by the kernel, or an **explicit hypothesis** of the statements that use it
(a `Prop` argument, never an `axiom`). There is no `sorry` and no `axiom`
declaration in this directory; run `lake env lean MainAxioms.lean` to see the axiom
profile of each entry point, which must be only `propext`, `Classical.choice` and
`Quot.sound`.

Of the 34 numbered results, 6 are proved here and 28 are stated.
[`CITED-INPUTS.md`](CITED-INPUTS.md) lists every premise taken from the literature
or left for later, with the reference it stands for. The main theorem is therefore
**not unconditional**: it is proved modulo those premises, exactly as the manuscript
states them.

## Results

| # | Paper | Lines | Lean declaration | Status |
|---|---|---|---|---|
| 1 | `thm:main` (theorem) | 89–104 | ``paperThmMain`` | STATED |
| 2 | `thm:criterion` (theorem) | 106–114 | ``paperThmCriterion`` | STATED |
| 3 | corollary, expected volumes | 137–144 | ``paperCorVolume`` | STATED |
| 4 | `prop:point` | 428–435 | ``paperPropPoint`` | STATED |
| 5 | `lem:unused-labels` | 437–445 | ``paperLemUnusedLabels`` | STATED |
| 6 | `prop:upper` | 465–471 | ``paperPropUpper`` | STATED |
| 7 | `lem:percolation-inputs` | 546–564 | ``paperLemPercolationInputs`` | STATED |
| 8 | `lem:local` | 605–611 | ``paperLemLocal`` | STATED |
| 9 | `lem:exploration` | 748–757 | ``paperLemExploration`` | STATED |
| 10 | `lem:count-cap` | 855–860 | ``lemCountCap`` | **PROVED** |
| 11 | `lem:soft-far-hit` | 870–882 | ``paperLemSoftFarHit`` | STATED |
| 12 | `lem:reference-exits` | 1016–1036 | ``paperLemReferenceExits`` | STATED |
| 13 | `lem:weak-escape` | 1081–1096 | ``paperLemWeakEscape`` | STATED |
| 14 | `lem:target-many-edges` | 1155–1161 | ``paperLemTargetManyEdges`` | STATED |
| 15 | `lem:target-few-edges` | 1185–1192 | ``paperLemTargetFewEdges`` | STATED |
| 16 | `prop:prefix-transfer` | 1218–1225 | ``prefixTransfer_of_inputs`` | **PROVED** (from 13,14,15) |
| 17 | `lem:local-tests` | 1279–1287 | ``paperLemLocalTests`` | STATED |
| 18 | `lem:target-density` | 1326–1337 | ``paperLemTargetDensity`` | STATED |
| 19 | `lem:capacity-volume` | 1398–1406 | ``capacityVolume_of_prefixTransfer`` | **PROVED** (from 16) |
| 20 | `lem:flagged-cubes` | 1429–1445 | ``paperLemFlaggedCubes`` | STATED |
| 21 | `lem:prefix-energy` | 1484–1494 | ``paperLemPrefixEnergy`` | STATED |
| 22 | `prop:exact-moment` | 1568–1575 | ``exactMoment_of_lemmas`` | **PROVED** (from 16, 21, 18) |
| 23 | `cor:prefix-energy` | 1612–1621 | ``corPrefixEnergy_of_inputs`` | **PROVED** (from 21,22) |
| 24 | `lem:cluster-tests` | 1643–1653 | ``paperLemClusterTests`` | STATED |
| 25 | `prop:prefix-radius` | 1713–1720 | ``paperPropPrefixRadius`` | STATED |
| 26 | `lem:dyadic-density` | 1801–1806 | ``dyadicDensity_of_exploration_and_radius`` | **PROVED** (from 9, 25) |
| 27 | `lem:completed-law` | 1963–1969 | ``paperLemCompletedLaw`` | STATED |
| 28 | `lem:completed-location` | 1982–1987 | ``paperLemCompletedLocation`` | STATED |
| 29 | `lem:completed-prefix` | 2029–2044 | ``paperLemCompletedPrefix`` | STATED |
| 30 | `lem:two-soft-sets` | 2079–2098 | ``paperLemTwoSoftSets`` | STATED |
| 31 | `lem:one-soft-set` | 2186–2203 | ``paperLemOneSoftSet`` | STATED |
| 32 | `lem:competing` | 2263–2276 | ``paperLemCompeting`` | STATED |
| 33 | `prop:forest-lower` | 2405–2409 | ``paperPropForestLower`` | STATED |
| 34 | `prop:invasion-lower` | 2474–2478 | ``paperPropInvasionLower`` | STATED |

## Build

Lean and Mathlib are pinned by `lean-toolchain` and `lake-manifest.json`
(Lean `v4.35.0-rc2`). There are no other dependencies.

```sh
lake exe cache get          # Mathlib's precompiled cache, about 3 minutes
lake build                  # this library
lake env lean MainAxioms.lean   # the axiom profile of every entry point
```

A full build from a cold cache takes roughly half an hour on a laptop; with the
cache it is a few minutes.

## Layout

| Path | Contents |
|---|---|
| `MSF/Highdim/Vocabulary.lean` | the lattice vocabulary, copied verbatim from the older development so that this tree stands alone |
| `MSF/Highdim/Defs.lean` | the objects of the paper: spread-out graph, kernels, the weak-exit invasion, the stopping sets, the capacity |
| `MSF/Highdim/StatementsA.lean`, `StatementsB.lean` | the statements of the 34 numbered results, each with the paper's label, line range and quoted text |
| `MSF/Highdim/Skeleton.lean` | the proved implications that assemble the main theorem from the criterion and the two cited mean-field inputs |
| `MSF/Highdim/Proof*.lean` | the results actually proved here |
| `MSF/Highdim/AxiomAudit.lean`, `MainAxioms.lean` | the axiom profile of the entry points |

## What is proved, and what is not

Proved here: the results marked *proved* in the table above, including the chain

`thm:main` 鈬?`thm:criterion` 鈬?`prop:upper` + `prop:forest-lower` + `prop:invasion-lower`,

which is machine-checked conditional on the individual bounds. Not proved here: the
analytic bounds that the manuscript takes from the literature or proves itself outside
the statements listed as hypotheses. `CITED-INPUTS.md` is the authoritative list.