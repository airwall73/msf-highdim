# CITED-INPUTS — what this formalization does not prove

Every numbered result of the manuscript has a Lean statement in
`MSF/Highdim/StatementsA.lean` or `MSF/Highdim/StatementsB.lean`. A statement is
either proved by the kernel (`MSF/Highdim/Proof*.lean`), or it is an **explicit
hypothesis** of the statements that use it. Nothing here is an `axiom`, nothing is
`sorry`: `lake env lean MainAxioms.lean` prints, for each entry point, that it
depends on `propext`, `Classical.choice` and `Quot.sound` only.

The three main theorems are therefore **not unconditional**. This file is the
complete list of what they rest on.

## 1. Results taken from the literature

| Lean hypothesis | Paper | What it supplies | Source |
|---|---|---|---|
| `FitznerVanderHofstadInput` | `thm:main` proof, lines 116–118 | `(eq:MF)` on `Z^d` for every `d ≥ 11` | Fitzner–van der Hofstad, arXiv:1506.07977v2, **Theorem 1.4** |
| `HaraVanderHofstadSladeInput` | `thm:main` proof, lines 119–124 | `(eq:MF)` on `G_d(R)` for every `d > 6` and `R ≥ R₀(d)` | Hara–van der Hofstad–Slade, Definition 1.1 and **Theorem 1.2** (percolation case) |
| `paperLemPercolationInputs` (result 7) | 546–564, used 567–592 | subcritical arm with exponential factor; finite-range half-space estimate; arbitrary-set pioneer flux bound | Hutchcroft–Michta–Slade, *Ann. Probab.* **51** (2023), **Theorem 1.2**; Panis–Schapira, arXiv:2512.13624v2, **Theorem 1.4 (1.8)**; Panis–Schapira, arXiv:2605.30299v1, **Theorem 1.4** |
| forest-meeting half of `paperPropUpper` (result 6) | 513–523 | on `G_d(R)`, two seeds lie in one forest tree iff their invasions meet | Alexander, *Ann. Probab.* **23** (1995), Prop. 2.1 and Thm 4.2(i),(iii); Lyons–Peres–Schramm, *Ann. Probab.* **34** (2006), Props. 3.3, 3.4, 3.5(c) |

## 2. Steps the manuscript proves, kept as hypotheses for now

These are not literature inputs. They are steps the manuscript argues itself, whose
formalization needs infrastructure that does not exist yet: a conditional law for an
adaptive Prim record with continuous labels, and the long cluster-test bookkeeping.

| Result | Paper lines | What is missing |
|---|---|---|
| `paperLemUnusedLabels` (5) | 437–445 | the conditional law of the unused-label field after an invasion; only binary-label and finite-replay results exist today |
| tilt clause of `paperLemClusterTests` (24) | 1649–1652, 1689–1710 | the same conditional-law infrastructure |

## 3. Proved here

- Result 10 (`lemCountCap`): `lemCountCap`.
- Result 16 from results 13, 14, 15: `prefixTransfer_of_inputs`.
- Result 19 from result 16: `capacityVolume_of_prefixTransfer`.
- Result 22 from results 16, 21, 18: `exactMoment_of_lemmas`; the volume exponent
  bootstrap itself (`initialVolumeExponent_of_prefixTransfer`,
  `improveVolumeExponent`, `isVolumeExponent_two_of_inputs`) is proved, and the
  extension from a proved cutoff to a larger one is the lemma
  `isVolumeExponent_two_extend_cutoff`.
- Result 23 from results 21, 22: `corPrefixEnergy_of_inputs`.
- Result 26 from results 9 and 25: `dyadicDensity_of_exploration_and_radius`.
- The dependency skeleton: `criterion_of_upper_and_lowers` and `main_of_criterion`,
  which assemble `thm:main` from `thm:criterion` plus the two mean-field inputs above.

## 4. A dependency the manuscript makes and an earlier statement of ours did not

The proof of result 26 uses Proposition 25 (`prop:prefix-radius`) twice: the uniform
tail at line 1718 for the face sum, and `(k₂ * a_b)(x) ≤ C k₂(x−o)` at lines
1824–1829. `paperLemDyadicDensity` therefore takes `paperPropPrefixRadius` as an
explicit hypothesis, quoting both uses in its docstring. This is recorded here
because it is the kind of defect a per-statement verification is supposed to catch.

## 5. Statements repaired for being stronger than the manuscript

Three statements originally quantified over more than the paper proves; they were
restricted to the witnesses the paper actually constructs, without weakening any
conclusion:

- `paperLemDyadicDensity` (26): now requires the cube bound of result 8 and the
  exploration bounds of result 9 with the truncated-convolution smallness.
- `paperLemPrefixEnergy` (21): now requires the result 17 and 18 bounds at the fixed
  cutoff with a shared constant.
- `paperPropExactMoment` (22): stated on the witnessed window, with the extension to
  a larger cutoff supplied by proved lemmas rather than assumed.
