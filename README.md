# The minimal spanning forest is disconnected in high dimensions

**Tianyi Bai**, **Chenlin Gu**, **Yuval Peres**

[[arXiv:2612.09960]](https://arxiv.org/abs/2612.09960) &nbsp;·&nbsp; [[PDF]](paper/main.pdf) &nbsp;·&nbsp; [[Source]](paper/main.tex) &nbsp;·&nbsp; [[Timestamp record]](PRIORITY.md) &nbsp;·&nbsp; [[Cite]](CITATION.cff)

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-24-000138.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000138)

> Manuscript A is on arXiv as [arXiv:2612.09960](https://arxiv.org/abs/2612.09960)
> (math.PR, v1 submitted 2026-12-06). The repository carries the later 2026-12-29
> revision, which strengthens Theorem 1 to the nearest-neighbour lattice for every
> $d \ge 7$ (formerly $d \ge 11$), using the two-point function of Bai–Peres
> [hexagon:2612.11418v2](https://hexagonmath.org/2612.11418v2); the bibliography and the
> formal-verification section are updated accordingly. `PRIORITY.md` records the hashes
> of every released revision.

## Manuscripts

| Directory | Contents | Pages |
| --- | --- | --- |
| `paper/` | *The minimal spanning forest is disconnected in high dimensions* — nearest-neighbour and spread-out lattices in $\mathbb{Z}^d$ for $d \ge 7$ | 36 |

`lean/` contains a Lean 4 formalization of the numbered results of the first manuscript's
2026-12-06 revision; the current 2026-12-29 revision keeps the 2026-12-13 numbering but
strengthens Theorem 1 to nearest-neighbour $d \ge 7$, which the Lean statements do not yet
reflect, and `lean/README.md` gives the correspondence. Neither proof development contains
a `sorry` or an `axiom`; both leave cited literature results as explicit hypotheses. The
formal `Challenge.lean` files contain deliberate `sorry` holes as required for statement
isolation.

`critical-percolation-7-10/` and `dimension-ten/` contain our old results that gives partial estimates on (MF) in dimensions $7\le d\le 10$.

## Palomar Registry

**The manuscript is registered in the Palomar Registry as
[PALOMAR-2026-12-24-000138](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000138&version=1),
version 1** (registered 2026-12-24; source snapshot `7c63f779818c4fd0f8d45b12dc47cdf0147de828`).
The registration covers the 2026-12-23 manuscript and its Lean statements; the
2026-12-29 revision has not been re-checked or re-registered.

The manuscript's Lean project at `lean/` includes submission surfaces for the
[Palomar Registry](https://palomar-registry.org): a standalone `Challenge.lean`
restricted to Mathlib, a `Solution.lean` importing the proof development, a
`comparator.json`, and a `formalization.yaml` in the v0.4 format. All Lean source
files in the repository use Lean's module system and are below the 10,000-line limit;
the former oversized certificate files are split into bounded parts. See
[VERIFY.md](VERIFY.md) for local mechanical checks and the preflight workflow.

## Abstract

Quoted from the current manuscript.

We prove that the minimal spanning forest has infinitely many components almost surely
on the nearest-neighbor and spread-out lattices $\mathbb Z^d$ for $d\ge 7$. We also
show that the probability that two vertices at distance $r$ belong to the same tree is
of order $r^{6-d}$, and the probability that invasion percolation from one vertex
visits the other is of order $r^{4-d}$. More generally, for the finite-range models
considered here in $d>6$, these conclusions follow whenever the critical Bernoulli
percolation two-point function is of order $r^{2-d}$. To prove the upper bound on forest
connectivity, we condition on the first invasion and estimate where the second invasion
first meets it. For the lower bound, we study the probability that both invasions enter
a common critical cluster. As a corollary, we show that within distance $r$ of the
origin, the invasion has expected volume of order $r^4$, and the tree containing the
origin has expected volume of order $r^6$.

## Contents

| Path | Contents |
| --- | --- |
| `paper/main.tex` | LaTeX source, single file, no external figures |
| `paper/main.pdf` | Compiled manuscript, 36 pages |
| `paper/Makefile` | Build target (`make`) |
| `critical-percolation-7-10/main.tex` | Source of the critical two-point manuscript |
| `critical-percolation-7-10/main.pdf` | Compiled manuscript, 30 pages |
| `critical-percolation-7-10/lean/` | Lean 4 formalization of the four named results, with `ChallengeC.lean`, `SolutionC.lean`, `comparator.json`, `formalization.yaml`, and the vendored `MSF10/` subtree |
| `critical-percolation-7-10/AUDIT.txt` | Historical audit record of the formalization |
| `lean/` | Lean 4 formalization of the numbered results of the first manuscript, with `Challenge.lean`, `Solution.lean`, `comparator.json`, and `formalization.yaml` |
| `timestamps/` | RFC 3161 timestamp tokens for the sources and PDFs |
| `PRIORITY.md` | Hashes, timestamp serials, and verification instructions |
| `VERIFY.md` | How to check every claim in `PRIORITY.md` yourself |

## Building

Requires a TeX distribution with `tikz`, `mathtools`, `microtype`, and `hyperref`.

```bash
cd paper && make
```

## Status

The manuscript is on arXiv as [2612.09960](https://arxiv.org/abs/2612.09960) [math.PR]. 
Comments and corrections are
welcome via the issue tracker and by email; errata will be recorded in the commit history
and in `PRIORITY.md` rather than by silently replacing a released version.

## Citation

See `CITATION.cff`. Cite the arXiv listing for the mathematics; cite a tagged release
of this repository when you need to point at the source, the verification bundle, or the
formalization at a fixed revision.

```bibtex
@misc{BaiGuPeresMSF,
  title         = {The minimal spanning forest is disconnected in high dimensions},
  author        = {Bai, Tianyi and Gu, Chenlin and Peres, Yuval},
  year          = {2026},
  eprint        = {2612.09960},
  archivePrefix = {arXiv},
  primaryClass  = {math.PR},
  doi           = {10.48550/arXiv.2612.09960}
}
```
