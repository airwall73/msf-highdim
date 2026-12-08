# The minimal spanning forest is disconnected in high dimensions

**Tianyi Bai**, **Chenlin Gu**, **Yuval Peres**

[[PDF]](paper/main.pdf) &nbsp;·&nbsp; [[Source]](paper/main.tex) &nbsp;·&nbsp; [[Timestamp record]](PRIORITY.md) &nbsp;·&nbsp; [[Cite]](CITATION.cff)

> Manuscript A was submitted to arXiv on 2026-12-06; the identifier will be
> recorded here once it is assigned. Until then, the revision history and the
> cryptographic timestamp record in [`PRIORITY.md`](PRIORITY.md) establish when
> each version of the manuscript became public.

## Manuscripts

| Directory | Contents | Pages |
| --- | --- | --- |
| `paper/` | *The minimal spanning forest is disconnected in high dimensions* — nearest-neighbour $\mathbb{Z}^d$ for $d \ge 11$, spread-out lattices for $d \ge 7$ | 33 |
| `dimension-ten/` | *Critical percolation and disconnection of the minimal spanning forest on $\mathbb{Z}^{10}$* — computer-assisted, lowers the nearest-neighbour threshold to $d = 10$ | 23 |

The second note ships with its verification bundle in `dimension-ten/checks/` and
with the two companion notes it cites typeset under `dimension-ten/notes/`. Its
numerical claims are conditional on those checks, and its Lean formalization sits in
`dimension-ten/lean/`; read `dimension-ten/README.md` before relying on either.

`lean/` contains a Lean 4 formalization of every numbered result of the first
manuscript modulo four cited literature inputs, and `dimension-ten/lean/` the same for the second note and
its two companion notes, with no `sorry` and no `axiom`. See the two `README.md` files.

## Abstract

Give the edges of a graph independent uniform labels in $[0,1]$. We prove that
the minimal spanning forest (MSF) has infinitely many components almost surely
on the nearest-neighbour lattice $\mathbb{Z}^d$ for every $d \ge 11$, and on
sufficiently spread-out lattices for every $d \ge 7$.

In both settings, the probability that two vertices at distance $r$ belong to
the same tree is of order $r^{6-d}$, and the probability that invasion
percolation from one vertex visits the other is of order $r^{4-d}$.

More generally, for the finite-range models considered here in dimension
$d > 6$, these conclusions follow whenever the critical Bernoulli percolation
two-point function is of order $r^{2-d}$. Within distance $r$ of the origin, the
invasion from the origin has expected volume of order $r^4$, and the forest tree
containing it has expected volume of order $r^6$.

For the upper bound on forest connectivity we condition on the first invasion and
estimate where the second invasion first meets it. For the lower bound we
estimate the probability that both invasions enter a common critical cluster.

## Contents

| Path | Contents |
| --- | --- |
| `paper/main.tex` | LaTeX source, single file, no external figures |
| `paper/main.pdf` | Compiled manuscript, 33 pages |
| `paper/Makefile` | Build target (`make`) |
| `dimension-ten/main.tex` | Source of the $d = 10$ note |
| `dimension-ten/main.pdf` | Compiled note, 22 pages |
| `dimension-ten/checks/` | Verification bundle, 42 files, self-verifying via `SHA256SUMS` |
| `dimension-ten/notes/` | The two companion notes the $d = 10$ argument cites, typeset |
| `lean/` | Lean 4 formalization of the 34 numbered results of the first manuscript |
| `timestamps/` | RFC 3161 timestamp tokens for the sources and PDFs |
| `PRIORITY.md` | Hashes, timestamp serials, and verification instructions |
| `VERIFY.md` | How to check every claim in `PRIORITY.md` yourself |

## Building

Requires a TeX distribution with `tikz`, `mathtools`, `microtype`, and `hyperref`.

```bash
cd paper && make
```

## Status

Preprints. Manuscript A was submitted to arXiv on 2026-12-06; manuscript B is not
submitted anywhere. Comments and corrections are welcome via the issue tracker;
errata will be recorded in the commit history and in `PRIORITY.md` rather than by
silently replacing a released version.

## Citation

See `CITATION.cff`. Until a journal version exists, please cite the tagged
release rather than the moving default branch.
