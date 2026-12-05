# The minimal spanning forest is disconnected in high dimensions

**Tianyi Bai**, **Chenlin Gu**, **Yuval Peres**

[[PDF]](paper/main.pdf) &nbsp;·&nbsp; [[Source]](paper/main.tex) &nbsp;·&nbsp; [[Timestamp record]](PRIORITY.md) &nbsp;·&nbsp; [[Cite]](CITATION.cff)

> This preprint has not yet been posted to arXiv. The revision history and the
> cryptographic timestamp record in [`PRIORITY.md`](PRIORITY.md) establish when
> this version of the manuscript became public.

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
| `timestamps/` | RFC 3161 timestamp tokens for the source and the PDF |
| `PRIORITY.md` | Hashes, timestamp serials, and verification instructions |
| `VERIFY.md` | How to check every claim in `PRIORITY.md` yourself |

## Building

Requires a TeX distribution with `tikz`, `mathtools`, `microtype`, and `hyperref`.

```bash
cd paper && make
```

## Status

Preprint. Not yet on arXiv, not yet submitted for publication. Comments and
corrections are welcome via the issue tracker; errata will be recorded in the
commit history and in `PRIORITY.md` rather than by silently replacing a released
version.

## Citation

See `CITATION.cff`. Until a journal version exists, please cite the tagged
release rather than the moving default branch.
