# The minimal spanning forest is disconnected in high dimensions

**Tianyi Bai**, **Chenlin Gu**, **Yuval Peres**

[[arXiv:2612.09960]](https://arxiv.org/abs/2612.09960) &nbsp;·&nbsp; [[PDF]](paper/main.pdf) &nbsp;·&nbsp; [[Source]](paper/main.tex) &nbsp;·&nbsp; [[Timestamp record]](PRIORITY.md) &nbsp;·&nbsp; [[Cite]](CITATION.cff)

> Manuscript A is public as [arXiv:2612.09960](https://arxiv.org/abs/2612.09960)
> (math.PR, v1 submitted 2026-12-06). The manuscript file here is a small editorial
> revision made after that submission, so the PDF differs from the arXiv v1 PDF in
> typesetting only; `PRIORITY.md` records both hashes. The revision history and the
> cryptographic timestamp record in the same file establish when each version became
> public.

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

Quoted from [arXiv:2612.09960](https://arxiv.org/abs/2612.09960).

We prove that the minimal spanning forest has infinitely many components almost surely
on the nearest-neighbor lattice $\mathbb{Z}^d$ for $d \ge 11$ and on sufficiently
spread-out lattices for $d \ge 7$. In both settings, the probability that two vertices
at distance $r$ belong to the same tree is of order $r^{6-d}$, and the probability that
invasion percolation from one vertex visits the other is of order $r^{4-d}$. More
generally, for the finite-range models considered here in $d > 6$, these conclusions
follow whenever the critical Bernoulli percolation two-point function is of order
$r^{2-d}$. To prove the upper bound on forest connectivity, we condition on the first
invasion and estimate where the second invasion first meets it. For the lower bound, we
study the probability that both invasions enter a common critical cluster. As a
corollary, within distance $r$ of the origin, the invasion has expected volume of order
$r^4$, and the forest has a volume of order $r^6$.

## Contents

| Path | Contents |
| --- | --- |
| `paper/main.tex` | LaTeX source, single file, no external figures |
| `paper/main.pdf` | Compiled manuscript, 33 pages |
| `paper/Makefile` | Build target (`make`) |
| `dimension-ten/main.tex` | Source of the $d = 10$ note |
| `dimension-ten/main.pdf` | Compiled note, 23 pages |
| `dimension-ten/checks/` | Verification bundle, 44 files, self-verifying via `SHA256SUMS` |
| `dimension-ten/notes/` | The two companion notes the $d = 10$ argument cites, typeset |
| `dimension-ten/lean/` | Lean 4 formalization of the $d = 10$ note and both companion notes |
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

Manuscript A is on arXiv as [2612.09960](https://arxiv.org/abs/2612.09960) [math.PR];
manuscript B is not submitted anywhere. Comments and corrections are welcome via the
issue tracker and by email; errata will be recorded in the commit history and in
`PRIORITY.md` rather than by silently replacing a released version.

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
