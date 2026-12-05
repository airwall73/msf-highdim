# Critical percolation and disconnection of the minimal spanning forest on Z^10

Computer-assisted argument that the minimal spanning forest on the ordinary
ten-dimensional lattice has infinitely many components almost surely, extending
Theorem 1.1 of the main manuscript (which covers $d \ge 11$) down to $d = 10$.

- `main.tex` — source
- `main.pdf` — compiled, 22 pages
- Released 2026-12-05; hashes are recorded in `../PRIORITY.md`

## Status of the supporting material

This note is a *computer-assisted* argument: its conclusions rest on interval
arithmetic enclosures and on a finite set of strict inequalities. The source
refers to material that is **not yet in this repository**, and until it is, the
note cannot be checked end to end:

| Referenced in the text | State |
| --- | --- |
| `cert_srw_bessel.py` | pending |
| `verify_initial_weights.py` | pending |
| `deleted_time_cert.py` | pending |
| `srw_arb_cert.py` | pending |
| companion note *A subcritical two-point bound on the ordinary lattices Z^9 and Z^10* (`\cite{start}`) | pending |
| companion note *One-sided critical percolation bounds sufficient for disconnection of the lattice minimal spanning forest* (`\cite{onesided}`) | pending |

The two companion notes supply inputs the main argument consumes, not merely
background. They will be added here as separate directories.

## The author field

`main.tex` currently has an empty `\author{}`; the PDF therefore carries no
author names. This is intentional only in the sense that the line was left
blank, and it should be filled in before this note is announced or submitted
anywhere.
