# Critical percolation and disconnection of the minimal spanning forest on Z^10

Computer-assisted argument that the minimal spanning forest on the ordinary
ten-dimensional lattice has infinitely many components almost surely, extending
Theorem 1.1 of the main manuscript (which covers $d \ge 11$) down to $d = 10$.

| Path | Contents |
|---|---|
| `main.tex` | source, 22 pages |
| `main.pdf` | compiled note |
| `notes/subcritical-9-10.pdf` | companion note *A subcritical two-point bound on the ordinary lattices Z^9 and Z^10* (`\cite{start}`), 6 pages |
| `notes/one-sided-decay.pdf` | companion note *One-sided critical percolation bounds sufficient for disconnection of the lattice minimal spanning forest* (`\cite{onesided}`), 18 pages |
| `checks/` | the verification bundle, 42 files, with its own `SHA256SUMS` and `README.md` |

The two companion notes are typeset from `checks/msf_subcritical_9_10.tex` and
`checks/msf_one_sided_decay.tex`; the sources are kept inside the bundle so that
its checksum list stays meaningful.

## The verification bundle

`checks/SHA256SUMS` lists 42 files and verifies with

```
cd checks && sha256sum -c SHA256SUMS
```

It contains the four scripts the note refers to by name (`cert_srw_bessel.py`,
`verify_initial_weights.py`, `deleted_time_cert.py`, `srw_arb_cert.py`), the
number-theoretic verifiers for the five continuation intervals
(`verify_five_bins.py`, `five_bins_verified.log`, `five_bins_table.tex`), the
matrix and diagram material (`matrix_changes.tex`, `arithmetic_section.tex`), the
Arb enclosures (`srw10_cert.json`, `srw_arb_balls.json`), the parsed notebook
expressions (`notebook_equations.json.gz`) with the hashes of the three upstream
Fitzner–van der Hofstad notebooks in `UPSTREAM_SHA256`, and the two companion
notes.

`checks/README.md` gives the run order and states what each verifier assumes. Its
own wording is authoritative; in particular the main continuation verifier
certifies the numerical inequalities conditional on the spatial envelope,
susceptibility differential bound, weighted derivative inequalities and diagram
comparisons proved in the note.

## Status of the verification

The bundle is a frozen snapshot of the `d = 10` work as of 2026-12-06; the hashes
in `../PRIORITY.md` fix exactly what was published. Formal verification of this
note is being carried out separately from this repository and is not claimed
here. Treat `main.tex` and the bundle as a matched pair: the note's numerical
claims are conditional on the checks, and the checks are meaningful only against
the note's notation.

## The author field

`main.tex` has an empty `\author{}`, so the PDF carries no author names. This is
a defect, not a decision, and should be fixed in a later revision rather than by
rewriting a released version.
