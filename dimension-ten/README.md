# Critical percolation and disconnection of the minimal spanning forest on Z^10

Computer-assisted argument that the minimal spanning forest on the ordinary
ten-dimensional lattice has infinitely many components almost surely, extending
Theorem 1.1 of the main manuscript — [arXiv:2612.09960](https://arxiv.org/abs/2612.09960),
which covers $d \ge 11$ — down to $d = 10$.

| Path | Contents |
|---|---|
| `main.tex` | source, 23 pages |
| `main.pdf` | compiled note |
| `notes/subcritical-9-10.pdf` | companion note *A subcritical two-point bound on the ordinary lattices Z^9 and Z^10* (`\cite{start}`), 6 pages |
| `notes/one-sided-decay.pdf` | companion note *One-sided critical percolation bounds sufficient for disconnection of the lattice minimal spanning forest* (`\cite{onesided}`), 18 pages |
| `checks/` | the verification bundle, 44 files, with its own `SHA256SUMS` and `README.md` |
| `lean/` | the Lean 4 formalization: every labelled statement of this note is a theorem, the two companion notes included |

The two companion notes are typeset from `checks/msf_subcritical_9_10.tex` and
`checks/msf_one_sided_decay.tex`; the sources are kept inside the bundle so that
its checksum list stays meaningful.

## The verification bundle

`checks/SHA256SUMS` lists 43 files and verifies with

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

The bundle is a snapshot of the `d = 10` work; the hashes in `../PRIORITY.md` fix
exactly what was published. Treat `main.tex` and the bundle as a matched pair:
the note's numerical claims are conditional on the checks, and the checks are
meaningful only against the note's notation.

`lean/` formalizes the note and both companion notes in Lean 4. Every labelled
statement carries a theorem (`claim01_proved` through `claim25_proved`), and
`MSF10.main_of_hypotheses` derives the four assertions of the note from six
arguments and nothing else: the numeric certificate above and five literature
structures, each with its theorem numbers in `lean/MAIN-HYPOTHESES.md`.
`lake build` completes 9056 jobs; `lake build MSF10.AxiomAudit` reports
`propext, Classical.choice, Quot.sound` for every entry point, with no `sorry`,
no `admit` and no `axiom` declaration in the tree.

The formalization also records six statement-level defects that this revision
repairs in the Lean statements; they are listed in the working repository's
`HANDOVER.md`. Two of them concern the dependency structure of a claim rather
than a formula, and one — the cutoff of `claim:six-derivative` — asks in Lean for
`ContDiff R top`, which in the pinned Mathlib revision means real analyticity and
therefore admits no cutoff at all. The Lean statements use smoothness there.

## The author field

The released v0.3.0 note had an empty `\author{}`, so its PDF carried no author
names. This revision fills the field with the three authors; the earlier release
is left as it was, as the note there said it should be.
