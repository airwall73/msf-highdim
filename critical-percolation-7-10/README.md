# Critical two-point functions on Z^10 and on spread-out lattices above dimension six

Tianyi Bai, Yuval Peres

- `main.tex` — source, 30 pages
- `main.pdf` — compiled manuscript
- `AUDIT.txt` — the historical verification record of the Lean formalization, from
  the original private working layout
- `SOURCES.sha256` — historical SHA-256 record of the 51 imported sibling sources at
  the audited revisions; the 14 `MSF10.*` modules in the current transitive closure
  are now carried inside `lean/MSF10/`
- `lean/` — Lean 4 formalization of the four named results of the manuscript:
  `C710.Criterion.main_of_literature` (Theorem 1.1),
  `C710.Criterion.spatial_of_literature` (Proposition 1.2),
  `C710.Bootstrap.exit` (Lemma 2.3) and
  `C710.Deconvolution.of_walk` (Proposition 4.1).

## The Lean formalization

The package is copied from the private verification repository, where the authors built and
audited it on 2026-12-14. As recorded in `AUDIT.txt`:

- `lake build` completed 9924 jobs with exit code 0;
- the axiom report for the four entry points is `propext, Classical.choice, Quot.sound`;
- a whole-word scan of the 940 library sources and the audit driver finds no `sorry`,
  `axiom`, `admit`, `native_decide` or `opaque`;
- seven literature inputs survive in the final statements (LAB, LEXP, LBK, LBCH1, LBCH3,
  LNW, LHARA); DECONV assumes only the nearest-neighbour LHARA input, and EXIT has no
  external input.

The library lives under `lean/C710/` with `lean/C710.lean` as the root module;
`lean/Insertion/` holds the large certified degree-10 calculation, split into
line-bounded modules, and `lean/MSF10/` carries the 14-module `MSF10.*` subtree
that the proof imports. The public repository no longer depends on a separate
`dimension-ten/` directory. Public Lake configuration for the registry package
also adds `ChallengeC.lean` (standalone, Mathlib-only statements for the four named
results), `SolutionC.lean`, `comparator.json`, and `formalization.yaml`. The `C` suffix
keeps these root module names distinct from the `Challenge` and `Solution` modules of the
manuscript A dependency.
All Lean sources use the module system and are below 10,000 physical lines.
A `lean-toolchain` file pins Lean `v4.35.0-rc2`; Mathlib is pinned in the
manifest. To build from this repository:

```sh
cd critical-percolation-7-10/lean
lake exe cache get
lake build
lake env lean Audit4.lean
```

## Line numbers in the Lean sources

Docstring line references in `lean/` point to the revision of the manuscript used for the
audit (`main.tex` at SHA-256 `80a68b...`, recorded as `paper.tex` in `AUDIT.txt`). The
published `main.tex` here is the author-edited version (SHA-256 `9c9831...`); it differs
only in the author block and the funding paragraph, not in any mathematical statement.
