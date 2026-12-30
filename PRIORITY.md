# Priority and timestamp record

This file records every public release of this repository and the cryptographic
evidence that each one existed at the time stated. It is part of the released
tree, so the hashes below can be recomputed by anyone with a clone.

Two manuscripts are released in the public tree:

- **A** — *The minimal spanning forest is disconnected in high dimensions.*
  Tianyi Bai, Chenlin Gu, Yuval Peres. Directory `paper/`. On arXiv as
  [arXiv:2612.09960](https://arxiv.org/abs/2612.09960) [math.PR] (v1, the 2026-12-06
  revision); the repository carries the later 2026-12-29 revision, which strengthens
  Theorem 1 to nearest-neighbour lattices for every $d\ge 7$ (from $d\ge 11$), using the
  two-point function of Bai–Peres (hexagon:2612.11418v2).
- **C** — *Critical two-point functions on $\mathbb{Z}^{10}$ and on spread-out
  lattices above dimension six.* Tianyi Bai, Yuval Peres. Directory
  `critical-percolation-7-10/`, with its Lean formalization in that directory's
  `lean/`.

The former manuscript **B** (`dimension-ten/`) was archived privately on 2026-12-23
before being removed from the public tree; its historical entries remain below as part
of the public release record.

## Version 0.5.1 — 2026-12-30, 02:42 UTC

- Manuscript **A** updated to the author-supplied 2026-12-29 revision. Theorem 1
  (`thm:main`) now states that the minimal spanning forest is disconnected on the
  nearest-neighbour lattice $\mathbb{Z}^d$ for every $d\ge 7$ (formerly $d\ge 11$); its
  proof applies the critical two-point criterion together with the estimate of Bai–Peres
  (`hexagon:2612.11418v2`, Theorem 1.1) for $d\ge 7$, retaining the Fitzner–van der
  Hofstad citation for $d\ge 11$. The abstract, the remark following Theorem 1.2, the
  formal-verification section, and the bibliography are updated; `paper/main.pdf` is
  rebuilt from the new source with `pdflatex` (three passes, 36 pages). The Lean
  formalization and its Palomar registration still cover the earlier statements and have
  not been re-checked in this release. No other manuscript is changed.

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `paper/main.tex` | 122607 | `813ceb1672be3ef5114ae23668ab4a342b064868b0d985704650250fae57a10b` |
| `paper/main.pdf` | 815076 | `37906dacbba836f43716835fa37e384be16f437f21a688d25c9b16c6bb220413` |

| Artifact | Token | Serial | GenTime |
| --- | --- | --- | --- |
| `paper/main.tex` | `timestamps/v051-paper-main.tex.tsr` | `0x0B3EE47D` | 2026-12-30 02:42:48 UTC |
| `paper/main.pdf` | `timestamps/v051-paper-main.pdf.tsr` | `0x0B3EE4A8` | 2026-12-30 02:42:52 UTC |

Both tokens were issued by the Free TSA and verify against
`timestamps/freetsa-cacert.pem` and `timestamps/freetsa-tsa.crt`.

## Version 0.5.0 — 2026-12-23

- Public repository scope is now manuscripts **A** and **C** only. The complete
  `dimension-ten/` tree was archived in the private `airwall73/spanning-minimal`
  repository at commit `790035e976ab3558161edbee2b879d5f409bf7b6`, under
  `d=10/public-msf-highdim-v0.4.2/`, with a 140-file SHA-256 manifest. Its removal
  changes the current tree; earlier public commits and tags still contain the historical
  manuscript B.
- Manuscript C's Lean development imports 14 transitive `MSF10.*` modules from the
  former B development. Those 14 source files are vendored unchanged under
  `critical-percolation-7-10/lean/MSF10/`, and the separate `msf10` path dependency is
  removed from the Lake configuration and manifest. No other B material remains public.
- All Lean source files are converted to the Lean 4.35 module system. Formerly private
  cross-module helpers are public where needed, local helpers remain private, and every
  file is below 10,000 physical lines. `Insertion/Checked7.lean` is partitioned into nine
  modules and `Insertion/Checked8.lean` into two, each under 10,000 lines; the original
  module names remain as re-exporting umbrellas.
- Palomar submission surfaces were added for both public manuscripts: standalone
  Mathlib-only `Challenge.lean`, `Solution.lean`, `comparator.json`, and
  `formalization.yaml` (v0.4) under `lean/` and `critical-percolation-7-10/lean/`.
  The repository now includes the Palomar source-rule scanner and the complete
  CC-BY-4.0 legal text in `LICENSE`; the local comparator commands are documented
  in `VERIFY.md`.

## Version 0.4.2 — 2026-12-23, 11:54 UTC

- Manuscript **A** updated to the author-supplied 2026-12-23 revision. The history and
  related-work remarks are revised, including a note that an ongoing study extends the
  companion work to nearest-neighbour lattices on $\mathbb{Z}^d$ for all $d\ge 7$; the
  declaration on the use of AI is expanded into its own section. The typo `curent` in
  that declaration is corrected to `current`, and `paper/main.pdf` is rebuilt from the
  corrected source with `pdflatex` (three passes, 36 pages). The 33 numbered results and
  their line ranges remain unchanged from the 2026-12-13 revision. The Lean
  correspondence table's line ranges for results 26 and 27 are corrected to match the
  source. No other manuscript is changed.

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `paper/main.tex` | 123352 | `fa6413bc76698053f97e4895f256763e862574a800e9afac0a77b8549f4fa789` |
| `paper/main.pdf` | 816229 | `c1761844e6ccb5e9f2e9601f1db252bd55e417643569559379dd580d71070b96` |

| Artifact | Token | Serial | GenTime |
| --- | --- | --- | --- |
| `paper/main.tex` | `timestamps/v042-paper-main.tex.tsr` | `0x0B1277E4` | 2026-12-23 11:54:31 UTC |
| `paper/main.pdf` | `timestamps/v042-paper-main.pdf.tsr` | `0x0B127803` | 2026-12-23 11:54:41 UTC |

Both tokens were issued by the Free TSA and verify against
`timestamps/freetsa-cacert.pem` and `timestamps/freetsa-tsa.crt`.

## Version 0.4.1 — 2026-12-14, 22:15 UTC

- Manuscript **A** (`paper/main.tex`) replaced by the author-updated file: 36 pages,
  same 2026-12-13 exposition with the remark on the computer-assisted companion updated
  (now citing `\cite{BP}` for the $\mathbb{Z}^{10}$ and $G_7(4),G_8(3),G_9(3)$ cases, and
  the Lean remark updated to cover present paper, companion paper and earlier $d=10$
  argument). `paper/main.pdf` rebuilt.
- Manuscript **C** (`critical-percolation-7-10/main.tex`): the PDF metadata `pdfauthor`
  corrected from three names to the two authors, Tianyi Bai and Yuval Peres; the
  mathematical text is unchanged. `main.pdf` rebuilt.
- The $d=10$ note (`dimension-ten/`) is retired from the top-level README: it is kept in
  the repository as a historical archive and is still imported by the Lean formalization
  of Manuscript C (`msf10` path dependency).

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `paper/main.tex` | 120652 | `0ec9502f54083fc61481c77286259c03f300da58f416db23fc9e52ee26d3f3e8` |
| `paper/main.pdf` | 812597 | `f9d333bd9c4e1fe9f8425acdbb1e9876b06f8f1d2c7e65ea78696a705eb5aa2d` |
| `critical-percolation-7-10/main.tex` | 112526 | `ac305f3883bd9c5f6854046331d791cc15be6b2326d89c6228fadef9c49f6a82` |
| `critical-percolation-7-10/main.pdf` | 685260 | `2e5d29761d9f4152174cc3ff86799a5992e4e9af5598ca000431f02d8ec6dab4` |

| Artifact | Token | Serial | GenTime |
| --- | --- | --- | --- |
| `paper/main.tex` | `timestamps/v041-paper-main.tex.tsr` | `0x0AC88B66` | 2026-12-14 22:15:03 UTC |
| `paper/main.pdf` | `timestamps/v041-paper-main.pdf.tsr` | `0x0AC88B78` | 2026-12-14 22:15:03 UTC |
| `critical-percolation-7-10/main.tex` | `timestamps/v041-c710-main.tex.tsr` | `0x0AC88B83` | 2026-12-14 22:15:04 UTC |
| `critical-percolation-7-10/main.pdf` | `timestamps/v041-c710-main.pdf.tsr` | `0x0AC88B94` | 2026-12-14 22:15:05 UTC |

## Version 0.4.0 — 2026-12-14, 21:44 UTC

- Manuscript **A** replaced by the 2026-12-13 revision (36 pages). The authors describe it as
  an expository rewrite: the numbered results drop from 34 to 33, the old `cor:volume` and
  `lem:count-cap` become a remark item and equation `eq:count-cap`, the old
  `lem:unused-labels` becomes Lemma `lem:cond-product` plus Corollary `cor:unused-labels`,
  and several labels are renamed (`prefix-*` to `seg-*`). The Lean formalization in `lean/`
  was built against the 2026-12-06 revision; `lean/README.md` maps the declarations to the
  new numbering and notes that docstring line citations still point to the 2026-12-06 text.
  arXiv v1 (2612.09960, submitted 2026-12-06) is the earlier revision; this one is not yet
  on arXiv.
- Manuscript **C** added: *Critical two-point functions on $\mathbb{Z}^{10}$ and on
  spread-out lattices above dimension six*, Tianyi Bai and Yuval Peres, 30 pages, under
  `critical-percolation-7-10/`. It includes `main.tex`, `main.pdf`, the Lean formalization
  in `lean/` (943 source files plus the toolchain), the audit record `AUDIT.txt`, and
  `SOURCES.sha256` for the sibling sources it imports. The lean tree is fixed by one token
  through `critical-percolation-7-10/lean/SOURCE-HASHES`.
- Manuscript **B** (`dimension-ten/`) is unchanged.

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `paper/main.tex` | 120291 | `8ecad0e1428ab0bc7f6dcb1057eefc89f0d48c168da6abf3b89d0d9300c9b540` |
| `paper/main.pdf` | 810736 | `16ea83f381a49c5c3302edeaafd35261a59f4b839a0842e2ae6b9382a58fa389` |
| `critical-percolation-7-10/main.tex` | 112538 | `9c9831d33c6d547e9aceeabf8fb50bedb150394563ef426655e12488d43f5227` |
| `critical-percolation-7-10/main.pdf` | 685326 | `44abfcb3e42f3339af94571cc0442ba9702d6787db6ae14572ee24849ed778a8` |
| `critical-percolation-7-10/AUDIT.txt` | 4149 | `2fb883635626c2a39f8294e9c7d363d1960d2ba1fc443877815a478d455461b1` |
| `critical-percolation-7-10/lean/SOURCE-HASHES` | 87530 | `8a4000222169d9bd85205244aab2866d0831e794425cfd5ab457bc147695be77` |

| Artifact | Token | Serial | GenTime |
| --- | --- | --- | --- |
| `paper/main.tex` | `timestamps/v040-paper-main.tex.tsr` | `0x0AC837F6` | 2026-12-14 21:44:12 UTC |
| `paper/main.pdf` | `timestamps/v040-paper-main.pdf.tsr` | `0x0AC83801` | 2026-12-14 21:44:13 UTC |
| `critical-percolation-7-10/main.tex` | `timestamps/v040-c710-main.tex.tsr` | `0x0AC8380A` | 2026-12-14 21:44:13 UTC |
| `critical-percolation-7-10/main.pdf` | `timestamps/v040-c710-main.pdf.tsr` | `0x0AC83814` | 2026-12-14 21:44:14 UTC |
| `critical-percolation-7-10/AUDIT.txt` | `timestamps/v040-c710-AUDIT.txt.tsr` | `0x0AC83821` | 2026-12-14 21:44:14 UTC |
| `critical-percolation-7-10/lean/SOURCE-HASHES` | `timestamps/v040-c710-lean-SOURCE-HASHES.tsr` | `0x0AC8382B` | 2026-12-14 21:44:15 UTC |

All six tokens were issued by the Free TSA and verify against
`timestamps/freetsa-cacert.pem` and `timestamps/freetsa-tsa.crt`.

## Version 0.3.2 — 2026-12-08

Metadata release: **no file under `paper/`, `dimension-ten/` or `lean/` changed**, so no
new artifact is timestamped here. What it records is the arXiv listing and the exact
identity of the file that was listed.

Manuscript A is now public as [arXiv:2612.09960](https://arxiv.org/abs/2612.09960)
(math.PR, v1 submitted 2026-12-06 19:12:41 UTC, 33 pages, 3 figures, arXiv-issued DOI
`10.48550/arXiv.2612.09960`). That listing is an independent public timestamp: it is
issued by a third party, was announced on 2026-12-07 in the math.PR mailing, and is
indexed outside this repository.

| Object | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| arXiv v1 source, `msf_sharp_main_results_readable.tex` | 161864 | `4ddc0fe1cdd7d56944fd08725a9952c81d328c9cdddc3314aa953b454ba3fb00` |
| this repository's `paper/main.tex` | 163110 | `5e61e754cf1c3568e25dd9c6d675af22693194993c7dda37a0349db94b083c9c` |

**The two differ.** The arXiv v1 submission used the revision that existed at 19:12 UTC on
2026-12-06; `paper/main.tex` was revised eleven minutes later and that later revision is
what version 0.3.0 onwards carries. The difference is editorial only — a `longtable`
environment for the notation table, an MSC/keywords block after the abstract, and wording
and line-breaking fixes — and no numbered statement, hypothesis or proof changed. The
divergence is recorded rather than papered over because the two hashes will never agree;
anyone comparing the arXiv PDF against `paper/main.pdf` should expect typographic
differences. A v2 submission will carry the later revision.

The arXiv source is retrievable in perpetuity from the listing itself
(<https://arxiv.org/e-print/2612.09960>), so it is not duplicated here.

## Version 0.3.1 — 2026-12-08, 09:50 UTC

- Manuscript **B** replaced by the December revision: 23 pages instead of 22, the author field filled in (the
  v0.3.0 note recorded its empty `\author{}` as a defect to be fixed in a later revision, not by rewriting a
  released one), and one verifier added to the bundle (`verify_quadrature_bound.py`), so `SHA256SUMS` now fixes
  43 files instead of 42.
- Manuscript **B** gains its Lean formalization in `dimension-ten/lean/`: every labelled statement of the note
  carries a theorem (`claim01_proved` through `claim25_proved`), the two companion notes are formalized too, and
  `MSF10.main_of_hypotheses` derives the four assertions of the note from the numeric certificate and five
  literature structures. `lake build` completes 9056 jobs; the axiom audit reports `propext, Classical.choice,
  Quot.sound` for every entry point, with no `sorry`, no `admit` and no `axiom` declaration.
- Manuscript **A** and `lean/` are unchanged.
- The tokens for this version are issued by DigiCert rather than by the TSA of the earlier releases, which was
  returning a serial-number error on 2026-12-08 for every query. Each token embeds its signing chain and
  verifies against `timestamps/digicert-root-g4.crt` (DER; convert with
  `openssl x509 -inform DER -in … -out …pem`).

The lean tree is fixed by one token: `dimension-ten/lean/SOURCE-HASHES` lists the SHA-256 of every file of the
formalization, so one token covers the whole tree as long as that file is intact.

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `dimension-ten/main.tex` | 88157 | `7821f318d4448f664b0f6ee6bc06835057ec32d9ba78cf3a972fc352de3bf96e` |
| `dimension-ten/main.pdf` | 498828 | `86f47c675ddc763f41c721002ff1cd75efc055ccf2fc584fec0d966babed16b9` |
| `dimension-ten/notes/subcritical-9-10.pdf` | 264708 | `a55fd1b4f7343e3bb75375743b438ab6a4bdbc206ed49161a7ae26c184b16da5` |
| `dimension-ten/notes/one-sided-decay.pdf` | 457464 | `7ab88e0c8e07042c248f06142e145a0e24ed8aad382b69b3766b8bf45b9d038a` |
| `dimension-ten/checks/SHA256SUMS` | 3753 | `214f24af99e82e84412764e6d68cd8d367035906f5473d6f3c5a580922f6fbb7` |
| `dimension-ten/lean/SOURCE-HASHES` | 8492 | `cf7d121ffad2f2340a403dcddc7c6514ca85aca16037fbce4384d7f168562715` |

| Artifact | Token | Serial | GenTime |
| --- | --- | --- | --- |
| `dimension-ten/main.tex` | `timestamps/v031-main.tex.tsr` | `0x312C41C3B95C708B682A2551DC3FB38B` | 2026-12-08 09:50:13 UTC |
| `dimension-ten/main.pdf` | `timestamps/v031-main.pdf.tsr` | `0x7621A05B3AFC2E2FDD07A1928FF7E801` | 2026-12-08 09:50:15 UTC |
| `dimension-ten/notes/subcritical-9-10.pdf` | `timestamps/v031-notes-subcritical-9-10.pdf.tsr` | `0x03B8F8DBC6079B0CE1D86F2A564130F4` | 2026-12-08 09:50:15 UTC |
| `dimension-ten/notes/one-sided-decay.pdf` | `timestamps/v031-notes-one-sided-decay.pdf.tsr` | `0x3E1E3328538F09E549DAA270B3715185` | 2026-12-08 09:50:16 UTC |
| `dimension-ten/checks/SHA256SUMS` | `timestamps/v031-checks-SHA256SUMS.tsr` | `0x61F7A4D53BA9939BC6168C60BD0767A2` | 2026-12-08 09:50:17 UTC |
| `dimension-ten/lean/SOURCE-HASHES` | `timestamps/v031-lean-SOURCE-HASHES.tsr` | `0x2C05D86F124B07EB4FB78CAB073558F9` | 2026-12-08 09:50:19 UTC |

## Version 0.3.0 — 2026-12-06, 19:22 UTC

- Manuscript **A** replaced by the revision submitted to arXiv on 2026-12-06. Still 33
  pages; the section order changed and five statements were copy-edited, but the set of 34
  numbered results and their labels is unchanged. `lean/` has been reconciled with it.
- Manuscript **B** gains its supporting material: `dimension-ten/checks/` (the verification
  bundle, 42 files, self-verifying through its own `SHA256SUMS`) and `dimension-ten/notes/`
  (the two companion notes B cites, typeset). `dimension-ten/main.tex` and `main.pdf` are
  unchanged from 0.2.0.

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `paper/main.pdf` | 775324 | `7f5b38686776ff2483e52a3931cd737fb76daca44b509f3cb940c64df3dab14a` |
| `paper/main.tex` | 163110 | `5e61e754cf1c3568e25dd9c6d675af22693194993c7dda37a0349db94b083c9c` |
| `dimension-ten/notes/subcritical-9-10.pdf` | 263227 | `ae761e1f220981154f199a1eca3a918134741c41213f7b1763780129e7cb65fd` |
| `dimension-ten/notes/one-sided-decay.pdf` | 449429 | `daa50e8f228e39f180802dbd302e49a283ec72aa8364e05443fa8f5a14ed743c` |
| `dimension-ten/checks/SHA256SUMS` | see file | `151b76c4f5a02e0dc9941b1b871489aac3e952d2bdf34868537b0f41a14d9c1d` |

The checksum list above is a single hash because the bundle carries its own: `SHA256SUMS`
fixes all 42 files under `dimension-ten/checks/`, so one token covers the whole bundle as
long as that file is intact.

| Artifact | Token | Serial | GenTime |
| --- | --- | --- | --- |
| `paper/main.pdf` | `timestamps/v030-paper-main.pdf.tsr` | `0x0B1E42D0` | 2026-12-06 19:22:14 UTC |
| `paper/main.tex` | `timestamps/v030-paper-main.tex.tsr` | `0x0B1E42D2` | 2026-12-06 19:22:14 UTC |
| `dimension-ten/notes/subcritical-9-10.pdf` | `timestamps/v030-notes-subcritical-9-10.pdf.tsr` | `0x0B1E42D5` | 2026-12-06 19:22:15 UTC |
| `dimension-ten/notes/one-sided-decay.pdf` | `timestamps/v030-notes-one-sided-decay.pdf.tsr` | `0x0B1E42DC` | 2026-12-06 19:22:15 UTC |
| `dimension-ten/checks/SHA256SUMS` | `timestamps/v030-checks-SHA256SUMS.tsr` | `0x0B1E42E1` | 2026-12-06 19:22:16 UTC |

Tokens for the earlier versions are kept. In particular `timestamps/main.pdf.tsr` still
binds the 0.1.0 PDF, which is no longer in the tree: the token verifies against its stored
query file, and the file itself is recoverable from the 0.1.0 tag.

### Independent archive

Software Heritage archived this release on 2026-12-06 at 19:28:19 UTC (visit 3, status
`full`), independent of GitHub and of the authors:

| Object | SWHID |
| --- | --- |
| origin | `swh:1:ori:9e69ba06b1298f0f548577b2afa52e0f5fd41130` |
| snapshot | `swh:1:snp:e06891915df725790b2fb2f9095c3eece3b9c3c9` |
| release `v0.3.0` | `swh:1:rel:cc05775ca5a5e50122fac11b5a4b5a4d470cd68f` |
| revision | `swh:1:rev:bc2b27a4116ac03f22d2a65242aba9347108fdf9` |
| directory (released tree) | `swh:1:dir:0c6f4fd7cf6ca91c09bf4370d5ff5f45533378ad` |

The snapshot carries all five tags: `claim-v0.1.0`, `v0.2.0`, `v0.3.0`, `verify-v0.1.0` and
`verify-v0.2.0`. Because the signed tags are annotated tag objects, Software Heritage files
them under `refs/tags/…` as *releases* rather than under *branches*.

## Version 0.2.0 — 2026-12-05, 12:14 UTC

Adds manuscript **B**. Manuscript **A** is unchanged from 0.1.0.

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `dimension-ten/main.pdf` | 456339 | `ed7e15f6e0ac7509cc694ca8ef117f131c22e8cb8667d47801ae84cfa9ca1ee7` |
| `dimension-ten/main.tex` | 83485 | `2f96ac728d50f61a915b892289293044f360971755ad765d743d3ba152a90558` |

`dimension-ten/main.pdf` is 22 pages, built with `pdflatex` (three passes).

| Artifact | Token | Serial | GenTime |
| --- | --- | --- | --- |
| `dimension-ten/main.pdf` | `timestamps/ten-main.pdf.tsr` | `0x0B14A1D9` | 2026-12-05 12:14:47 UTC |
| `dimension-ten/main.tex` | `timestamps/ten-main.tex.tsr` | `0x0B14A1E5` | 2026-12-05 12:14:49 UTC |

## Version 0.1.0 — 2026-12-05, 10:45 UTC

Initial release of manuscript **A**.

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `paper/main.pdf` | 777371 | `1f2c13bfa46acb537d2f36c29a55887bb2d48c9fc90e99d8d007fb0c3fa2af9a` |
| `paper/main.tex` | 133341 | `abf6237b174fcb61bdb9e3b05d929c572c24b549ab031e0655b4d340e8697555` |

`paper/main.pdf` is 33 pages, built with `pdflatex` (three passes).

| Artifact | Token | Serial | GenTime |
| --- | --- | --- | --- |
| `paper/main.pdf` | `timestamps/main.pdf.tsr` | `0x0B142386` | 2026-12-05 10:45:48 UTC |
| `paper/main.tex` | `timestamps/main.tex.tsr` | `0x0B14238D` | 2026-12-05 10:45:49 UTC |

## RFC 3161 timestamp tokens

All tokens were issued by the Free TSA (<https://freetsa.org>) and verify
against the stored chain (`timestamps/freetsa-cacert.pem`,
`timestamps/freetsa-tsa.crt`). Each token binds the SHA-256 digest of the
corresponding file to the stated time. The digest sits inside the signed
structure, so neither the file contents nor the time can be altered afterwards
without invalidating the token.

## Git history

Both releases are tagged: `claim-v0.1.0` and `v0.2.0`. See `VERIFY.md` for the
signature check. A later correction appears as a new commit and a new tag; no
released version is rewritten or deleted.

## Independent archive

Version 0.1.0 was archived by Software Heritage on 2026-12-05 at 10:50:29 UTC,
one visit, status `full`.

| Object | SWHID |
| --- | --- |
| origin | `swh:1:ori:9e69ba06b1298f0f548577b2afa52e0f5fd41130` |
| snapshot | `swh:1:snp:a477c3dd430c86570e101299a68e0e9e505f09d5` |
| release `claim-v0.1.0` | `swh:1:rel:277e1f534b4353e8f21029acbe831476cac62017` |
| revision | `swh:1:rev:cfdd3eb4e7054aa9c831501d3aec75b1e202b0a2` |
| directory (released tree) | `swh:1:dir:a93e796e6df64a70dc62fde8ad86d896cb7541ab` |

Browse: <https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https://github.com/airwall73/msf-highdim>

The signed tag is an annotated tag object, so Software Heritage files it under
`refs/tags/claim-v0.1.0` as a *release* rather than under *branches*. A save
request for version 0.2.0 has to be submitted after that version is pushed;
until it is, the archive above covers only 0.1.0.

## What this establishes, and what it does not

It establishes that the bound files, with exactly these hashes, existed no later
than the GenTime stated, as attested by a third party that neither the authors
nor any competitor controls. It does not establish who wrote them: for that, the
name on the release, the arXiv listing (once available), and the email contact
on the manuscript are the evidence.

Readers who need a citable, version-pinned identifier should wait for the arXiv
listing or a DOI, both of which will be recorded here when issued.

## Lean verification (2026-12-06)

A Lean 4 development of the results of manuscript A is released under `lean/` and
tagged `verify-v0.1.0` at commit `283c4b9`. It is self-contained: its only
dependency is Mathlib, pinned by `lean/lean-toolchain` and
`lean/lake-manifest.json` (Lean `v4.35.0-rc2`, Mathlib `0653561`).

What the release contains, and what it does not, is stated in `lean/README.md` and
`lean/CITED-INPUTS.md`. In one sentence: every numbered result of the paper has a
Lean statement; results 10, 16, 19, 22, 23 and 26 and the dependency skeleton are
proved by the kernel; every other premise is an explicit hypothesis carrying the
reference it stands for; there is no `sorry` and no `axiom`, and
`lake env lean MainAxioms.lean` prints the axiom profile of all ten entry points.

### Released artifact

The whole tree is archived as `lean.tar.gz` (the `lean/` directory only, no build
artifacts).

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `lean.tar.gz` | 65179 | `61767d1cd811c1eba1c00f8c9cc7ae9cb215ce3ee32b7dca3eaec456307f0284` |

| Artifact | Token | Policy OID | Serial | GenTime |
| --- | --- | --- | --- | --- |
| `lean.tar.gz` | `timestamps/lean/lean.tar.gz.tsr` | `tsa_policy1` | `0x0B172108` | 2026-12-05 19:24:32 UTC |

The token binds the digest of that archive to that time. The archive is of the tagged
tree, so the tag, the archive and the token all describe the same files; the token
files themselves live outside the archive, which is why the digest is stable.

## Lean verification, version 0.2.0 (2026-12-06)

A second Lean release, tagged `verify-v0.2.0`. It supersedes `verify-v0.1.0` (which
recorded six proved results); in this one **every numbered result of the manuscript is a
theorem**, except result 7, which is the bundle of percolation estimates the paper cites
from the literature and is therefore an explicit hypothesis.

The main theorem now rests on four literature inputs and on nothing else:

```lean
MSF.Highdim.main_of_literature :
  paperLemPercolationInputs → ForestMeetingInput →
  FitznerVanderHofstadInput → HaraVanderHofstadSladeInput → paperThmMain
```

There is no `sorry` and no `axiom` in `lean/`; `lake env lean MainAxioms.lean`
prints the axiom profile of thirty-five entry points, each reporting only `propext`,
`Classical.choice` and `Quot.sound`. `lean/CITED-INPUTS.md` lists the four inputs and,
per result, which of them that proof consumes.

The tree's only lake dependency is Mathlib (`v4.35.0-rc2`, `0653561`). One file,
`lean/MSF/Highdim/BK.lean`, is the van den Berg–Kesten module vendored from
`lattice-probability` under its Apache-2.0 licence, kept beside it as `BK.LICENSE`.

### Released artifact

The whole tree is archived as `lean.tar.gz` (the `lean/` directory only, no build
artifacts).

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `lean.tar.gz` | 372638 | `fb4aa642fac17a46f7226f40d7b86f7cc16b4f656dc05ccb25d647fed7ed5ff0` |

| Artifact | Token | Policy OID | Serial | GenTime |
| --- | --- | --- | --- | --- |
| `lean.tar.gz` | `timestamps/lean-0.2.0/lean.tar.gz.tsr` | `tsa_policy1` | `0x0B1CDA86` | 2026-12-06 15:04:53 UTC |

Build and check, from a clone:

```sh
cd lean
lake exe cache get
lake build
lake env lean MainAxioms.lean
```

### Independent archive

Software Heritage archived this release on 2026-12-06 at 15:50:59 UTC (visit 2, status
`full`), independent of GitHub and of the authors:

| Object | SWHID |
| --- | --- |
| origin | `swh:1:ori:9e69ba06b1298f0f548577b2afa52e0f5fd41130` |
| snapshot | `swh:1:snp:39f19ef1b3cc88b021782d9f1d8bab7c9036cad1` |
| release `verify-v0.2.0` | `swh:1:rel:947419b3bb09b5f16548baa221fde575f7d58b9c` |
| revision | `swh:1:rev:b20894142a393e3268c33e5b344d1ac1763df65f` |
| directory (released tree) | `swh:1:dir:0ea2bed2776747755fbdf7b41eb79a62bc14c9d0` |

The signed tag is an annotated tag object, so Software Heritage files it under
`refs/tags/verify-v0.2.0` as a *release* rather than under *branches*.

Build and check, from a clone:

```sh
cd lean
lake exe cache get
lake build MSF.Highdim.Skeleton      # and the other targets, one at a time
lake env lean MainAxioms.lean
```
