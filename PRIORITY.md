# Priority and timestamp record

**Manuscript.** *The minimal spanning forest is disconnected in high dimensions.*
Tianyi Bai, Chenlin Gu, Yuval Peres.

**Version.** `0.1.0`

**Public release.** 2026-12-05, 10:45 UTC (18:45 Asia/Shanghai).

This file records the exact state of the public release and the cryptographic
evidence that it existed at the time stated. It is part of the released tree, so
the hashes below can be recomputed by anyone with a clone.

## Released artifacts

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `paper/main.pdf` | 777371 | `1f2c13bfa46acb537d2f36c29a55887bb2d48c9fc90e99d8d007fb0c3fa2af9a` |
| `paper/main.tex` | see commit | `abf6237b174fcb61bdb9e3b05d929c572c24b549ab031e0655b4d340e8697555` |

The PDF was built from `paper/main.tex` with `pdflatex` (three passes), 33 pages.

## RFC 3161 timestamp tokens

Two independent tokens were requested from the Free TSA
(<https://freetsa.org>), one per artifact. Both verify against the stored
certificate chain (`timestamps/freetsa-cacert.pem`,
`timestamps/freetsa-tsa.crt`).

| Artifact | Token | Policy OID | Serial | GenTime |
| --- | --- | --- | --- | --- |
| `paper/main.pdf` | `timestamps/main.pdf.tsr` | `tsa_policy1` | `0x0B142386` | 2026-12-05 10:45:48 UTC |
| `paper/main.tex` | `timestamps/main.tex.tsr` | `tsa_policy1` | `0x0B14238D` | 2026-12-05 10:45:49 UTC |

Each token binds the SHA-256 digest of the corresponding file to the stated
time. The digest is inside the signed structure, so neither the file contents
nor the time can be altered after the fact without invalidating the token.

## Git history

The release is tagged `claim-v0.1.0`. See `VERIFY.md` for the signature check.
Any later correction appears as a new commit and a new tag; this version is
never rewritten or deleted.

## What this establishes, and what it does not

It establishes that the bound files, with exactly these hashes, existed no later
than the GenTime stated, as attested by a third party that neither the authors
nor any competitor controls. It does not establish who wrote them: for that, the
name on the release, the arXiv listing (once available), and the email contact
on the manuscript are the evidence.

Readers who need a citable, version-pinned identifier should wait for the arXiv
listing or the Zenodo DOI, both of which will be recorded here when issued.
