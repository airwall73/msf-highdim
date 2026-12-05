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

## Independent archive

The repository was archived by Software Heritage on 2026-12-05 at 10:50:29 UTC,
one visit, status `full`. The archive is independent of GitHub and of the
authors: it retains the tree, the revision, and the signed tag even if the
GitHub repository is deleted or rewritten.

| Object | SWHID |
| --- | --- |
| origin | `swh:1:ori:9e69ba06b1298f0f548577b2afa52e0f5fd41130` |
| snapshot | `swh:1:snp:a477c3dd430c86570e101299a68e0e9e505f09d5` |
| release `claim-v0.1.0` | `swh:1:rel:277e1f534b4353e8f21029acbe831476cac62017` |
| revision | `swh:1:rev:cfdd3eb4e7054aa9c831501d3aec75b1e202b0a2` |
| directory (released tree) | `swh:1:dir:a93e796e6df64a70dc62fde8ad86d896cb7541ab` |

Browse: <https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https://github.com/airwall73/msf-highdim>

The signed tag is an annotated tag object, so Software Heritage files it under
`refs/tags/claim-v0.1.0` as a *release* rather than under *branches*.

## What this establishes, and what it does not

It establishes that the bound files, with exactly these hashes, existed no later
than the GenTime stated, as attested by a third party that neither the authors
nor any competitor controls. It does not establish who wrote them: for that, the
name on the release, the arXiv listing (once available), and the email contact
on the manuscript are the evidence.

Readers who need a citable, version-pinned identifier should wait for the arXiv
listing or the Zenodo DOI, both of which will be recorded here when issued.
