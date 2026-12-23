# Verification

Every claim in `PRIORITY.md` can be checked with open tools. Nothing here
requires trusting this repository, GitHub, or the authors.

## 1. Recompute the hashes

```bash
sha256sum paper/main.pdf paper/main.tex
```

Compare with the table in `PRIORITY.md`. If the PDF is rebuilt from the source,
its hash will change: PDFs embed a timestamp and a trailer ID, so byte-identical
rebuilds are not reproducible. The hash pins *the released file*, not the
build procedure.

## 2. Verify the RFC 3161 tokens

```bash
openssl ts -verify \
  -in timestamps/main.pdf.tsr \
  -queryfile timestamps/main.pdf.tsq \
  -CAfile timestamps/freetsa-cacert.pem \
  -untrusted timestamps/freetsa-tsa.crt
```

Expected output: `Verification: OK`. Do the same for every other `.tsr` in
`timestamps/`, pairing it with the `.tsq` of the same name; the number of tokens grows with
each release and `PRIORITY.md` lists which token covers which artifact.

The query file records the digest that was sent to the TSA; the token is the
TSA's signed answer. `openssl ts -reply -in timestamps/main.pdf.tsr -text`
prints the GenTime and serial number.

## 3. Inspect the timestamp without OpenSSL

The tokens are DER-encoded. `openssl ts -reply -text`, or any RFC 3161 viewer
(`tsa-verify`, Adobe Acrobat's signature panel for embedded equivalents),
displays the same GenTime and digest.

## 4. Check the git tag

```bash
git tag -v claim-v0.1.0
```

The tag is signed with the release key published at `keys/`. The signature
covers the tag object including its creation date, so the tag cannot be
backdated without breaking the signature. Compare the tag's creation date with
the TSA GenTime above: they should agree to within minutes.

## 5. Independent archives

The same tree is retrievable from parties that do not answer to the authors.

Software Heritage, archived 2026-12-05 10:50:29 UTC:

- directory of the released tree: `swh:1:dir:a93e796e6df64a70dc62fde8ad86d896cb7541ab`
- release `claim-v0.1.0`: `swh:1:rel:277e1f534b4353e8f21029acbe831476cac62017`
- snapshot: `swh:1:snp:a477c3dd430c86570e101299a68e0e9e505f09d5`

Resolve any of them without trusting this repository:

```bash
curl -s https://archive.softwareheritage.org/api/1/revision/cfdd3eb4e7054aa9c831501d3aec75b1e202b0a2/
```

The manuscript itself has a citable identifier outside this repository:
[arXiv:2612.09960](https://arxiv.org/abs/2612.09960), with the arXiv-issued DOI
`10.48550/arXiv.2612.09960`. The listing carries its own submission timestamp
(2026-12-06 19:12:41 UTC), which is an anchor no one involved can revise. No Zenodo deposit
was made, deliberately: the arXiv listing serves the same purpose.

If this repository is ever deleted or rewritten, the arXiv listing, the Software Heritage
archive and the RFC 3161 tokens still establish what was public and when.

## 6. The Lean verification (`verify-v0.1.0`)

Three checks, none of which requires trusting this repository.

Recompute the archive digest and compare with `PRIORITY.md`:

```bash
sha256sum lean.tar.gz
```

Verify the RFC 3161 token for it, from inside `timestamps/`:

```bash
cd timestamps
openssl ts -verify -in lean/lean.tar.gz.tsr -queryfile lean/lean.tar.gz.tsq \
  -CAfile freetsa-cacert.pem -untrusted freetsa-tsa.crt
```

Expected `Verification: OK`, serial `0x0B172108`.

Check the tag and rebuild the development:

```bash
git -c gpg.ssh.allowedSignersFile=keys/allowed_signers tag -v verify-v0.1.0
cd lean
lake exe cache get
lake build MSF.Highdim.Skeleton
lake env lean MainAxioms.lean
```

The last command prints, for each entry point, the axioms it depends on. Every line
must read `[propext, Classical.choice, Quot.sound]`; a line mentioning `sorryAx`
means the development is not what it claims.

Note that the Lean build is memory-hungry: each module compiles against all of Mathlib
and peaks around 6 GB, so build one target at a time on a small machine.

## 7. The Lean verification, version 0.2.0 (`verify-v0.2.0`)

Recompute the archive digest and compare with `PRIORITY.md`:

```bash
sha256sum lean.tar.gz
```

Verify its RFC 3161 token, from inside `timestamps/`:

```bash
cd timestamps
openssl ts -verify -in lean-0.2.0/lean.tar.gz.tsr -queryfile lean-0.2.0/lean.tar.gz.tsq \
  -CAfile freetsa-cacert.pem -untrusted freetsa-tsa.crt
```

Expected `Verification: OK`, serial `0x0B1CDA86`.

Check the tag and rebuild:

```bash
git -c gpg.ssh.allowedSignersFile=keys/allowed_signers tag -v verify-v0.2.0
cd lean
lake exe cache get
lake build
lake env lean MainAxioms.lean
```

The last command prints, for each of the thirty-five entry points, the axioms it depends on.
Every line must read `[propext, Classical.choice, Quot.sound]`; a line mentioning
`sorryAx` means the development is not what it claims.

The Lean build is memory-hungry — each module compiles against all of Mathlib and peaks
around 6 GB — so on a small machine build one target at a time rather than everything at
once.

## 8. The independent archive of `verify-v0.2.0`

The release is archived by Software Heritage, which does not answer to the authors:

```bash
curl -s https://archive.softwareheritage.org/api/1/revision/b20894142a393e3268c33e5b344d1ac1763df65f/
```

Expect a `directory` field equal to
`0ea2bed2776747755fbdf7b41eb79a62bc14c9d0`, and a `date` of 2026-12-06T23:45:57+08:00.
The snapshot `39f19ef1b3cc88b021782d9f1d8bab7c9036cad1` holds
`refs/tags/verify-v0.2.0` as a release object, so the signed tag is preserved in the
archive even if the GitHub repository is later changed or deleted.

## 9. Palomar mechanical checks

The [Palomar Registry](https://palomar-registry.org/) requires every regular `.lean`
source in the submitted repository to use Lean's module system, to stay below 10,000
physical lines, and to have a small Challenge whose transitive imports are restricted to
Mathlib and permitted libraries. The selected project directories are `lean/` for
manuscript A and `critical-percolation-7-10/lean/` for manuscript C.

The public repository includes a copy of the Palomar source-rule scanner:

```bash
python3 scripts/check-lean-sources.py
```

A full manual comparator check, on Linux with bubblewrap installed, is:

```bash
cd lean
lake exe cache get
lake build
lake comparator --config comparator.json --paranoid

cd ../critical-percolation-7-10/lean
lake exe cache get
lake build
lake comparator --config comparator.json --paranoid
```

The comparator builds the Challenge and the Solution separately, checks that the named
declarations have the same names and types, and restricts the proof to `propext`,
`Quot.sound`, and `Classical.choice`. The machine-readable metadata for both projects is
in `lean/formalization.yaml` and `critical-percolation-7-10/lean/formalization.yaml`;
the challenge declarations live in the corresponding `Challenge.lean` files for A and
in `ChallengeC.lean` for C. The C root modules are deliberately suffixed (`ChallengeC` /
`SolutionC`) because C depends on the A package, whose own root modules are named
`Challenge` / `Solution`; without the suffix, module lookup on the dependency search path
would resolve the wrong `Challenge`. The comparator's sandboxed mode needs Linux with bubblewrap; `--inadvisably-no-sandbox`
allows the same kernel check during local development, but is not a substitute for the
sandboxed check. `.github/workflows/palomar-preflight.yml` calls the official
`PalomarRegistry/PalomarSubmission` reusable workflow at the same pinned full commit as its
`pipeline_commit` input, once for each manuscript, using `mode: full` and
`execution_profile: palomar-standard-v1`.

Comparator equality is equality of elaborated `ConstantInfo`, not merely of pretty-printed
statement text. Three harmless definitional changes keep the A statement definitions identical
when elaborated in the standalone challenge: the product-measure binder is named `_bond`;
`fullPrimVisited` is written as an explicit `Nat.rec` (with its `rfl` use in `Skeleton`
adjusted); and `StatementsA.palomarTwoR` gives the real numeral `2` an explicit global numeral
instance so its proof term does not depend on declaration-local auxiliary names. In the
vendored `MSF10.PolygonBudget`, several `rfl`/`simp` calls were adjusted to explicit
`List.scanl` simplification now that imported definitions are module-protected. The vendored
`MSF10.*` files retain their original `private` declarations and use namespace-qualified
`open` commands for the now-public `MSF.Highdim.*` lemmas. In manuscript C the comparator
configuration treats the hand-restated literature/packing/exhaustion definitions and the
proof-irrelevant `C710.Percolation.criticalProb_mem_Icc` as explicit definition boundaries:
their types and safety are checked, while their values are proof-relevant implementation
data (or contain module-local generated names). It also lists `C710.convPow` and
`C710.offOriginSup`, whose original equation-compiler bodies contain module-local binder
names required by the proof development. These names are recorded in the C
`comparator.json` `definition_names` array; the conclusion statements themselves are still
checked against the full imported proof library. None of these changes alters a
mathematical statement.

The historical `PRIORITY.md` entries below version 0.5.0 describe `dimension-ten/`, which
has been archived privately and removed from this public tree. Its earlier timestamp
tokens remain in `timestamps/` as historical records. The 14 transitive `MSF10.*` modules
needed by manuscript C are vendored in `critical-percolation-7-10/lean/MSF10/`.