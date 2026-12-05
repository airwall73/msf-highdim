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

Expected output: `Verification: OK`. Repeat for `main.tex`,
`ten-main.pdf`, and `ten-main.tex`, substituting `dimension-ten/` under
`paper/` as the signed file.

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

A Zenodo DOI will be recorded in `PRIORITY.md` once the deposit exists.

If this repository is ever deleted or rewritten, the Software Heritage archive
and the RFC 3161 tokens still establish the release date.
