# Lean formalization of the dimension-ten note

A Lean 4 / Mathlib formalization of

> Tianyi Bai, Chenlin Gu, Yuval Peres, *Critical percolation and disconnection of the minimal spanning forest on*
> `Z^10`,

together with the two companion notes that the argument cites. This directory is the publication copy.

```lean
#check @MSF10.main_of_hypotheses
-- (cert : NumericCertificate) (noble : NoBLEIdentificationInput) (bchss : BCHSSInput)
--   (hara : HaraCertifiedInput) (percolation : paperLemPercolationInputs)
--   (meeting : ForestMeetingInput) : paperThmD10
```

## What is proved

The paper's four assertions — infinitely many components of the minimal spanning forest on `Z^10`, the critical
two-point asymptotic `tau_{p_c}(z) ~ a_10 |z|^{-8}`, and the two-sided invasion and forest bounds — are the
conjuncts of `paperThmD10`, and `main_of_hypotheses` derives them from the six arguments above and nothing else.
All 23 statements of the note that carry a label have a matching theorem: `claim01_proved` through
`claim25_proved`.

The two companion notes are formalized as well: the subcritical starting point of `[8]` is unconditional here
(its used statements are theorems, not hypotheses), and the one-sided decay of `[9]` reduces to the intrinsic-arm
bound of Hutchcroft and the released forest-meeting premise, both carried as `[PROPOSITION]` inputs.

## What it rests on

| argument | content |
|---|---|
| `NumericCertificate` | purely numeric: interval enclosures with rational endpoints, one per cited inequality. Run `dimension-ten/checks/verify-all.ps1` to recompute them. |
| `NoBLEIdentificationInput` | Fitzner–van der Hofstad v2 §3 and Lemmas 4.3, 5.2; Propositions 5.5–5.6; general method v2 (4.17)–(4.25). |
| `BCHSSInput` | Borgs–Chayes–van der Hofstad–Slade–Spencer, *Random subgraphs of finite graphs II*, (4.45)–(4.47), (4.57). |
| `HaraCertifiedInput` | Hara, Ann. Probab. 36 (2008), Lemmas 1.7–1.9, (1.54), (1.62), Corollary 1.6, at the certified ratio `811/1000`. |
| `paperLemPercolationInputs` | Bai–Gu–Peres, `claim-v0.1.0`, Lemmas 3, 6 and 7. |
| `ForestMeetingInput` | Bai–Gu–Peres, `claim-v0.1.0`, Proposition 6, step 3. |

`MAIN-HYPOTHESES.md` gives the same list with the exact Lean types and the discharge work for each.

## Building

```
cd dimension-ten/lean
lake build                 # 9056 jobs
lake build MSF10.AxiomAudit   # prints the axiom profile of every entry point
```

The package depends on Mathlib at a pinned revision and on the Lean formalization of the `d >= 11` manuscript,
which is `lean/` at the top of this repository, fetched by revision (`subDir = "lean"`). Both pins are in
`lakefile.toml`; `lake build` fetches them on the first run.

## Checking the claim that nothing is assumed

`lake build MSF10.AxiomAudit` prints, for `main_of_hypotheses` and for every claim, the list of axioms the kernel
used. It is `[propext, Classical.choice, Quot.sound]` throughout; there is no `sorry`, no `admit` and no
`axiom` declaration anywhere in the tree. The source scan and the full gate are:

```
Select-String -Path MSF10/*.lean -Pattern "\bsorry\b|^axiom "
```
