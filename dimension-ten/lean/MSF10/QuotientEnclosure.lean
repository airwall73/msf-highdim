import MSF10.InputDefinitions

/-! The prescribed NoBLE quotient enclosures.

The exact rational tables give the scalar endpoints of `FourierAt` and
`MomentBounds` used by the continuation argument. -/

noncomputable section

namespace MSF10

open WP2 (Site)
open scoped Classical

/-- The symmetric absolute second moment of a lattice kernel, bounded by `r`. -/
def symmetricMomentBound (f : Site dd → ℝ) (r : ℝ) : Prop :=
  (∀ x σ sign, f (signedPermutation x σ sign) = f x) ∧
  Summable (fun x => normsq x * |f x|) ∧ (∑' x : Site dd, normsq x * |f x|) ≤ r

/-- Scalar enclosures for the split in the general NoBLE method v2, (4.17)–(4.25).
`sMinus` bounds the signed denominator remainder difference. `massΦ` bounds
the absolute mass of the numerator remainder. -/
structure QuotientEnclosure (R : Type := ℝ) where
  aMinus : R
  sMinus : R
  cΦLower : R
  cΦUpper : R
  b : R
  massΦ : R
  a : R
  rF : R
  rΦ : R

/-- The lower bound on the denominator coefficient of `1 - stepSymbol k`. -/
def QuotientEnclosure.gap {R : Type} [Add R] (e : QuotientEnclosure R) : R :=
  e.aMinus + e.sMinus

/-- The lower bound on the numerator symbol. -/
def QuotientEnclosure.numeratorLower {R : Type} [Sub R] (e : QuotientEnclosure R) : R :=
  e.cΦLower - e.b - e.massΦ

/-- The upper bound on the numerator symbol. -/
def QuotientEnclosure.numeratorUpper {R : Type} [Add R] (e : QuotientEnclosure R) : R :=
  e.cΦUpper + e.b + e.massΦ

/-- The resulting Fourier cap, with normalization `α = 18 / 19`. -/
def QuotientEnclosure.fourierCap {R : Type} [Field R] (e : QuotientEnclosure R) : R :=
  e.numeratorUpper / ((18 / 19 : R) * e.gap)

/-- Interpret the exact rational endpoints as real scalars. -/
def QuotientEnclosure.toReal (e : QuotientEnclosure ℚ) : QuotientEnclosure where
  aMinus := e.aMinus
  sMinus := e.sMinus
  cΦLower := e.cΦLower
  cΦUpper := e.cΦUpper
  b := e.b
  massΦ := e.massΦ
  a := e.a
  rF := e.rF
  rΦ := e.rΦ

theorem QuotientEnclosure.cast_gap (e : QuotientEnclosure ℚ) :
    (e.gap : ℝ) = e.toReal.gap := by
  simp [gap, toReal]

theorem QuotientEnclosure.cast_numeratorLower (e : QuotientEnclosure ℚ) :
    (e.numeratorLower : ℝ) = e.toReal.numeratorLower := by
  simp [numeratorLower, toReal]

theorem QuotientEnclosure.cast_numeratorUpper (e : QuotientEnclosure ℚ) :
    (e.numeratorUpper : ℝ) = e.toReal.numeratorUpper := by
  simp [numeratorUpper, toReal]

theorem QuotientEnclosure.cast_fourierCap (e : QuotientEnclosure ℚ) :
    (e.fourierCap : ℝ) = e.toReal.fourierCap := by
  simp [fourierCap, cast_gap, cast_numeratorUpper]

/-- [PROPOSITION] The coefficient comparisons used in the Fourier estimate at `p`. -/
structure QuotientEnclosure.FourierAt (e : QuotientEnclosure) (data : QuotientData) (p : ℝ) :
    Prop where
  split : data.HasSplit
  equation : data.FourierEquationAt p
  stepFLower : e.aMinus ≤ data.stepF
  remainderFDifference : ∀ k ∈ torusBox, e.sMinus * (1 - stepSymbol k) ≤
    fourierReal data.remainderF 0 - fourierReal data.remainderF k
  constantΦLower : e.cΦLower ≤ data.constantΦ
  constantΦUpper : data.constantΦ ≤ e.cΦUpper
  stepΦAbs : |data.stepΦ| ≤ e.b
  summableΦ : Summable (fun x => |data.remainderΦ x|)
  remainderΦMass : (∑' x, |data.remainderΦ x|) ≤ e.massΦ

/-- [PROPOSITION] The two symmetric remainder moments and the upper step bound needed
for differentiation. The positive lower bound on `stepF` turns its upper bound into an
absolute bound in the continuation bins. -/
structure QuotientEnclosure.MomentBounds (e : QuotientEnclosure) (data : QuotientData) :
    Prop where
  stepFUpper : data.stepF ≤ e.a
  remainderF : symmetricMomentBound data.remainderF e.rF
  remainderΦ : symmetricMomentBound data.remainderΦ e.rΦ

-- Each integer is divided by 10^12. The numerator constant has upper bound one in every row.
def notebookEnclosure {R : Type} [Field R] (aMinus sMinus cΦLower b massΦ a rF rΦ : R) :
    QuotientEnclosure R where
  aMinus := aMinus / 10^12
  sMinus := sMinus / 10^12
  cΦLower := cΦLower / 10^12
  cΦUpper := 1
  b := b / 10^12
  massΦ := massΦ / 10^12
  a := a / 10^12
  rF := rF / 10^12
  rΦ := rΦ / 10^12

/-- [NUMERICAL] Outward rational endpoints for the initial branch of
`support/noble_arb_run.py`, evaluated at `pTwo` by `support/verify_five_bins.py`. -/
def initialQuotientTable : QuotientEnclosure ℚ :=
  notebookEnclosure 1049433318134 (-92067131167) 995808226346 1793393595 19815327407
    1056986787792 187972966028 139870625878

/-- [NUMERICAL] Outward rational endpoints for the five continuation rows of
`support/noble_arb_run.py`, with the inputs of `support/verify_five_bins.py`. -/
def binQuotientTable (row : Fin 5) : QuotientEnclosure ℚ :=
  (![notebookEnclosure 1046870176754 (-103620968234) 995738969086 1857686392 20825854141
       1056993485592 209341952011 157916674375,
     notebookEnclosure 1046798655733 (-113701942869) 995701054449 1882661497 21436901319
       1058580541663 229724208830 175183214808,
     notebookEnclosure 1046725129108 (-125270847089) 995662128463 1908660005 22104752731
       1060166700202 253118344897 195026137395,
     notebookEnclosure 1046647972126 (-139076122673) 995621400817 1936510769 22858998225
       1061753103116 280993710894 218713361244,
     notebookEnclosure 1046567442204 (-155761916764) 995578990684 1966077356 23717986585
       1063340799157 314661722556 247375160646] : Fin 5 → QuotientEnclosure ℚ) row

/-- The real endpoints used at the pivot. -/
def initialQuotientEnclosure : QuotientEnclosure := initialQuotientTable.toReal

/-- The real endpoints used on an admissible bin prefix. -/
def binQuotientEnclosure (row : Fin 5) : QuotientEnclosure := (binQuotientTable row).toReal

end MSF10
