import MSF10.Bootstrap

/-! Literature inputs with their source hypotheses. The released criterion is in `MSF.Highdim`. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open MSF.Highdim (spreadAdj spreadGraph spreadLaw spreadOpened spreadPc t_c)
open WP2 (Site)
open scoped Classical ENNReal Topology

/-- Euclidean length of a lattice site. -/
def latticeNorm {d : ℕ} (x : Site d) : ℝ := Real.sqrt (∑ i, (x i : ℝ) ^ 2)

/-- [PROPOSITION] Duminil-Copin–Tassion, arXiv:1502.03051v1, Theorem 1.1(1).
The subcritical box-boundary estimate implies this two-point bound by taking the box
of radius `‖x‖∞` and using `‖x‖₂ ≤ √10 ‖x‖∞`. -/
structure SubcriticalSharpnessInput : Prop where
  /-- Exponential decay of the two-point function at a single subcritical parameter. -/
  exponentialDecay : ∀ p ∈ Ico (0 : ℝ) pc, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ x : Site dd, tau p x ≤ C * Real.exp (-c * latticeNorm x)

/-- The constant `a_d` in the random-walk Green asymptotic. -/
def greenAsymptoticConstant (d : ℕ) : ℝ :=
  (d : ℝ) * Real.Gamma ((d : ℝ) / 2 - 1) / (2 * Real.pi ^ ((d : ℝ) / 2))

/-- The barred classical triangle `B`, with the trivial connection removed at zero. -/
def classicalBarTriangle {d : ℕ} (f : Site d → ℝ) : ℝ :=
  sSup (Set.range fun x => MSF.Highdim.conv (MSF.Highdim.conv f f) f x - if x = 0 then 1 else 0)

/-- The open classical triangle `T`, including the first-bond factor. -/
def classicalOpenTriangle {d : ℕ} (p : ℝ) (f : Site d → ℝ) : ℝ :=
  let step : Site d → ℝ := fun x => if spreadAdj 1 0 x then 1 / (2 * (d : ℝ)) else 0
  (2 * (d : ℝ) * p) * sSup (Set.range (MSF.Highdim.conv step
    (MSF.Highdim.conv (MSF.Highdim.conv f f) f)))

/-- The action of a signed coordinate permutation on a lattice site. -/
def signedPermutation (x : Site dd) (σ : Equiv.Perm (Fin dd)) (sign : Fin dd → Bool) :
    Site dd := fun i => if sign i then -x (σ i) else x (σ i)

/-- The numerator, denominator and spatial remainders of manuscript lines 196–206. -/
structure QuotientData where
  F : Frequency → ℝ
  Φ : Frequency → ℝ
  constantF : ℝ
  constantΦ : ℝ
  stepF : ℝ
  stepΦ : ℝ
  remainderF : Site dd → ℝ
  remainderΦ : Site dd → ℝ

/-- The split into a constant, a step term and the Fourier transform of a spatial remainder. -/
def QuotientData.HasSplit (data : QuotientData) : Prop :=
  ∀ k, data.F k = data.constantF + data.stepF * stepSymbol k + fourierReal data.remainderF k ∧
    data.Φ k = data.constantΦ + data.stepΦ * stepSymbol k + fourierReal data.remainderΦ k

/-- The limiting NoBLE equation and its quotient form where the numerator is nonzero. -/
def QuotientData.FourierEquationAt (data : QuotientData) (p : ℝ) : Prop :=
  ∀ k ∈ torusBox, (1 - data.F k) * fourierReal (tau p) k = data.Φ k ∧
    (data.Φ k ≠ 0 → fourierReal (tau p) k = data.Φ k / (1 - data.F k))

namespace NoBLE

/-- The `2d` oriented nearest-neighbour directions, indexed by axis and sign. -/
abbrev Direction := Fin dd × Bool

private def step (ι : Direction) : Site dd := if ι.2 then -basisSite ι.1 else basisSite ι.1

private def opposite (ι : Direction) : Direction := (ι.1, !ι.2)

/-- The two-point function of (2.12)–(2.13), with the bonds incident to `e_ι` vacant. -/
def restrictedTau (p : ℝ) (ι : Direction) (x : Site dd) : ℝ :=
  (spreadLaw dd 1).real {ω | Relation.ReflTransGen
    (fun a b => spreadOpened ω p a b ∧ a ≠ step ι ∧ b ≠ step ι) 0 x}

/-- The order-indexed kernels and finite remainders of (2.14)–(2.20) at one parameter. -/
structure Coefficients where
  xi : ℕ → Site dd → ℝ
  directedXi : ℕ → Direction → Site dd → ℝ
  psi : ℕ → Direction → Site dd → ℝ
  pi : ℕ → Direction → Direction → Site dd → ℝ
  remainder : ℕ → Site dd → ℝ
  directedRemainder : ℕ → Direction → Site dd → ℝ

private def partialSum (M : ℕ) (f : ℕ → Site dd → ℝ) (x : Site dd) : ℝ :=
  ∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n * f n x

private def directedConvolution (p : ℝ) (f : Direction → Site dd → ℝ) (x : Site dd) : ℝ :=
  ∑ κ, conv (restrictedTau p κ) (f κ) (x + step κ)

/-- Fitzner–van der Hofstad v2, Proposition 2.1 and §3, (3.23), with the absolute remainder
majorants of (2.19)–(2.20). The coefficient kernels are parameters of these identities. -/
def Coefficients.FiniteExpansion (c : Coefficients) (p : ℝ) : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    (∀ x, tau p x = (if x = 0 then 1 else 0) + partialSum M c.xi x + c.remainder M x +
      mu p * ((∑ κ, restrictedTau p κ (x + step κ)) +
        directedConvolution p (fun κ => partialSum M (fun n => c.psi n κ)) x)) ∧
    (∀ ι x, tau p x = restrictedTau p ι x + mu p * restrictedTau p (opposite ι) (x - step ι) +
      directedConvolution p (fun κ => partialSum M (fun n => c.pi n ι κ)) x +
      partialSum M (fun n => c.directedXi n ι) x + c.directedRemainder M ι x) ∧
    (∀ x, |c.remainder M x| ≤ mu p * directedConvolution p (c.psi M) x) ∧
    (∀ ι x, |c.directedRemainder M ι x| ≤ directedConvolution p (c.pi M ι) x)

private def hasSummableMajorant (f : ℕ → Site dd → ℝ) (weight : Site dd → ℝ) : Prop :=
  ∃ β : ℕ → ℝ, Summable β ∧ ∀ n, 0 ≤ β n ∧ Summable (fun x => weight x * f n x) ∧
    (∑' x : Site dd, weight x * f n x) ≤ β n

/-- The summable positive mass and moment bounds used after summing the diagram matrices.
The reflection identities and comparisons are Fitzner–van der Hofstad v2, §3.5, (3.60)–(3.62).
The five majorants are those of
the general method v2, Assumption 4.3, (4.31)–(4.33). `I` bounds the total directed mass and
the matrix inverse uses the dimension-ten ratio `20 p I / (1 - μₚ)` of manuscript line 1150. -/
def Coefficients.PositiveBounds (c : Coefficients) (p I : ℝ) : Prop :=
  0 < mu p ∧ mu p < 1 ∧ 0 ≤ I ∧ 20 * p * I / (1 - mu p) < 1 ∧
  (∀ n x, c.xi n (-x) = c.xi n x ∧ ∀ ι,
    c.directedXi n (opposite ι) (-x) = c.directedXi n ι x ∧
    c.psi n (opposite ι) (-x) = c.psi n ι x ∧
    ∀ κ, c.pi n (opposite ι) (opposite κ) (-x) = c.pi n ι κ x) ∧
  (∀ n x, 0 ≤ c.xi n x ∧ ∀ ι, 0 ≤ c.directedXi n ι x ∧
    0 ≤ c.psi n ι x ∧ c.psi n ι x ≤ p / mu p * c.xi n x ∧
    ∀ κ, 0 ≤ c.pi n ι κ x ∧ c.pi n ι κ x ≤ p * c.directedXi n ι x) ∧
  hasSummableMajorant c.xi (fun _ => 1) ∧ hasSummableMajorant c.xi normsq ∧
  ∀ ι, let f := fun n => c.directedXi n ι
    hasSummableMajorant f (fun _ => 1) ∧ hasSummableMajorant f normsq ∧
    hasSummableMajorant f (fun x => normsq (x - step ι)) ∧ (∑' n, ∑' x, f n x) ≤ I

private def signedFourier (f : ℕ → Site dd → ℝ) (k : Frequency) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * fourier (fun x => (f n x : ℂ)) k

/-- The denominator symbol `F` and numerator symbol `Φ` in (2.29), formed with the
alternating infinite-order coefficients. -/
def Coefficients.symbols (c : Coefficients) (p : ℝ) (k : Frequency) : ℂ × ℂ :=
  let A : Matrix Direction Direction ℂ := fun ι κ =>
    (if ι = κ then character k (step ι) else 0) + (if κ = opposite ι then (mu p : ℂ) else 0) +
      signedFourier (fun n => c.pi n ι κ) k
  let w := Matrix.vecMul (fun κ => 1 + signedFourier (fun n => c.psi n κ) k) A⁻¹
  ((mu p : ℂ) * ∑ ι, w ι,
    1 + signedFourier c.xi k - (mu p : ℂ) * ∑ ι, w ι * signedFourier (fun n => c.directedXi n ι) k)

end NoBLE

/-- [PROPOSITION] Fitzner–van der Hofstad, arXiv:1506.07977v2, Proposition 2.1 and §3.
The subcritical expansion uses the finite-order identities and the absolute remainder estimate.
Passing to (2.29) uses summable positive majorants and the inverse-matrix condition of the
general method, arXiv:1506.07969v2, Assumption 4.3 and Proposition 4.5. -/
structure NoBLEExpansionInput : Prop where
  /-- The finite-order expansion in Proposition 2.1 for nearest-neighbour percolation. -/
  finiteExpansion : ∀ p ∈ Ioo (0 : ℝ) pc, ∃ c : NoBLE.Coefficients, c.FiniteExpansion p
  /-- Absolute convergence and vanishing remainders under the positive bounds. The quotient
  uses the corresponding sum of coefficients in (2.29) and the split of the general method
  v2, (1.36), with finite absolute spatial moments in the two remainders. -/
  limitExpansion : ∀ p ∈ Ioo (0 : ℝ) pc, ∀ (c : NoBLE.Coefficients) (I : ℝ),
    Summable (tau p) → c.FiniteExpansion p → c.PositiveBounds p I →
    Summable (fun nx : ℕ × Site dd => |c.xi nx.1 nx.2|) ∧
    (∀ ι, Summable (fun nx : ℕ × Site dd => |c.directedXi nx.1 ι nx.2|) ∧
      Summable (fun nx : ℕ × Site dd => |c.psi nx.1 ι nx.2|) ∧
      ∀ κ, Summable (fun nx : ℕ × Site dd => |c.pi nx.1 ι κ nx.2|)) ∧
    (∀ M ≥ 1, Summable (fun x => |c.remainder M x|) ∧
      ∀ ι, Summable (fun x => |c.directedRemainder M ι x|)) ∧
    Tendsto (fun M => ∑' x, |c.remainder M x|) atTop (𝓝 0) ∧
    (∀ ι, Tendsto (fun M => ∑' x, |c.directedRemainder M ι x|) atTop (𝓝 0)) ∧
    ∃ data : QuotientData, data.HasSplit ∧ data.FourierEquationAt p ∧
      Summable (fun x => (1 + normsq x) * |data.remainderF x|) ∧
      Summable (fun x => (1 + normsq x) * |data.remainderΦ x|) ∧
      ∀ k ∈ torusBox, (data.F k : ℂ) = (c.symbols p k).1 ∧ (data.Φ k : ℂ) = (c.symbols p k).2

/-- [PROPOSITION] Fitzner–van der Hofstad, *Mean-field behavior for nearest-neighbor percolation
in d > 10*, arXiv:1506.07977v2, Proposition 2.1, §3, Theorem 1.4 and §7, (7.1)–(7.2). -/
structure FitznerVanDerHofstadInput : Prop where
  /-- Theorem 1.4, including the relative error, in dimensions at least eleven. -/
  twoPointAsymptotic : ∀ d : ℕ, 11 ≤ d → ∃ A C r₀ : ℝ, 0 < A ∧ 0 < C ∧ 0 < r₀ ∧
    ∀ x : Site d, r₀ ≤ latticeNorm x →
      |t_c 1 x * latticeNorm x ^ (d - 2) / (greenAsymptoticConstant d * A) - 1| ≤
        C * latticeNorm x ^ (-2 / (d : ℝ))
  /-- The estimates (7.1)–(7.2) for the calculation in dimension eleven. -/
  classicalTriangles :
    let f : Site 11 → ℝ := t_c 1
    let B := classicalBarTriangle f
    let T := classicalOpenTriangle (spreadPc 11 1 : ℝ) f
    B ≤ 53562 / 100000 ∧ T ≤ 28036 / 100000 ∧ T * (1 + 2 * B) < 1
  /-- The conditional subcritical expansion used in dimension ten. -/
  nobleExpansion : NoBLEExpansionInput

namespace Hara

/-- The classical numerator kernel in the convention of (1.20)–(1.21). -/
def numerator (lace : Site dd → ℝ) : Site dd → ℝ := fun x => (if x = 0 then 1 else 0) + lace x

/-- The classical denominator kernel in the convention of (1.20). -/
def stepKernel (lace : Site dd → ℝ) : Site dd → ℝ := fun x => (20 * pc) * conv J (numerator lace) x

/-- The critical Fourier representative defined by the classical lace quotient. -/
def criticalSymbol (lace : Site dd → ℝ) (k : Frequency) : ℝ :=
  fourierReal (numerator lace) k / (1 - fourierReal (stepKernel lace) k)

/-- The critical percolation representation (1.18)–(1.25) used in Lemmas 1.7–1.9. -/
def CriticalExpansion (lace : Site dd → ℝ) : Prop :=
  let K := fourierReal (stepKernel lace)
  let u := criticalSymbol lace
  Summable (fun x => |lace x|) ∧ Summable (fun x => normsq x * |lace x|) ∧
    (∃ h : ℕ → Site dd → ℝ, (∀ n x, 0 ≤ h n x) ∧
      Summable (fun nx : ℕ × Site dd => h nx.1 nx.2) ∧
      ∀ x, lace x = ∑' n, (-1 : ℝ) ^ n * h n x) ∧
    (∀ x, tau pc x = (inverseFourier (fun k => (u k : ℂ)) x).re) ∧
    Integrable u torusMeasure ∧ K 0 = 1 ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k ∈ torusBox, k ≠ 0 →
      c * (∑ i, k i ^ 2) ≤ 1 - K k ∧ 1 - K k ≤ C * (∑ i, k i ^ 2) ∧
      0 ≤ u k ∧ u k ≤ C / (∑ i, k i ^ 2)

private def weightedLine (β : ℝ) (x : Site dd) : ℝ≥0∞ :=
  ENNReal.ofReal (latticeNorm x ^ β * tau pc x)

private def line : Site dd → ℝ≥0∞ := fun x => ENNReal.ofReal (tau pc x)

/-- The supremum of Hara's weighted line (1.11). -/
def lineSup (β : ℝ) : ℝ≥0∞ := ⨆ x, weightedLine β x

/-- The supremum of Hara's weighted bubble (1.13). -/
def bubble (β γ : ℝ) : ℝ≥0∞ := ⨆ a, ∑' x : Site dd, weightedLine β x * weightedLine γ (a - x)

/-- The supremum of Hara's weighted triangle (1.14). -/
def triangle (β γ : ℝ) : ℝ≥0∞ := ⨆ a, ∑' x : Site dd, ∑' y : Site dd,
  if x = 0 ∧ y = 0 ∧ a = 0 then 0 else weightedLine β x * weightedLine γ (y - x) * line (a - y)

/-- The supremum of Hara's weighted square (1.15). -/
def square (γ : ℝ) : ℝ≥0∞ := ⨆ a, ∑' x : Site dd, ∑' y : Site dd, ∑' z : Site dd,
  if x = 0 ∧ y = 0 ∧ z = 0 ∧ a = 0 then 0 else
    weightedLine γ x * line (y - x) * line (z - y) * line (a - z)

/-- The supremum of Hara's weighted diagram (1.17) over both displacements. -/
def hDiagram (β : ℝ) : ℝ≥0∞ := ⨆ a, ⨆ b,
  ∑' x : Site dd, ∑' y : Site dd, ∑' z : Site dd, ∑' u : Site dd, ∑' v : Site dd,
  line z * line u * line (x - u) * weightedLine β x * line (y - x) * line (v - u) *
    line (z + a - v) * line (y + b - v)

/-- Absolute spatial moment of a classical lace coefficient. -/
def Moment (lace : Site dd → ℝ) (φ : ℝ) : Prop :=
  Summable (fun x => latticeNorm x ^ φ * |lace x|)

private def nonOdd (a : ℝ) : Prop := ∀ n : ℕ, a ≠ (2 * (n : ℝ) + 1)

/-- The two fractional weights allowed by Lemma 1.9 at moment `φ`. -/
def AllowedWeights (φ β γ : ℝ) : Prop :=
  0 ≤ β ∧ 0 ≤ γ ∧ nonOdd β ∧ nonOdd γ ∧ β ≤ (⌊φ⌋ : ℝ) ∧ γ ≤ (⌊φ⌋ : ℝ) ∧
    (β - (⌊β⌋ : ℝ)) + (γ - (⌊γ⌋ : ℝ)) < 1

/-- The pointwise and moment estimates of Hara v3, Lemmas 1.7 and 1.8(ii), once the
classical expansion and the marked-diagram smallness conditions have been established. -/
def MarkedEstimates (lace : Site dd → ℝ) : Prop :=
  (∀ a : ℝ, 0 < a → a < 10 →
    (∃ C : ℝ, 0 < C ∧ ∀ x, tau pc x ≤ C * max 1 (latticeNorm x) ^ (-a)) →
    ∃ C : ℝ, 0 < C ∧ ∀ x, x ≠ 0 → |lace x| ≤ C * max 1 (latticeNorm x) ^ (-2 * a)) ∧
  (∀ β γ : ℝ, 0 ≤ β → 0 ≤ γ → bubble β γ < ∞ → triangle 0 γ < ∞ →
    hDiagram β < ∞ → Moment lace (β + γ))

end Hara

/-- [PROPOSITION] Hara, *Decay of correlations in nearest-neighbor self-avoiding walk,
percolation, lattice trees and animals*, Ann. Probab. 36 (2008), arXiv:math-ph/0504021v3,
Lemmas 1.7–1.9, (1.62) and Corollary 1.6, specialized to dimension ten. -/
structure HaraInput : Prop where
  /-- Lemmas 1.7 and 1.8(ii), with the unquantified smallness threshold of the source. -/
  markedEstimates : ∃ ε : ℝ, 0 < ε ∧ ∀ lace : Site dd → ℝ,
    Hara.CriticalExpansion lace → Hara.bubble 2 0 < ENNReal.ofReal ε →
    Hara.triangle 0 0 < ENNReal.ofReal ε → Hara.hDiagram 2 < ∞ →
    Hara.MarkedEstimates lace
  /-- Lemma 1.9, giving the weighted line, bubble, triangle and square conditions. -/
  weightedDiagrams : ∀ (lace : Site dd → ℝ) (φ : ℝ), Hara.CriticalExpansion lace →
    1 < φ → Hara.Moment lace φ →
    (∀ a : ℝ, 0 ≤ a → Hara.nonOdd a → a ≤ φ → a < 8 → Hara.lineSup a < ∞) ∧
    (∀ β γ : ℝ, Hara.AllowedWeights φ β γ →
      (β + γ < 6 → Hara.bubble β γ < ∞) ∧ (β + γ < 4 → Hara.triangle β γ < ∞)) ∧
    (∀ γ : ℝ, 0 ≤ γ → Hara.nonOdd γ → γ ≤ (⌊φ⌋ : ℝ) → γ < 2 → Hara.square γ < ∞)
  /-- The moment update (1.62), with the marked-diagram estimate at the selected weights. -/
  momentUpdate : ∀ (lace : Site dd → ℝ) (φ ε : ℝ), Hara.CriticalExpansion lace →
    2 ≤ φ → 0 < ε → ε < 1 → Hara.Moment lace φ →
    let γ := min 4 (⌊φ⌋ : ℝ) - ε
    (Hara.bubble 2 γ < ∞ → Hara.triangle 0 γ < ∞ → Hara.hDiagram 2 < ∞ →
      Hara.Moment lace (2 + γ)) → Hara.hDiagram 2 < ∞ →
    Hara.Moment lace (min 6 ((⌊φ⌋ : ℝ) + 2) - ε)
  /-- Corollary 1.6, (1.41), at `d = 10` with (1.33)–(1.35) and (1.40). The radius is
  truncated at one, and (1.41) is written as a limit of the rescaled inverse coefficient. -/
  gaussianAsymptotic : ∀ g K : Site dd → ℝ,
    (∀ x σ sign, g (signedPermutation x σ sign) = g x ∧ K (signedPermutation x σ sign) = K x) →
    Summable (fun x => |g x|) → Summable (fun x => |K x|) →
    Summable (fun x => normsq x * |K x|) → (∑' x : Site dd, K x) = 1 →
    (∃ c : ℝ, 0 < c ∧ ∀ k ∈ torusBox, c * frequencyNorm k ^ 2 ≤ 1 - fourierReal K k) →
    (∃ C : ℝ, 0 < C ∧ ∀ x, |K x| ≤ C / max 1 (latticeNorm x) ^ 12 ∧
      |g x| ≤ C / max 1 (latticeNorm x) ^ 10) →
    let u := fun k => fourierReal g k / (1 - fourierReal K k)
    let K₁ := ∑' x : Site dd, normsq x * K x
    0 < K₁ ∧ Tendsto (fun x => (inverseFourier (fun k => (u k : ℂ)) x).re * normsq x ^ 4)
      cofinite (𝓝 (greenAsymptoticConstant dd * (∑' x : Site dd, g x) / K₁))

namespace BCHSS

/-- The unmarked first ladder block (4.14). -/
def B1 (p : ℝ) (s t u v : Site dd) : ℝ≥0∞ :=
  ENNReal.ofReal (20 * p * conv J (tau p) (v - t)) * ENNReal.ofReal (tau p (u - s))

/-- One of the two diagram types of the second ladder block (4.15). -/
def B2Type (p : ℝ) (secondType : Bool) (u v x y : Site dd) : ℝ≥0∞ :=
  let f := fun z => ENNReal.ofReal (tau p z)
  if secondType then
    if v = x then (∑' a : Site dd, f (a - x) * f (u - a) * f (y - a)) * f (y - u) else 0
  else f (v - u) * f (y - u) * f (x - v) * f (y - x)

/- The last leg is replaced by the bond-weighted kernel in the open triangle. -/
private def triangleWithLastLeg (p : ℝ) (last : Site dd → ℝ≥0∞) : ℝ≥0∞ :=
  let f := fun z => ENNReal.ofReal (tau p z)
  ⨆ a, ∑' x : Site dd, ∑' y : Site dd, f x * f (y - x) * last (a - y)

/-- The sum of both diagram types in (4.15). -/
def B2 (p : ℝ) (u v x y : Site dd) : ℝ≥0∞ := B2Type p false u v x y + B2Type p true u v x y

/-- The ordinary triangle supremum `T′ₚ`, with its trivial term at the origin. -/
def plainTriangle (p : ℝ) : ℝ≥0∞ := triangleWithLastLeg p (fun x => ENNReal.ofReal (tau p x))

/-- The open triangle supremum `Tₚ` in the positive-sum convention of (4.45). -/
def openTriangle (p : ℝ) : ℝ≥0∞ :=
  triangleWithLastLeg p (fun x => ENNReal.ofReal (20 * p * conv J (tau p) x))

/-- The product `Tₚ T′ₚ` in (4.45). -/
def triangleProduct (p : ℝ) : ℝ≥0∞ := openTriangle p * plainTriangle p

end BCHSS

/-- [PROPOSITION] Borgs–Chayes–van der Hofstad–Slade–Spencer, *Random subgraphs of finite
graphs II*, arXiv:math/0401070v1, (4.45) and the reversed chain following (4.57).
The positive-sum bounds are stated in the lattice form used in lines 510–515, **per diagram type**:
that paragraph records that "their proof bounds each of the two diagram types contributing to `B_2`
by `T T'`; their reversed chain following (4.57) satisfies the same estimate". The summed form over
`BCHSS.B2 = B2Type false + B2Type true` is `forward_sum` and `reverse_sum` below, by addition. -/
structure BCHSSInput : Prop where
  /-- One forward pair of blocks at fixed incoming endpoints, for a single diagram type. -/
  forward : ∀ p ∈ Icc (0 : ℝ) pc, ∀ type : Bool, ∀ s t,
    (∑' u : Site dd, ∑' v : Site dd, ∑' x : Site dd, ∑' y : Site dd,
      BCHSS.B1 p s t u v * BCHSS.B2Type p type u v x y) ≤ BCHSS.triangleProduct p
  /-- One reverse pair at fixed endpoints of the preceding diagram, for a single diagram type. -/
  reverse : ∀ p ∈ Icc (0 : ℝ) pc, ∀ type : Bool, ∀ u v,
    (∑' x : Site dd, ∑' y : Site dd, ∑' s : Site dd, ∑' t : Site dd,
      BCHSS.B2Type p type x y s t * BCHSS.B1 p s t u v) ≤ BCHSS.triangleProduct p

/-- [PROVED] The summed forward bound, by addition of the two diagram types. -/
theorem BCHSSInput.forward_sum (h : BCHSSInput) :
    ∀ p ∈ Icc (0 : ℝ) pc, ∀ s t : Site dd,
      (∑' u : Site dd, ∑' v : Site dd, ∑' x : Site dd, ∑' y : Site dd,
        BCHSS.B1 p s t u v * BCHSS.B2 p u v x y) ≤ 2 * BCHSS.triangleProduct p := by
  intro p hp s t
  have hf := h.forward p hp false s t
  have ht := h.forward p hp true s t
  have hsplit : (∑' u : Site dd, ∑' v : Site dd, ∑' x : Site dd, ∑' y : Site dd,
      BCHSS.B1 p s t u v * BCHSS.B2 p u v x y)
      = (∑' u : Site dd, ∑' v : Site dd, ∑' x : Site dd, ∑' y : Site dd,
          BCHSS.B1 p s t u v * BCHSS.B2Type p false u v x y)
        + ∑' u : Site dd, ∑' v : Site dd, ∑' x : Site dd, ∑' y : Site dd,
          BCHSS.B1 p s t u v * BCHSS.B2Type p true u v x y := by
    simp only [BCHSS.B2, mul_add, ENNReal.tsum_add]
  rw [hsplit, two_mul]
  exact add_le_add hf ht

/-- [PROVED] The summed reverse bound, by addition of the two diagram types. -/
theorem BCHSSInput.reverse_sum (h : BCHSSInput) :
    ∀ p ∈ Icc (0 : ℝ) pc, ∀ u v : Site dd,
      (∑' x : Site dd, ∑' y : Site dd, ∑' s : Site dd, ∑' t : Site dd,
        BCHSS.B2 p x y s t * BCHSS.B1 p s t u v) ≤ 2 * BCHSS.triangleProduct p := by
  intro p hp u v
  have hf := h.reverse p hp false u v
  have ht := h.reverse p hp true u v
  have hsplit : (∑' x : Site dd, ∑' y : Site dd, ∑' s : Site dd, ∑' t : Site dd,
      BCHSS.B2 p x y s t * BCHSS.B1 p s t u v)
      = (∑' x : Site dd, ∑' y : Site dd, ∑' s : Site dd, ∑' t : Site dd,
          BCHSS.B2Type p false x y s t * BCHSS.B1 p s t u v)
        + ∑' x : Site dd, ∑' y : Site dd, ∑' s : Site dd, ∑' t : Site dd,
          BCHSS.B2Type p true x y s t * BCHSS.B1 p s t u v := by
    simp only [BCHSS.B2, add_mul, ENNReal.tsum_add]
  rw [hsplit, two_mul]
  exact add_le_add hf ht

namespace BlancRenaudieHutchcroft

variable {V : Type} {Γ : SimpleGraph V}

abbrev Edges (Γ : SimpleGraph V) := ↥Γ.edgeSet
abbrev Oriented (Γ : SimpleGraph V) := {e : V × V // Γ.Adj e.1 e.2}
abbrev ViaSet (Γ : SimpleGraph V) := Set V × Set (Edges Γ)
abbrev Configuration (Γ : SimpleGraph V) := Edges Γ → unitInterval

private def law (Γ : SimpleGraph V) : Measure (Configuration Γ) :=
  Measure.infinitePi (fun _ : Edges Γ => (volume : Measure unitInterval))

private def bond (e : Oriented Γ) : Edges Γ := ⟨s(e.val.1, e.val.2), e.property⟩

private def opened (P : Edges Γ → unitInterval) (ω : Configuration Γ) (x y : V) : Prop :=
  ∃ h : Γ.Adj x y, ω ⟨s(x, y), h⟩ ≤ P ⟨s(x, y), h⟩

private def via (P : Edges Γ → unitInterval) (ω : Configuration Γ) (W : ViaSet Γ) (x y : V) : Prop :=
  Relation.ReflTransGen (opened P ω) x y ∧
    ¬ (x ∉ W.1 ∧ y ∉ W.1 ∧ Relation.ReflTransGen
      (fun a b => opened P ω a b ∧ a ∉ W.1 ∧ b ∉ W.1 ∧
        ∀ h : Γ.Adj a b, (⟨s(a, b), h⟩ : Edges Γ) ∉ W.2) x y)

private def clusterOff (P : Edges Γ → unitInterval) (ω : Configuration Γ)
    (e : Oriented Γ) (x : V) : Set V :=
  {y | Relation.ReflTransGen (fun a b => opened P ω a b ∧ s(a, b) ≠ (bond e).val) x y}

private def noCuttingBond (P : Edges Γ → unitInterval) (ω : Configuration Γ)
    (W : ViaSet Γ) (x y : V) : Prop :=
  via P ω W x y ∧ ¬ ∃ e : Oriented Γ, opened P ω e.val.1 e.val.2 ∧
    e.val.1 ∈ clusterOff P ω e x ∧ y ∈ clusterOff P ω e e.val.2 ∧
    y ∉ clusterOff P ω e x ∧ via P ω W x e.val.1

/-- The probability of an open connection. -/
def twoPoint (P : Edges Γ → unitInterval) (x y : V) : ℝ≥0∞ :=
  law Γ {ω | Relation.ReflTransGen (opened P ω) x y}

/-- The probability of a connection for which every open path meets `W`. -/
def onlyVia (P : Edges Γ → unitInterval) (W : ViaSet Γ) (x y : V) : ℝ≥0∞ :=
  law Γ {ω | via P ω W x y}

/-- The diagonal kernel supported on vertices of `W`. -/
def identityVia (W : ViaSet Γ) (x y : V) : ℝ≥0∞ := if x = y ∧ x ∈ W.1 then 1 else 0

/-- The initial coefficient given by the event of having no cutting bond. -/
def piZero (P : Edges Γ → unitInterval) (W : ViaSet Γ) (x y : V) : ℝ≥0∞ :=
  if x = y then 0 else law Γ {ω | noCuttingBond P ω W x y}

/-- Right multiplication by the inclusion probabilities and then the two-point matrix. -/
def mulPT (P : Edges Γ → unitInterval) (U : V → V → ℝ≥0∞) (x y : V) : ℝ≥0∞ :=
  ∑' e : Oriented Γ, U x e.val.1 * ENNReal.ofReal (P (bond e) : ℝ) * twoPoint P e.val.2 y

/-- The positive expectation operator in the first-pivotal decomposition. -/
def remainderOperator (P : Edges Γ → unitInterval) (U : ViaSet Γ → V → V → ℝ≥0∞)
    (W : ViaSet Γ) (x y : V) : ℝ≥0∞ :=
  if x = y then 0 else ∑' e : Oriented Γ,
    ∫⁻ ω, if noCuttingBond P ω W x e.val.1 then
      ENNReal.ofReal (P (bond e) : ℝ) * U (clusterOff P ω e x, ∅) e.val.2 y else 0 ∂law Γ

/-- The positive coefficients of the iterated first-pivotal expansion. -/
def piTerm (P : Edges Γ → unitInterval) (n : ℕ) : ViaSet Γ → V → V → ℝ≥0∞ :=
  if n = 0 then piZero P else
    (remainderOperator P)^[n] (fun W x y => identityVia W x y + piZero P W x y)

end BlancRenaudieHutchcroft

open BlancRenaudieHutchcroft in
/-- [PROPOSITION] Blanc-Renaudie and Hutchcroft, *Super-Brownian limits and the k-point
function for high-dimensional percolation*, arXiv:2607.22387v1, Lemma 2.1 and Theorem 2.3.
Theorem 2.3 supplies majorants in its high-dimensional or spread-out regimes. -/
structure BlancRenaudieHutchcroftInput : Prop where
  /-- Lemma 2.1 for a countable graph, written with the nonnegative remainder on the left. -/
  firstPivotal : ∀ (V : Type) [Countable V] (Γ : SimpleGraph V)
    (P : Edges Γ → unitInterval) (W : ViaSet Γ) (x y : V), x ≠ y →
    let U := fun a b => identityVia W a b + piZero P W a b
    let R := remainderOperator P (onlyVia P) W x y
    let main := mulPT P U x y
    R < ∞ ∧ main < ∞ ∧ onlyVia P W x y + R = U x y + main
  /-- Theorem 2.3 in the form of positive coefficient majorants and a vanishing remainder majorant. -/
  convergentMajorants : ∃ d₀ L₀ : ℕ, ∀ d L : ℕ, 1 ≤ L →
    (d₀ ≤ d ∨ (6 < d ∧ L₀ ≤ L)) →
    ∀ W : ViaSet (spreadGraph d L), W.1.Finite → W.2.Finite → (W.1.Nonempty ∨ W.2.Nonempty) →
    let P : Edges (spreadGraph d L) → unitInterval := fun _ => spreadPc d L
    ∃ (majorant : ℕ → Site d → Site d → ℝ≥0∞) (C : ℝ), 0 < C ∧
      (∀ n x y, piTerm P n W x y ≤ majorant n x y) ∧
      (∀ x y, Tendsto (fun n => mulPT P (majorant n) x y) atTop (𝓝 0)) ∧
      (∀ x, (∑' n, majorant n 0 x) ≤ ENNReal.ofReal (C * max 1 (latticeNorm x) ^ (6 - 2 * (d : ℝ))))

/-- The weighted simple-walk diagram in line 86 and Fitzner–van der Hofstad (3.27). -/
def greenWeighted (n l : ℕ) : Site dd → ℝ :=
  conv (conv (cpow G n) (Jpow l)) (fun x => normsq x * G x)

/-- [PROPOSITION] Fitzner–van der Hofstad, *Generalized approach to the non-backtracking lace
expansion*, arXiv:1506.07969v2, (3.27)–(3.30), restricted to the finite Green integrals in
dimension ten with `n = 0, 1`. -/
structure GeneralizedNoBLEInput : Prop where
  /-- The shifted Green integral formula (3.30). -/
  greenWeightIdentity : ∀ n ≤ 1, ∀ l x,
    greenWeighted n l x = greenIntegral (n + 2) (l + 1) x - greenIntegral (n + 3) l x / 10 +
      (∑ i : Fin dd, (greenIntegral (n + 3) l (x + 2 • basisSite i) +
        greenIntegral (n + 3) l (x - 2 • basisSite i))) / 200

end MSF10
