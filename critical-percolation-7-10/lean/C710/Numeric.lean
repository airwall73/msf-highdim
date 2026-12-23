module

public import C710.Statements
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section


/-! Exact parameters for the paper's numerical certificates. -/

noncomputable section
namespace C710.Numeric

open scoped ENNReal

/-! ## The decorated walk and the starting point, lines 534, 547 and 605–613 -/

def pTwo : ℝ := 16972096665 / 321732209477
def v : ℝ := 19
def q : ℝ := 1 / v
def K1 : ℝ := 290
def K2 : ℝ := 306
def H : ℝ := 342

/-- The square-decoration factor Lᵢ(s) after removing s choices at a site. -/
def decorationFactor (K s : ℝ) : ℝ := 1 + (K - s) / (v ^ 4 - H + s)

def L1 (s : ℝ) : ℝ := decorationFactor K1 s
def L2 (s : ℝ) : ℝ := decorationFactor K2 s

/-- The smaller starting probability in Appendix B, line 919. -/
def pStar : ℝ := 130269 / 2469601

/-- The three-state determinant Δ(p) in Appendix B, line 930. -/
def delta (p : ℝ) : ℝ := 1 - 18 * p - 18 * p ^ 2 - p ^ 3

/-- The vacant bond in the conditioning event of line 543. -/
def firstBondVacant : Set (Configuration 10) :=
  {ω | s((0 : Site 10), Pi.single 0 1) ∉ ω}

/-- Line 543. μₚ is p times the conditional disconnection probability given vacancy. -/
def mu (p : unitInterval) : ℝ :=
  let law := bondLaw nnSteps p
  (p : ℝ) * (law.real (firstBondVacant ∩ (connection 0 (Pi.single 0 1))ᶜ) /
    law.real firstBondVacant)

/-- Line 543. The multiplier 1.00262 in the first bootstrap function. -/
def cMu : ℝ := 100262 / 100000

def F1 (p : unitInterval) : ℝ := 19 * max (p : ℝ) (cMu * mu p)

/-- Lines 612–613. At a site with s forbidden squares take the worse of the two ratios. -/
def lossRatio (s : ℝ) : ℝ := max (L1 0 / L1 s) (L2 0 / L2 s)

/-- Two endpoints lose 36 choices each, and 36 further sites lose two each. -/
def decorationLoss : ℝ := lossRatio 36 ^ 2 * lossRatio 2 ^ 36

/-! ## The two classical diagrams, lines 816–821 -/

/-- B is the supremum of the critical triple convolution with the trivial return removed. -/
def barTriangle : ℝ≥0∞ :=
  ⨆ x, convPow (positiveTau nnSteps (pc nnSteps)) 3 x - (if x = 0 then 1 else 0 : ℝ≥0∞)

/-- V includes the prefactor 20 p_c and the initial J-step. -/
def openTriangle : ℝ≥0∞ :=
  ENNReal.ofReal (20 * (pc nnSteps : ℝ)) *
    ⨆ x, conv (positiveStep nnSteps) (convPow (positiveTau nnSteps (pc nnSteps)) 3) x

/-- Line 848. The common ceiling 0.811 in the nearest-neighbour block estimate. -/
def nnCeiling : ℝ≥0∞ := ENNReal.ofReal (811 / 1000)

/-! ## Appendix B. Paths and rejections -/

/-- The three-state extension matrix at degree 20, lines 923–928. -/
def extensionMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![1, 18, 0; 1, 17, 1; 1, 17, 0]

/-- The proposed solution h in lines 932–933. -/
def stateWeights (p : ℝ) : Fin 3 → ℝ :=
  ![(1 + p + p ^ 2) / delta p, (1 + p) / delta p, 1 / delta p]

/-- Line 1038. The upper bound 0.010087186 on B(p_*). -/
def budgetCeiling : ℝ := 10087186 / 1000000000

/-- Coefficient of χ(p_*) − 1 in the rejection inequality, line 990. -/
def rejectionCoeff (b : ℝ) : ℝ := (20 - 2) * b / 20 - (19 * pStar - 1)

/-! ## Upper tests and continuation, §§4.2–4.5 -/

/-- Lines 633 and 756. The normalized width 0.00787 equals 20 times the full p increment. -/
def width : ℝ := 787 / 100000

/-- Line 627. Right side of the bound on reciprocal susceptibility, at step y = 20u. -/
def reciprocalBound (gamma integral y : ℝ) : ℝ :=
  let M := 1 / (1054 / 1000 : ℝ) ^ 2 - 63 / 1000
  let B := 3 * 20 * ((alpha * gamma) ^ 4 * integral)
  1 / (15359 / 100 : ℝ) - 20 * (M * (y / 20) - B * (y / 20) ^ 2 / 2)

/-- Lines 625–635. The test lies below 0.054 and the bound is negative for every allowed input. -/
def lengthTest (ceiling y : ℝ) : Prop :=
  pTwo + y / 20 < 54 / 1000 ∧
    ∀ gamma integral : ℝ, 0 ≤ gamma → gamma ≤ ceiling → integral ≤ 405 / 1000 →
      reciprocalBound gamma integral y < 0

/-- Line 756. The jth endpoint, with j = 0 the starting parameter. -/
def endpoint (j : ℕ) : ℝ := pTwo + j * width / (5 * 20)

/-- Lines 776–780. The F₁ column from 1.0037880 to 1.0097692, indexed from zero. -/
def firstCeiling : Fin 5 → ℝ :=
  ![10037880 / 10 ^ 7, 10052833 / 10 ^ 7, 10067786 / 10 ^ 7,
    10082739 / 10 ^ 7, 10097692 / 10 ^ 7]

/-- Line 809. The upper estimate 0.063 + 3(0.00787)(1.25α)⁴(0.405). -/
def deletedCeiling : ℝ :=
  63 / 1000 + 3 * width * (125 / 100 * alpha) ^ 4 * (405 / 1000)

/-- Line 834. Right side for B in terms of I₃(0), I₃(e₁), I₄(0). -/
def barBound (i3 ie i4 : ℝ) : ℝ :=
  max (alpha ^ 3 * i3 - 1) (alpha ^ 3 * ie) + 3 * width * (5 / 4 * alpha) ^ 4 * i4

/-- Line 836. Right side for V, retaining the negative I₃(0) contribution. -/
def openBound (i2 i3 ie i4 : ℝ) : ℝ :=
  (20 * pTwo + width) *
    (alpha ^ 3 * ie + 3 * width * (5 / 4 * alpha) ^ 4 * (i4 - 2 * i3 + i2))

/-! ## Spread-out diagrams and quadrature -/

/-- Lines 453 and 516. The HKS bound at K₁ = 1.01 and K₂ = 1.09. -/
def spreadMajorant (m e1 e2 e3 : ℝ) : ℝ :=
  let k1 : ℝ := 101 / 100
  let k2 : ℝ := 109 / 100
  k1 * (1 / m) + k1 ^ 2 * (k2 * e1 + k2 ^ 2 * e2 + k2 ^ 3 * e3)

/-- Lines 426–439. Integral columns in millionths, with the last column in original units. -/
def spreadRow (m x y w r : ℝ) : Prop :=
  let a := spreadMajorant m (x / 10 ^ 6) (y / 10 ^ 6) (w / 10 ^ 6)
  0 ≤ a ∧ 2 * a * (1 + 3 * a) < r ∧ r < 1

/-- Lines 1618–1632. Sum of the dyadic, unit and tail errors at d = 10 and q = 48. -/
def quadratureCost (n : ℕ) (pi e : ℝ) : ℝ :=
  let b := 1 / (97 * (Nat.choose 96 48 : ℝ) ^ 2)
  (b * 2 ^ 96 * (5 / 2) ^ (n - 1) * (pi * 10 / 4) ^ 5 / (1 - 1 / 2 ^ (5 - n)) +
   b * 2 ^ (n - 1) * e ^ 2 +
   (pi * 10 / 8) ^ 5 / ((2 ^ 100) ^ (5 - n) * ((5 - n : ℕ) : ℝ))) /
    ((n - 1).factorial : ℝ)

/-! ## Geometry of the finite-range kernels -/

open Filter MeasureTheory
open scoped Topology

/-- The BCC directions in line 79, before choosing a connected component. -/
def bccSteps (d : ℕ) : Set (Site d) := {x | ∀ i, (x i).natAbs = 1}

/-- Lines 456 and 856. The full discrete ball used in the count b_d(R). -/
def fullBall (d R : ℕ) : Set (Site d) := {x | l1 x ≤ R}

/-- Line 424. Fourier integral e_h with the normalized torus measure of §2. -/
def walkIntegral {d : ℕ} (S : Set (Site d)) (h : ℕ) : ℝ :=
  ∫ k, stepSymbol S k ^ 2 * ((1 - stepSymbol S k)⁻¹) ^ h ∂torusMeasure d

/-- Lines 458, 480–481 and 486–490. All four tests of (11) for the ball. -/
def ballComparison (d R : ℕ) : Prop :=
  let m : ℝ := degree (ballSteps d R)
  let η := 1 / m
  let e := walkIntegral (ballSteps d R)
  let h2 := (m - 1 - (fullBall (d - 1) R).ncard) / m ^ 2
  let h3 := (3 * m + 1) / m ^ 3
  let k1 : ℝ := 101 / 100
  let k2 : ℝ := 109 / 100
  let n0 := e 1 + h2 + h3
  let n1 := (k1 * η + k1 ^ 2 * h2 + k1 ^ 3 * h3 + k1 ^ 4 * k2 * (e 1 - η)) / (k1 * k2)
  η ≤ 1 / 512 ∧ max (max (e 1) n0) n1 < 2144 / 10 ^ 6 ∧
    e 2 < 2678 / 10 ^ 6 ∧ e 3 < 4148 / 10 ^ 6

/-- Line 87. The logarithmic exponent formulation includes eventual strict positivity. -/
def exponentDecay {d : ℕ} (S : Set (Site d)) : Prop :=
  ∀ x : ℕ → Site d, Tendsto (fun n => euclidean (x n)) atTop atTop →
    (∀ᶠ n in atTop, 0 < tau S (pc S) (x n)) ∧
    Tendsto (fun n => Real.log (tau S (pc S) (x n)) / Real.log (euclidean (x n)))
      atTop (𝓝 (2 - (d : ℝ)))

/-- Lines 81–87. Least positive successful radius, used only with a witness. -/
def leastRadius (d : ℕ) (P : Set (Site d) → Prop) : ℕ :=
  sInf {R : ℕ | 0 < R ∧ P (ballSteps d R)}

/-- Lines 1648–1649. The specified endpoint has nine ones and a final zero. -/
def nineTarget : Site 10 := fun j => if j = Fin.last 9 then 0 else 1

/-- A word of nearest-neighbour displacements, starting at the origin. -/
abbrev NineWord := Fin 9 → Site 10

/-- The undirected bond traversed after the first i displacements. -/
def wordBond (w : NineWord) (i : Fin 9) : Sym2 (Site 10) :=
  let x := ∑ k ∈ Finset.Iio i, w k
  s(x, x + w i)

/-- The actual nine-step trails to the endpoint in Appendix E.2. -/
def nineTrails : Set NineWord :=
  {w | (∀ i, w i ∈ nnSteps) ∧ ∑ i, w i = nineTarget ∧ Function.Injective (wordBond w)}

/-- Read the positive axes in permutation order. -/
def axisWord (σ : Equiv.Perm (Fin 9)) : NineWord :=
  fun i => Pi.single (σ i).castSucc 1

/-- Punctured continuum ball for the HHS kernel of line 79. -/
def continuumBall (d : ℕ) : Set (Frequency d) :=
  {y | 0 < ∑ j, |y j| ∧ ∑ j, |y j| ≤ 1}

/-- The HHS density h has unit integral and vanishes at zero. -/
def ballDensity (d : ℕ) : Frequency d → ℝ :=
  (continuumBall d).indicator (fun _ => (volume.real (continuumBall d))⁻¹)

/-- HHS (1.3), with the spread parameter specialized to the positive integer radius. -/
def sampledKernel {d : ℕ} (h : Frequency d → ℝ) (R : ℕ) (x : Site d) : ℝ :=
  h (fun j => (x j : ℝ) / R) / ∑' y : Site d, h (fun j => (y j : ℝ) / R)

end C710.Numeric
