import MSF10.Functionals

/-! Fourier notation on the centred frequency box of the ten-dimensional lattice. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open WP2 (Site)

/-- A real frequency coordinate for each lattice axis. -/
abbrev Frequency := Fin dd → ℝ

/-- The pairing between a frequency and a lattice site. -/
def phase (k : Frequency) (x : Site dd) : ℝ := ∑ i, k i * (x i : ℝ)

/-- The character with positive exponent `exp(i k · x)`. -/
def character (k : Frequency) (x : Site dd) : ℂ :=
  Complex.exp (Complex.I * (phase k x : ℂ))

/-- The Fourier series of an absolutely summable kernel, with positive exponent. -/
def fourier (f : Site dd → ℂ) (k : Frequency) : ℂ :=
  ∑' x : Site dd, f x * character k x

/-- The real part of the Fourier series of a real kernel. For an even kernel the series is real. -/
def fourierReal (f : Site dd → ℝ) (k : Frequency) : ℝ :=
  (fourier (fun x => (f x : ℂ)) k).re

/-- The centred box representing one period in every frequency coordinate. -/
def torusBox : Set Frequency := Icc (fun _ => -Real.pi) (fun _ => Real.pi)

/-- Lebesgue measure on the frequency box, divided by `(2π)^10`. -/
def torusMeasure : Measure Frequency :=
  (ENNReal.ofReal ((2 * Real.pi) ^ dd))⁻¹ • volume.restrict torusBox

/-- Integration against normalized measure on the frequency box. -/
def torusIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Frequency → E) : E :=
  ∫ k, u k ∂torusMeasure

/-- The inverse Fourier coefficient, with negative exponent. -/
def inverseFourier (u : Frequency → ℂ) (x : Site dd) : ℂ :=
  torusIntegral (fun k => u k * character (-k) x)

/-- The step symbol `j` of the manuscript. -/
def stepSymbol : Frequency → ℝ := fourierReal J

/-- The Green symbol `(1 - j)⁻¹`. Pointwise estimates use it away from zero in the box. -/
def greenSymbol (k : Frequency) : ℝ := (1 - stepSymbol k)⁻¹

/-- The real Green coefficient `I_{n,l}(x)`, defined by the frequency integral. -/
def greenIntegral (n l : ℕ) (x : Site dd) : ℝ :=
  (inverseFourier (fun k => ((greenSymbol k ^ n * stepSymbol k ^ l : ℝ) : ℂ)) x).re

/-- Differentiation in one frequency coordinate along its unit vector. -/
def coordDeriv (i : Fin dd) (u : Frequency → ℝ) (k : Frequency) : ℝ :=
  deriv (fun t : ℝ => u (k + Pi.single i t)) 0

/-- The `n`th pure derivative in frequency coordinate `i`, with order zero equal to `u`. -/
def coordDerivIter (i : Fin dd) (n : ℕ) (u : Frequency → ℝ) : Frequency → ℝ :=
  (coordDeriv i)^[n] u

/-- Euclidean length in the centred frequency coordinates. -/
def frequencyNorm (k : Frequency) : ℝ := Real.sqrt (∑ i, k i ^ 2)

/-- Periodicity by `2π` independently in every coordinate. -/
def TorusPeriodic (u : Frequency → ℝ) : Prop :=
  ∀ i : Fin dd, Function.Periodic u (Pi.single i (2 * Real.pi))

/-- The distributional pure derivative on the torus, tested against smooth periodic functions. -/
def HasTorusWeakCoordDeriv (i : Fin dd) (n : ℕ) (u v : Frequency → ℝ) : Prop :=
  Integrable u torusMeasure ∧ Integrable v torusMeasure ∧
  ∀ φ : Frequency → ℝ, TorusPeriodic φ → ContDiff ℝ ⊤ φ →
    torusIntegral (fun k => v k * φ k) =
      (-1 : ℝ) ^ n * torusIntegral (fun k => u k * coordDerivIter i n φ k)

/-- The sum of the pure second frequency derivatives. -/
def laplacian (u : Frequency → ℝ) (k : Frequency) : ℝ :=
  ∑ i, coordDeriv i (coordDeriv i u) k

/-- [PROPOSITION] The square-summable extension of Plancherel, with its inverse coefficients. -/
def fourierL2Plancherel : Prop :=
  ∀ f : Site dd → ℂ, Summable (fun x => ‖f x‖ ^ 2) →
    ∃ u : Frequency → ℂ, MemLp u 2 torusMeasure ∧
      (∀ x, inverseFourier u x = f x) ∧
      torusIntegral (fun k => ‖u k‖ ^ 2) = ∑' x, ‖f x‖ ^ 2

/- OdeBlock uses these exports in its proof signatures. FourierTheorems gives
   the proofs the original qualified names. -/
namespace FourierStatements

/-- [PROPOSITION] Character orthogonality for normalized box measure. -/
def characterOrthogonality : Prop :=
  ∀ x : Site dd, torusIntegral (fun k => character k x) = if x = 0 then 1 else 0

/-- [PROPOSITION] Fourier transformation of convolution for summable real kernels. -/
def fourierConvolution : Prop :=
  ∀ f g : Site dd → ℝ, Summable (fun x => |f x|) → Summable (fun x => |g x|) →
    ∀ k, fourier (fun x => (conv f g x : ℂ)) k =
      fourier (fun x => (f x : ℂ)) k * fourier (fun x => (g x : ℂ)) k

end FourierStatements

export FourierStatements (characterOrthogonality fourierConvolution)

end MSF10
