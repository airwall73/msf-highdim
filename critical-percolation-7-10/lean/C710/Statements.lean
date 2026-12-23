module

public import C710.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section


/-!
The four named propositions of paper.tex, identified by TeX labels.
The PDF numbers them consecutively, from 1 through 4.
-/

noncomputable section

namespace C710

open Filter MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ}

/-- The filter |x|₂ → ∞, without any restriction on direction. -/
def atInfinity (d : ℕ) : Filter (Site d) := comap euclidean atTop

/-- Equation (1). The same positive real amplitude works along every escaping sequence. -/
def criticalAsymptotic (S : Set (Site d)) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ x : ℕ → Site d, Tendsto (fun n => euclidean (x n)) atTop atTop →
    Tendsto (fun n => tau S (pc S) (x n) / (A * euclidean (x n) ^ (2 - (d : ℝ))))
      atTop (𝓝 1)

/-- Theorem 1.1 (th, lines 57–77), including every unit cube in d ≥ 7. -/
def claim_main : Prop :=
  criticalAsymptotic (ballSteps 7 4) ∧
  criticalAsymptotic (ballSteps 8 3) ∧
  criticalAsymptotic (ballSteps 9 3) ∧
  criticalAsymptotic (ballSteps 10 1) ∧
  ∀ d : ℕ, 7 ≤ d → criticalAsymptotic (cubeSteps d)

/-! ## Fourier conventions and the two uniform estimates -/

abbrev Frequency (d : ℕ) := Fin d → ℝ

def torusBox (d : ℕ) : Set (Frequency d) :=
  Set.Icc (fun _i => -Real.pi) (fun _i => Real.pi)

def torusMeasure (d : ℕ) : Measure (Frequency d) :=
  (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹ • volume.restrict (torusBox d)

def frequencyNorm (k : Frequency d) : ℝ := Real.sqrt (∑ i, k i ^ 2)

def character (k : Frequency d) (x : Site d) : ℂ :=
  Complex.exp (Complex.I * ((∑ i, k i * (x i : ℝ) : ℝ) : ℂ))

/-- Fourier series for summable spatial kernels. Used for subcritical τ, D and
the moment-controlled N,F. Critical T is specified by inverse coefficients below. -/
def fourier (f : Site d → ℝ) (k : Frequency d) : ℂ :=
  ∑' x : Site d, (f x : ℂ) * character k x

def inverseCoeff (u : Frequency d → ℂ) (x : Site d) : ℂ :=
  ∫ k, u k * character (-k) x ∂torusMeasure d

def stepSymbol (S : Set (Site d)) (k : Frequency d) : ℝ :=
  (fourier (stepKernel S) k).re

/-- Equation (2), with existence of the two pure derivatives along the full
periodic extension, also at faces of the centred box. -/
def fourierBound (S : Set (Site d)) (p : unitInterval) (C : ℝ) : Prop :=
  ∀ k ∈ torusBox d, k ≠ 0 → ∀ i : Fin d,
    let line := fun t : ℝ => fourier (tau S p) (k + Pi.single i t)
    DifferentiableAt ℝ line 0 ∧ DifferentiableAt ℝ (deriv line) 0 ∧
    ∀ j : ℕ, j ≤ 2 → ‖iteratedDeriv j line 0‖ ≤ C / frequencyNorm k ^ (2 + j)

/-- Extended nonnegative sums keep divergence visible in the diagram estimates. -/
abbrev PositiveKernel (d : ℕ) := Site d → ℝ≥0∞

def conv (f g : PositiveKernel d) (x : Site d) : ℝ≥0∞ :=
  ∑' y : Site d, f y * g (x - y)

def convPow (f : PositiveKernel d) : ℕ → PositiveKernel d
  | 0 => fun x => if x = 0 then 1 else 0
  | n + 1 => conv (convPow f n) f

def positiveTau (S : Set (Site d)) (p : unitInterval) : PositiveKernel d :=
  fun x => ENNReal.ofReal (tau S p x)

def positiveStep (S : Set (Site d)) : PositiveKernel d :=
  fun x => ENNReal.ofReal (stepKernel S x)

/-- The smeared line z D * T_z, with z = mp. -/
def smeared (S : Set (Site d)) (p : unitInterval) : PositiveKernel d :=
  fun x => ENNReal.ofReal (z S p) * conv (positiveStep S) (positiveTau S p) x

/-- v_z at z = mp. -/
def vDiagram (S : Set (Site d)) (p : unitInterval) : ℝ≥0∞ :=
  ⨆ x, conv (smeared S p) (convPow (positiveTau S p) 2) x

/-- t_z at z = mp. -/
def tDiagram (S : Set (Site d)) (p : unitInterval) : ℝ≥0∞ :=
  ⨆ x, convPow (positiveTau S p) 3 x

/-- Equation (3) at one parameter. -/
def blockBound (S : Set (Site d)) (p : unitInterval) (ρ : ℝ≥0∞) : Prop :=
  2 * vDiagram S p * tDiagram S p ≤ ρ

/-- Proposition 1.2 (prop:criterion, lines 114–122). One left neighbourhood
and one pair of constants work simultaneously for (2) and (3). -/
def claim_spatialCriterion : Prop :=
  ∀ (d : ℕ) (S : Set (Site d)), 7 ≤ d → Admissible S →
    (∃ (z₀ C : ℝ) (ρ : ℝ≥0∞), z₀ < zc S ∧ 0 < C ∧ ρ < 1 ∧
      ∀ p : unitInterval, z₀ < z S p → z S p < zc S →
        fourierBound S p C ∧ blockBound S p ρ) →
    criticalAsymptotic S

/-! ## The half-step and its endpoint -/

/-- Equation (9). The inverse coefficient clause encodes the a.e. quotient
identity without summing the critical two-point function. The value of the
quotient at zero does not affect the integral. -/
def infrared (T N F : Site d → ℝ) (c₀ : ℝ) : Prop :=
  let u := fourier F
  let quotient := fun k => fourier N k / u k
  0 < c₀ ∧
  (∃ c : ℝ, 0 < c ∧ ∀ k ∈ torusBox d,
    (u k).im = 0 ∧ c * frequencyNorm k ^ 2 ≤ (u k).re) ∧
  Asymptotics.IsLittleO (𝓝 0)
    (fun k => u k - ((c₀ * frequencyNorm k ^ 2 : ℝ) : ℂ))
    (fun k : Frequency d => frequencyNorm k ^ 2) ∧
  Integrable quotient (torusMeasure d) ∧
  ∀ x : Site d, inverseCoeff quotient x = (T x : ℂ)

/-- r^s f belongs to ℓ^(5/3) for counting measure. -/
def weightedLp (f : Site d → ℝ) (s : ℝ) : Prop :=
  Summable (fun x => |bracket x ^ s * f x| ^ (5 / 3 : ℝ))

def gaussianAmplitude (N : Site d → ℝ) (c₀ : ℝ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2 - 1) / (4 * Real.pi ^ ((d : ℝ) / 2)) *
    ((fourier N 0).re / c₀)

/-- Lemma 2.3 (deconv, lines 325–333 of revision 9df3e54).
The Gaussian amplitude must be nonzero. The D-family proof allows
asymmetric N and derives evenness of F from the real symbol. -/
def claim_deconvolution : Prop :=
  ∀ (d : ℕ) (T N F : Site d → ℝ) (s c₀ : ℝ),
    7 ≤ d → 9 / 2 ≤ s → s ≤ (d : ℝ) - 2 →
    infrared T N F c₀ → (fourier N 0).re ≠ 0 →
    Summable (fun x => bracket x ^ (9 / 4 : ℝ) * (|N x| + |F x|)) →
    weightedLp N s → weightedLp F s →
    (s < (d : ℝ) - 2 →
      Asymptotics.IsBigO (atInfinity d) T (fun x => bracket x ^ (-s))) ∧
    (s = (d : ℝ) - 2 →
      Asymptotics.IsEquivalent (atInfinity d) T
        (fun x => gaussianAmplitude N c₀ * euclidean x ^ (2 - (d : ℝ))))

/-! ## Nearest neighbours in dimension ten -/

def nnSteps : Set (Site 10) := ballSteps 10 1

def alpha : ℝ := 18 / 19

/-- The normalized Fourier supremum of §4. The transform is real by symmetry. -/
def F2 (p : unitInterval) : ℝ :=
  alpha⁻¹ * sSup ((fun k => (1 - stepSymbol nnSteps k) *
    (fourier (tau nnSteps p) k).re) '' torusBox 10)

/-- W_{n,l,p} = (|·|₂² τ_p) * τ_p^{*n} * J^{*l}. -/
def W (p : unitInterval) (n l : ℕ) : PositiveKernel 10 :=
  let f := positiveTau nnSteps p
  conv (conv (fun x => ENNReal.ofReal (euclidean x ^ 2) * f x) (convPow f n))
    (convPow (positiveStep nnSteps) l)

def offOriginSup (f : PositiveKernel 10) : ℝ≥0∞ := ⨆ x : Site 10, ⨆ (_ : x ≠ 0), f x

/-- The six entries in the printed order, with only the first evaluated at zero. -/
def weights (p : unitInterval) : Fin 6 → ℝ≥0∞ :=
  ![W p 1 6 0, offOriginSup (W p 0 0), offOriginSup (W p 1 0),
    offOriginSup (W p 1 1), offOriginSup (W p 1 2), offOriginSup (W p 1 3)]

/-- A closed bootstrap box. The sign check retains the real order even for
an arbitrary proposed improved bound c' below zero. -/
def inBox (p : unitInterval) (g : ℝ) (c : Fin 6 → ℝ) : Prop :=
  F2 p ≤ g ∧ ∀ i, 0 ≤ c i ∧ weights p i ≤ ENNReal.ofReal (c i)

/-- Proposition 4.1 (firstexit, lines 536–542). The improved constants are
fixed across all subintervals. The endpoint b may exceed the critical point. -/
def claim_firstExit : Prop :=
  ∀ (a : unitInterval) (b g g' : ℝ) (c c' : Fin 6 → ℝ),
    (a : ℝ) ≤ b → a < pc nnSteps → 0 < g → (∀ i, 0 < c i) →
    F2 a < g → (∀ i, weights a i < ENNReal.ofReal (c i)) →
    g' < g → (∀ i, c' i < c i) →
    (∀ p : unitInterval, a ≤ p → (p : ℝ) ≤ b → p < pc nnSteps →
      (∀ q ∈ Set.Icc a p, inBox q g c) → inBox p g' c') →
    ∀ p : unitInterval, a ≤ p → (p : ℝ) ≤ b → p < pc nnSteps →
      inBox p g' c' ∧ ∀ k ∈ torusBox 10, k ≠ 0 →
        (fourier (tau nnSteps p) k).re ≤ alpha * g / (1 - stepSymbol nnSteps k)

end C710
