import MSF10.InputDefinitions
import MSF10.Numeric
import MSF.Highdim.MainTheorem

/-! Statement-only layer for the labelled Dec6 manuscript. Numbers follow `inventory-labels.tsv`. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open MSF.Highdim (MeanField spreadAdj spreadCluster spreadLaw spreadOpened)
open WP2 (Site rad)
open scoped Classical ENNReal Topology

/-- [PROPOSITION] The six literature inputs and the real-valued numerical enclosures assumed
for the dimension-ten development. The Fitzner–van der Hofstad input includes the NoBLE
expansion. Claim 22 derives the mean-field condition from the critical asymptotic. -/
def mainHypotheses : Prop :=
  FitznerVanDerHofstadInput ∧ HaraInput ∧ BCHSSInput ∧ BlancRenaudieHutchcroftInput ∧
    GeneralizedNoBLEInput ∧ NumericCertificate

/-- The pointwise infrared comparison on the punctured frequency box. -/
def InfraredBound (p g : ℝ) : Prop :=
  ∀ k ∈ torusBox, k ≠ 0 → fourierReal (tau p) k ≤ g * greenSymbol k

/-- [PROPOSITION] `claim:setup`, lines 46–69. The left endpoint belongs to the subcritical
probability interval, so every prefix at a tested point is admissible for `prop:firstexit`. -/
def claim01 : Prop :=
  pTwo = 16972096665 / 321732209477 ∧
  ∀ (a b g g' : ℝ) (c c' : Fin 6 → ℝ), 0 ≤ a → a < pc → 0 < g → (∀ i, 0 < c i) →
    F2 a < g → (∀ i, box a i < c i) → g' < g → (∀ i, c' i < c i) →
    (∀ p : ℝ, Icc a p ⊆ Icc a b ∩ Ico 0 pc → a ≤ p →
      (∀ q ∈ Icc a p, F2 q ≤ g ∧ ∀ i, box q i ≤ c i) →
      F2 p ≤ g' ∧ ∀ i, box p i ≤ c' i) →
    ∀ p ∈ Icc a b ∩ Ico 0 pc, F2 p ≤ g' ∧ (∀ i, box p i ≤ c' i) ∧ InfraredBound p (alpha * g)

/-- [PROPOSITION] `claim:firstexit-proof`, lines 70–71. A common exponential majorant on each
compact subcritical interval gives weighted summability and continuity of every bootstrap supremum. -/
def claim02 : Prop :=
  ∀ a b : ℝ, Icc a b ⊆ Ico 0 pc →
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ p ∈ Icc a b, ∀ x : Site dd,
      tau p x ≤ C * Real.exp (-c * latticeNorm x)) ∧
    (∀ m : ℕ, ∀ p ∈ Icc a b, Summable (fun x => (1 + latticeNorm x) ^ m * tau p x) ∧
      Tendsto (fun q => ∑' x : Site dd, (1 + latticeNorm x) ^ m * |tau q x - tau p x|)
        (𝓝[Icc a b] p) (𝓝 0)) ∧
    ContinuousOn F2 (Icc a b) ∧ ∀ i, ContinuousOn (fun p => box p i) (Icc a b)

/-- [PROPOSITION] `claim:F1`, lines 72–75. Square detours give `F₁(p) = 19p` from the starting parameter on. -/
def claim03 : Prop :=
  ∀ p ∈ Icc pTwo 1,
    cMu * mu p ≤ cMu * p * (1 - pTwo ^ 3) ^ 18 ∧
      cMu * p * (1 - pTwo ^ 3) ^ 18 < p ∧ F1 p = 19 * p

/-- [PROPOSITION] `claim:p2-comparison`, lines 76–80. Square insertion compares the starting
two-point function with the random-walk Green function and gives the susceptibility lower bound. -/
def claim04 : Prop :=
  let q : ℝ := 1 / 19
  let L₁ : ℝ := 1 + 290 / (19 ^ 4 - 342)
  let L₂ : ℝ := 1 + 306 / (19 ^ 4 - 342)
  pTwo = q * (2 * L₁ * L₂) / (L₁ + L₂) ∧
    (∀ x : Site dd, tau pTwo x ≤ alpha * G x) ∧
    pStar < pTwo ∧ 15359 / 100 < chi pStar ∧ chi pStar ≤ chi pTwo

/-- The determinant of the three-state restricted-path system in line 81. -/
def subcriticalPolynomial (p : ℝ) : ℝ := 1 - 18 * p - 18 * p ^ 2 - p ^ 3

/-- [PROPOSITION] `claim:p2-subcritical`, lines 81–84. The three-state determinant criterion
gives finite susceptibility and places the starting parameter strictly below criticality. -/
def claim05 : Prop :=
  (∀ p ∈ Icc (0 : ℝ) 1, 0 < subcriticalPolynomial p → Summable (tau p)) ∧
    222 / 10^6 < subcriticalPolynomial pTwo ∧ pTwo < pc

private def greenShellSup (n r : ℕ) : ℝ := latticeShellSup (cpow G n) r

/-- [PROPOSITION] `claim:initial-weights`, lines 85–109. Green function convolutions give the
exterior bound, the six starting caps and the initial Fourier estimate. -/
def claim06 : Prop :=
  let exterior := fun n => greenShellSup (n + 2) 8 + greenShellSup (n + 3) 6 / 10
  (∀ x : Site dd, greenWeighted 0 0 x = normsq x * G x ∧
    greenWeighted 1 0 x = (cpow G 3 x + (normsq x - 1) * cpow G 2 x) / 3) ∧
  (∀ n ≤ 1, ∀ l x, greenWeighted n l x = conv (Jpow l) (greenWeighted n 0) x ∧
    W pTwo n l x ≤ alpha ^ (n + 1) * greenWeighted n l x) ∧
  (∀ n ≤ 1, ∀ l x, 8 ≤ latticeL1 x → greenWeighted n l x ≤ exterior n) ∧
  exterior 0 < 825 / 10^6 ∧ exterior 1 < 9449 / 10^6 ∧
  (∀ i, box pTwo i ≤ tightInitialWeightCaps i) ∧ F2 pTwo < 23 / 20

/-- [PROPOSITION] `claim:del-susc`, lines 110–125. The deleted-edge triangle controls the
lower differential bound on the reciprocal of the susceptibility. -/
def claim07 : Prop :=
  ∀ u v : Site dd, spreadAdj 1 u v → ∀ p ∈ Ioo (0 : ℝ) pc,
    DifferentiableAt ℝ chi p ∧ deriv chi p / chi p ^ 2 ≥ 20 * ((1 + p)⁻¹ ^ 2 - deletedTriangle u v p)

/-- [PROPOSITION] `claim:del-trider`, lines 126–134. The Fourier bootstrap bounds the derivative
of the deleted-edge triangle by a fourfold two-point convolution and a finite return integral. -/
def claim08 : Prop :=
  Integrable (fun k => stepSymbol k ^ 2 * greenSymbol k ^ 4) torusMeasure ∧
  ∀ u v : Site dd, spreadAdj 1 u v → ∀ a b g : ℝ, Icc a b ⊆ Ioo 0 pc →
    (∀ p ∈ Icc a b, InfraredBound p g) → ∀ p ∈ Icc a b,
    (∀ x y : Site dd, DifferentiableAt ℝ (fun q => deletedTau q u v x y) p ∧
      deriv (fun q => deletedTau q u v x y) p ≤ 20 * V p 2 1 (y - x)) ∧
    (∀ k ∈ torusBox, 0 ≤ fourierReal (tau p) k) ∧
    DifferentiableAt ℝ (deletedTriangle u v) p ∧
    deriv (deletedTriangle u v) p ≤ 3 * 20 * V p 4 1 (v - u) ∧
    3 * 20 * V p 4 1 (v - u) = 3 * 20 * V p 4 2 0 ∧
    3 * 20 * V p 4 2 0 ≤ 3 * 20 * g ^ 4 * returnIntegral

/-- [PROPOSITION] `claim:punctured-edge`, lines 135–155. The square insertion preserving a
deleted bond bounds the punctured kernel, the deleted-edge triangle and the return integral. -/
def claim09 : Prop :=
  decorationLoss < 100111 / 100000 ∧ returnIntegral < 405 / 1000 ∧
  (∀ n : ℕ, 100 ≤ n → Jpow (2 * n) 0 ≤ 2 / (n : ℝ) ^ 5) ∧
  (returnIntegral = ∑' n : ℕ, (Nat.choose (2 * n + 1) 3 : ℝ) * Jpow (2 * n) 0) ∧
  ∀ u v : Site dd, spreadAdj 1 u v →
    let Bₑ := puncturedWalkKernel u v (1 / 19)
    (∀ a b, deletedTau pTwo u v a b ≤ decorationLoss * Bₑ a b) ∧
    deletedTriangle u v pTwo ≤ decorationLoss ^ 3 * matrixPow Bₑ 3 u v ∧
    matrixPow Bₑ 3 u v < 62166 / 10^6 ∧ deletedTriangle u v pTwo < 63 / 1000

/-- [PROPOSITION] `claim:exit-length`, lines 156–171. Integrating the susceptibility inequality
before exit gives the reciprocal bound and the three strict time limits. -/
def claim10 : Prop :=
  ∀ (p Γ₂ : ℝ), p ∈ Ico pTwo pc → 15359 / 100 < chi pTwo →
    (∀ q ∈ Icc pTwo p, InfraredBound q (alpha * Γ₂)) →
    let u := p - pTwo
    let M : ℝ := (1054 / 1000)⁻¹ ^ 2 - 63 / 1000
    let B : ℝ := 3 * 20 * (alpha * Γ₂) ^ 4 * returnIntegral
    (pTwo + u ≤ 54 / 1000 → 0 < 1 / chi (pTwo + u) ∧
      1 / chi (pTwo + u) ≤ 100 / 15359 - 20 * (M * u - B * u ^ 2 / 2)) ∧
    (Γ₂ ≤ 5 / 4 → 20 * u < 787 / 100000) ∧
    (Γ₂ ≤ 13 / 10 → 20 * u < 79 / 10000) ∧
    (Γ₂ ≤ 7 / 5 → 20 * u < 793 / 100000)

private def fullWalkKernel : LatticeMatrix := fun a b => alpha * G (b - a)

private def fullWalkInverse (q : ℝ) : LatticeMatrix := fun a b =>
  (matrixId a b - q * (if spreadAdj 1 a b then 1 else 0) + q ^ 2 * 19 * matrixId a b) / (1 - q ^ 2)

private def punctureCorrection (q : ℝ) (u v : Site dd) : LatticeMatrix := fun a b =>
  if a = b ∧ (a = u ∨ a = v) then -q ^ 2 / (1 - q ^ 2)
  else if s(a, b) = s(u, v) then q / (1 - q ^ 2) else 0

private def parityForm (A : LatticeMatrix) (σ : ℝ) (u v : Site dd) : ℝ :=
  (A u u + A v v + σ * (A u v + A v u)) / 2

/-- [PROPOSITION] `claim:punctured-resolvent`, lines 172–194. The rank-two correction has
two endpoint parity sectors whose resolvent identities determine the punctured cube. -/
def claim11 : Prop :=
  ∀ u v : Site dd, spreadAdj 1 u v →
    let q : ℝ := 1 / 19
    let Bₑ := puncturedWalkKernel u v q
    let inverse := fullWalkInverse q
    let puncturedInverse := inverse + punctureCorrection q u v
    let F := fun σ n => parityForm (matrixPow fullWalkKernel n) σ u v
    let E := fun σ => parityForm (matrixPow Bₑ 3) σ u v
    (matrixMul fullWalkKernel inverse = matrixId ∧ matrixMul inverse fullWalkKernel = matrixId) ∧
    (matrixMul Bₑ puncturedInverse = matrixId ∧ matrixMul puncturedInverse Bₑ = matrixId) ∧
    (∀ σ ∈ ({-1, 1} : Set ℝ),
      let c := σ * q / (1 + σ * q)
      let h := 1 + c * F σ 1
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        F σ j = (1 - q) ^ j * (cpow G j 0 + σ * (cpow G j 0 - cpow G (j - 1) 0))) ∧
      E σ = F σ 3 / h ^ 2 - c * F σ 2 ^ 2 / h ^ 3) ∧
    matrixPow Bₑ 3 u v = (E 1 - E (-1)) / 2

/-- The distinct sites in a signed-coordinate orbit. -/
def signedOrbit (x : Site dd) : Finset (Site dd) :=
  (Finset.univ : Finset (Equiv.Perm (Fin dd) × (Fin dd → Bool))).image
    (fun s => signedPermutation x s.1 s.2)

/-- The signed-coordinate orbit average of the cosine of the lattice pairing. -/
def orbitCos (x : Site dd) (k : Frequency) : ℝ :=
  (∑ y ∈ signedOrbit x, Real.cos (phase k y)) / (signedOrbit x).card

private def orbitIntegral (v : Frequency → ℝ) (x : Site dd) : ℝ :=
  torusIntegral (fun k => v k * |orbitCos x k|)

private def greenOrbitMoment (n : ℕ) (x : Site dd) : ℝ :=
  torusIntegral (fun k => greenSymbol k ^ n * orbitCos x k ^ 2)

private def greenAbsPower (n l : ℕ) (k : Frequency) : ℝ := greenSymbol k ^ n * |stepSymbol k| ^ l

/-- A real upper bound on the nonnegative orbit integral `ℐ_x(g^h |j|^t)`. -/
def OrbitBound (Q : Site dd → ℕ → ℕ → ℝ) (x : Site dd) (h t : ℕ) : Prop :=
  0 ≤ Q x h t ∧ (∫⁻ k, ENNReal.ofReal (greenAbsPower h t k * |orbitCos x k|) ∂torusMeasure) ≤
    ENNReal.ofReal (Q x h t)

/-- The constants bounding the quotient and its differentiated factors on a parameter interval. -/
structure QuotientMajorants where
  L : ℝ
  K : ℝ
  M : ℝ
  a : ℝ
  b : ℝ
  rF : ℝ
  rΦ : ℝ

private def QuotientMajorants.A (q : QuotientMajorants) : ℝ := q.a + q.rF
private def QuotientMajorants.B (q : QuotientMajorants) : ℝ := q.b + q.rΦ

/-- The decomposition and inequalities assumed for the quotient estimates. -/
def QuotientData.ValidAt (data : QuotientData) (q : QuotientMajorants) (p : ℝ) : Prop :=
  |data.stepF| ≤ q.a ∧ |data.stepΦ| ≤ q.b ∧
  symmetricMomentBound data.remainderF q.rF ∧ symmetricMomentBound data.remainderΦ q.rΦ ∧
  data.HasSplit ∧
  (∀ k ∈ torusBox, fourierReal (tau p) k = data.Φ k / (1 - data.F k) ∧ |data.Φ k| ≤ q.M) ∧
  ∀ k ∈ torusBox, k ≠ 0 →
    0 ≤ fourierReal (tau p) k ∧ fourierReal (tau p) k ≤ q.L * greenSymbol k ∧
    0 < (1 - data.F k)⁻¹ ∧ (1 - data.F k)⁻¹ ≤ q.K * greenSymbol k

/-- The majorant `U_{n,l}(x)` of lines 229–232. -/
def weightedMajorant (q : QuotientMajorants) (Q : Site dd → ℕ → ℕ → ℝ) (n l : ℕ) (x : Site dd) : ℝ :=
  q.L ^ n * (q.B * q.K * Q x (n + 1) l +
    q.M * q.K ^ 2 * (q.a * Q x (n + 2) (l + 1) + q.rF * Q x (n + 2) l) +
    (4 / 10) * (q.B * q.A * q.K ^ 2 * Q x (n + 1) l + q.M * q.A ^ 2 * q.K ^ 3 * Q x (n + 2) l))

/-- The majorant `P_{n,l}(x)` of line 233. -/
def unweightedMajorant (q : QuotientMajorants) (Q : Site dd → ℕ → ℕ → ℝ) (n l : ℕ) (x : Site dd) : ℝ :=
  q.L ^ n * Q x n l

/-- [PROPOSITION] `claim:quotient-derivatives`, lines 195–238. The Fourier quotient gives the
first and second derivative bounds and the weighted and unweighted inversion majorants. -/
def claim12 : Prop :=
  ∀ (p : ℝ) (data : QuotientData) (q : QuotientMajorants), p ∈ Ico 0 pc → data.ValidAt q p →
    let u := fourierReal (tau p)
    (∀ k ∈ torusBox, (∑ i, coordDeriv i stepSymbol k ^ 2) ≤ (2 / 10) * (1 - stepSymbol k) ∧
      |laplacian data.F k| ≤ q.a * |stepSymbol k| + q.rF ∧
      ∀ i, |coordDeriv i (fourierReal data.remainderF) k| ≤ (q.rF / 10) * |Real.sin (k i)| ∧
        |coordDeriv i (fourierReal data.remainderΦ) k| ≤ (q.rΦ / 10) * |Real.sin (k i)|) ∧
    (∀ k ∈ torusBox, k ≠ 0 →
      let g := greenSymbol k
      (∀ i, |coordDeriv i u k| ≤ |coordDeriv i stepSymbol k| * (q.B * q.K * g + q.M * q.A * q.K ^ 2 * g ^ 2)) ∧
      |laplacian u k| ≤ q.B * q.K * g + q.M * q.K ^ 2 * g ^ 2 * (q.a * |stepSymbol k| + q.rF) +
        (4 / 10) * (q.B * q.A * q.K ^ 2 * g + q.M * q.A ^ 2 * q.K ^ 3 * g ^ 2)) ∧
    ∀ (Q : Site dd → ℕ → ℕ → ℝ) n l x,
      OrbitBound Q x n l → OrbitBound Q x (n + 1) l → OrbitBound Q x (n + 2) l →
      OrbitBound Q x (n + 2) (l + 1) →
      W p n l x ≤ weightedMajorant q Q n l x ∧ V p n l x ≤ unweightedMajorant q Q n l x

private def fourierRate (q : QuotientMajorants) (Q : Site dd → ℕ → ℕ → ℝ) (n l : ℕ) (x : Site dd) : ℝ :=
  ((n : ℝ) + 2) * weightedMajorant q Q (n + 1) (l + 1) x + unweightedMajorant q Q (n + 2) (l + 1) x +
  (4 / 10) * q.L ^ n * (q.B ^ 2 * q.K ^ 2 * Q x (n + 1) (l + 1) +
    2 * q.B * q.M * q.A * q.K ^ 3 * Q x (n + 2) (l + 1) +
    q.M ^ 2 * q.A ^ 2 * q.K ^ 4 * Q x (n + 3) (l + 1)) +
  (8 / 10) * q.L ^ (n + 1) * (q.B * q.K * Q x (n + 1) l + q.M * q.A * q.K ^ 2 * Q x (n + 2) l)

private def spatialRate (q : QuotientMajorants) (Q : Site dd → ℕ → ℕ → ℝ) (n l : ℕ) (x : Site dd) : ℝ :=
  let U := weightedMajorant q Q (n + 1) (l + 1) x
  (2 * Real.sqrt U + Real.sqrt (unweightedMajorant q Q (n + 2) (l + 1) x)) ^ 2 + n * U

private def rateOrbitBounds (Q : Site dd → ℕ → ℕ → ℝ) (n l : ℕ) (x : Site dd) : Prop :=
  OrbitBound Q x (n + 1) l ∧ OrbitBound Q x (n + 2) l ∧
  OrbitBound Q x (n + 1) (l + 1) ∧ OrbitBound Q x (n + 2) (l + 1) ∧
  OrbitBound Q x (n + 3) (l + 1) ∧ OrbitBound Q x (n + 3) (l + 2)

/-- [PROPOSITION] `claim:weighted-derivative`, lines 239–274. The spatial Russo estimate, the
Fourier product rule and Minkowski give the two derivative bounds and their integrated minimum. -/
def claim13 : Prop :=
  (∀ p ∈ Ioo (0 : ℝ) pc, ∀ n l x,
    DifferentiableAt ℝ (fun s => W s n l x) p ∧
    deriv (fun s => W s n l x) p / 20 ≤
      conv (V p n l) (fun y => normsq y * V p 2 1 y) x + n * W p (n + 1) (l + 1) x) ∧
  (∀ p ∈ Ioo (0 : ℝ) pc, ∀ n l x,
    let u := fourierReal (tau p)
    conv (V p n l) (fun y => normsq y * V p 2 1 y) x =
      (inverseFourier (fun k => ((-laplacian (fun ξ => u ξ ^ 2 * stepSymbol ξ) k *
        u k ^ n * stepSymbol k ^ l : ℝ) : ℂ)) x).re) ∧
  (∀ p ∈ Ioo (0 : ℝ) pc, ∀ k ∈ torusBox, ∀ n l : ℕ,
    let u := fourierReal (tau p)
    let j := stepSymbol k
    let Δ := laplacian (fun ξ => u ξ ^ 2 * stepSymbol ξ) k
    (-Δ) * u k ^ n * j ^ l =
      2 * (-laplacian u k) * u k ^ (n + 1) * j ^ (l + 1) + u k ^ (n + 2) * j ^ (l + 1) -
      2 * u k ^ n * j ^ (l + 1) * (∑ i, coordDeriv i u k ^ 2) -
      4 * u k ^ (n + 1) * j ^ l * (∑ i, coordDeriv i u k * coordDeriv i stepSymbol k)) ∧
  (∀ p ∈ Ioo (0 : ℝ) pc, ∀ (data : QuotientData) (q : QuotientMajorants), data.ValidAt q p → ∀ Q n l x,
    rateOrbitBounds Q n l x →
    deriv (fun s => W s n l x) p / 20 ≤ fourierRate q Q n l x ∧
    deriv (fun s => W s n l x) p / 20 ≤ spatialRate q Q n l x) ∧
  ∀ a p : ℝ, a ≤ p → Icc a p ⊆ Ioo 0 pc → ∀ q : QuotientMajorants,
    (∀ s ∈ Icc a p, ∃ data : QuotientData, data.ValidAt q s) → ∀ Q n l x, rateOrbitBounds Q n l x →
    W p n l x ≤ W a n l x + 20 * (p - a) * min (fourierRate q Q n l x) (spatialRate q Q n l x)

private def originOrbitBound (n t : ℕ) : ℝ :=
  if Even t then greenIntegral n t 0
  else Real.sqrt (greenIntegral n (t - 1) 0 * greenIntegral n (t + 1) 0)

/-- [PROPOSITION] `claim:fourier-uniform`, lines 275–283. Orbit averaging, the 180-element
lower bound and the three endpoint cases give estimates on the entire punctured lattice. -/
def claim14 : Prop :=
  (∀ (v : Frequency → ℝ) (f : Site dd → ℝ),
    Integrable v torusMeasure →
    (∀ x σ sign, f (signedPermutation x σ sign) = f x) →
    (∀ x, (inverseFourier (fun k => (v k : ℂ)) x).re = f x) →
    ∀ x, f x = torusIntegral (fun k => v k * orbitCos x k)) ∧
  (∀ x : Site dd, 2 ≤ ({i : Fin dd | x i ≠ 0} : Set (Fin dd)).ncard → 180 ≤ (signedOrbit x).card) ∧
  (∀ x : Site dd, latticeL1 x = 1 → ∀ k, orbitCos x k = stepSymbol k) ∧
  ∀ n ≤ 4, ∀ t : ℕ,
    (∀ x : Site dd,
      orbitIntegral (greenAbsPower n t) x ≤ Real.sqrt (greenIntegral n (2 * t) 0 * greenOrbitMoment n x) ∧
      greenOrbitMoment n x = (∑ y ∈ signedOrbit x, greenIntegral n 0 (x + y)) / (signedOrbit x).card) ∧
    (∀ x : Site dd, latticeL1 x = 1 → orbitIntegral (greenAbsPower n t) x ≤ originOrbitBound n (t + 1)) ∧
    orbitIntegral (greenAbsPower n t) 0 ≤ originOrbitBound n t ∧
    (∀ i : Fin dd, ∀ m : ℕ, 2 ≤ m →
      greenOrbitMoment n (m • basisSite i) ≤ greenOrbitMoment n (2 • eOne)) ∧
    (∀ x : Site dd, 2 ≤ ({i : Fin dd | x i ≠ 0} : Set (Fin dd)).ncard →
      greenOrbitMoment n x ≤ greenIntegral n 0 0 / 180 +
        (179 / 180) * max (greenIntegral n 0 (2 • eOne)) (greenIntegral n 0 (eOne + eTwo)))

/-- [PROPOSITION] `claim:coefficient-to-Fourier`, lines 284–292. After the subcritical
expansion of Fitzner–van der Hofstad v2, Proposition 2.1 and §3, the signed remainder
comparison and the positive numerator control the denominator and the bootstrap supremum. -/
def claim15 : Prop :=
  ∀ p ∈ Ioo (0 : ℝ) pc, Summable (tau p) → ∀ (data : QuotientData) (aMinus sMinus : ℝ),
    data.HasSplit → data.FourierEquationAt p → Summable (fun x => |data.remainderΦ x|) →
    aMinus ≤ data.stepF → 0 < aMinus + sMinus →
    (∀ k ∈ torusBox, sMinus * (1 - stepSymbol k) ≤
      fourierReal data.remainderF 0 - fourierReal data.remainderF k) →
    (∀ k ∈ torusBox, 0 < data.Φ k) →
    let M := (fun k => |data.Φ k|) '' torusBox
    1 - data.F 0 = data.Φ 0 / chi p ∧ 0 < 1 - data.F 0 ∧ BddAbove M ∧
    (∀ k ∈ torusBox, fourierReal (tau p) k = data.Φ k / (1 - data.F k) ∧
      (aMinus + sMinus) * (1 - stepSymbol k) ≤ 1 - data.F k) ∧
    F2 p ≤ sSup M / (alpha * (aMinus + sMinus)) ∧
    ∀ k ∈ torusBox, k ≠ 0 →
      0 < (1 - data.F k)⁻¹ ∧ (1 - data.F k)⁻¹ ≤ (aMinus + sMinus)⁻¹ * greenSymbol k

/-- [PROPOSITION] `claim:five-bins`, lines 293–350. The five conditional improvements give the
strict critical interval and the susceptibility differential lower bound. -/
def claim16 : Prop :=
  F2 pTwo < 1126388 / 10^6 ∧
  (∀ row : Fin 5, let a := binEndpoint row.val
    let b := binEndpoint (row.val + 1)
    (∀ i, binImproved row i < binAssumed row i) ∧
    (∀ p ∈ Icc a b ∩ Ico pTwo pc,
      (∀ s ∈ Icc a p, ∀ i, binValues s i ≤ binAssumed row i) →
      ∀ i, binValues p i ≤ binImproved row i)) ∧
  pTwo < pc ∧ pc < binEndpoint 5 ∧ binEndpoint 5 < 53146 / 10^6 ∧
  ∀ p ∈ Ico pTwo pc,
    (∀ u v : Site dd, spreadAdj 1 u v → deletedTriangle u v p < 83 / 1000) ∧
    DifferentiableAt ℝ chi p ∧ 15 * chi p ^ 2 ≤ deriv chi p

private def latticeL2Norm (f : Site dd → ℝ) : ℝ := Real.sqrt (∑' x : Site dd, f x ^ 2)

private def frequencyCutoff (p : ℝ) (k : Frequency) : ℝ :=
  if k = 0 then chi p else min (chi p) (greenSymbol k)

private def shell (R : ℝ) : Set (Site dd) := {x | R ≤ (rad x : ℝ) ∧ (rad x : ℝ) < 2 * R}

private def connectionIn (A : Set (Site dd)) (p : ℝ) (x y : Site dd) : ℝ :=
  (spreadLaw dd 1).real {ω | x ∈ A ∧ y ∈ A ∧
    Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ spreadOpened ω p u v) x y}

private def escapeFlux (p : ℝ) (r : ℕ) : ℝ :=
  let A := WP2.box (0 : Site dd) r
  p * (∑' u : Site dd, ∑' v : Site dd,
    if u ∈ A ∧ v ∉ A ∧ spreadAdj 1 u v then connectionIn A p 0 u else 0)

/-- [PROPOSITION] `claim:l2-estimate`, lines 351–400. The continuation bounds give the weighted
square-summability estimates, shell bounds and critical membership in every indicated `ℓ^q`. -/
def claim17 : Prop :=
  ∀ (coefficients : ℝ → QuotientData) (majorants : QuotientMajorants) (m c : ℝ), 0 < m → 0 < c →
    (∀ p ∈ Ico pTwo pc, (coefficients p).ValidAt majorants p ∧
      (∀ k ∈ torusBox, m ≤ (coefficients p).Φ k) ∧ c * chi p ^ 2 ≤ deriv chi p) →
    (∃ C : ℝ, 0 < C ∧ ∀ p ∈ Ico pTwo pc,
      let weighted := fun x => normsq x * V p 2 1 x
      let difference := fun x => normsq x * (tau pc x - tau p x)
      let u := fourierReal (tau p)
      (∀ k ∈ torusBox, |laplacian (fun ξ => u ξ ^ 2 * stepSymbol ξ) k| ≤ C * frequencyCutoff p k ^ 3) ∧
      Summable (fun x => weighted x ^ 2) ∧ Summable (fun x => difference x ^ 2) ∧
      latticeL2Norm weighted ≤ C * Real.sqrt (torusIntegral (fun k => frequencyCutoff p k ^ 6)) ∧
      Real.sqrt (torusIntegral (fun k => frequencyCutoff p k ^ 6)) ≤ C * (chi p) ^ (1 / 2 : ℝ) ∧
      latticeL2Norm difference ≤ C * (∫ q in p..pc, (chi q) ^ (1 / 2 : ℝ)) ∧
      (∫ q in p..pc, (chi q) ^ (1 / 2 : ℝ)) ≤ C * (chi p) ^ (-1 / 2 : ℝ)) ∧
    (∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∃ p ∈ Ico pTwo pc, ∃ r : ℕ,
      chi p = Real.sqrt R ∧ 1 ≤ r ∧ (r : ℝ) ≤ C * chi p ∧ escapeFlux p r ≤ 1 / 2 ∧
      ∀ x : Site dd, R ≤ (rad x : ℝ) → tau p x ≤ 2 * (1 / 2 : ℝ) ^ ⌊R / (r + 1)⌋₊) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      latticeL2Norm ((shell R).indicator (tau pc)) ≤ C * R ^ (-9 / 4 : ℝ) ∧
      (∑' x : Site dd, (WP2.box (0 : Site dd) ⌊R⌋₊).indicator (tau pc) x) ≤ C * R ^ 2) ∧
    ∀ q : ℝ, 17 / 13 < q → q < 4 / 3 →
      (∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
        (∑' x : Site dd, (shell R).indicator (fun z => tau pc z ^ q) x) ^ q⁻¹ ≤
          C * R ^ (17 / (2 * q) - 13 / 2)) ∧ Summable (fun x => tau pc x ^ q)

private def invasionPrefix (ω : WP2.Wgt dd) (n : ℕ) : Finset (Site dd) :=
  (Finset.range n).image (WP2.primAt ω univ 0)

/-- Capacity with the critical percolation kernel, as a supremum of admissible masses. -/
def tauCapacity (U : Finset (Site dd)) : ℝ :=
  sSup {M | ∃ μ : U → ℝ, (∀ z, 0 ≤ μ z) ∧
    (∀ y : Site dd, (∑ z : U, tau pc (y - z.val) * μ z) ≤ 1) ∧ M = ∑ z : U, μ z}

private def entranceTail (h : ℝ) (n : ℕ) : Set (WP2.Wgt dd) :=
  {ω | ∀ j < n, ¬ (WP2.cluster ω (pc + h) univ (WP2.primAt ω univ 0 j)).Infinite}

private def entranceMoment (h : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ j - (n : ℝ) ^ j) * WP2.law dd (entranceTail h (n + 1))

private def admissibleMomentExponent (t : ℝ) : Prop :=
  ∃ h₀ : ℝ, 0 < h₀ ∧ pc + h₀ ≤ 1 ∧ ∀ j : ℕ, 1 ≤ j →
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Ioc 0 h₀,
      entranceMoment h j ≤ ENNReal.ofReal (C * h ^ (-(j : ℝ) * t))

private def intrinsicBall (ω : WP2.Wgt dd) (p : ℝ) (r : ℕ) (o : Site dd) : Set (Site dd) :=
  {x | ∃ w : WP2.Walk dd, w.len ≤ r ∧ w.atSite 0 = o ∧ w.atSite w.len = x ∧
    w.inside univ (WP2.opened ω p)}

/-- [PROPOSITION] `claim:summability-invasion`, lines 401–457. Critical summability gives the
finite-source and occupation bounds, improves the entrance moments and disconnects the forest. -/
def claim18 : Prop :=
  ∀ q : ℝ, 1 < q → q < 4 / 3 → Summable (fun x => tau pc x ^ q) →
    Summable (fun xy : Site dd × Site dd => tau pc xy.1 * tau pc (xy.2 - xy.1) * tau pc xy.2) ∧
    (∃ C c h₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < h₀ ∧ pc + h₀ ≤ 1 ∧
      (∀ h ∈ Ioc 0 h₀, ∀ n ≥ 1, ∀ M : ℝ, 0 < M →
        WP2.prob (entranceTail h n) ≤ C * Real.exp (-c * min (h ^ 2 * M) (h * M ^ (2 - q))) +
          WP2.prob {ω | tauCapacity (invasionPrefix ω n) < M}) ∧
      (∀ ω (n : ℕ), c * (n : ℝ) ^ (1 / q) ≤ tauCapacity (invasionPrefix ω n)) ∧
      ∀ (o y : Site dd) (w : Site dd → ℝ) (j : ℕ), (∀ z, 0 ≤ w z ∧ w z ≤ tau pc (y - z)) →
        (∫⁻ ω, (∑' z : Site dd, if z ∈ WP2.cluster ω pc univ o then ENNReal.ofReal (w z) else 0) ^ j
          ∂WP2.law dd) ≤ ENNReal.ofReal (C ^ j * j.factorial) ∧
        ∀ h ∈ Ioc 0 h₀,
          (∫⁻ ω, (∑' z : Site dd, if z ∈ intrinsicBall ω (pc + h) (2 * ⌊h⁻¹⌋₊ + 2) o
            then ENNReal.ofReal (w z) else 0) ^ j ∂WP2.law dd) ≤ ENNReal.ofReal (C ^ j * j.factorial)) ∧
    admissibleMomentExponent (2 * q) ∧
    (∀ H : ℝ, 0 < H → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      WP2.prob {ω | tauCapacity (invasionPrefix ω n) < c * n / (Real.log (2 * n)) ^ 2} ≤ C * (n : ℝ) ^ (-H)) ∧
    (∀ t : ℝ, 2 < t → admissibleMomentExponent t) ∧
    (∀ t : ℝ, 2 ≤ t → admissibleMomentExponent t → ∀ v : ℝ, v < 1 - t * (1 - 1 / q) →
      ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
        {x : Site dd | C * (j : ℝ) ^ (-v) < WP2.g dd x}.encard < j) ∧
    Summable (fun x => WP2.g dd x ^ 2) ∧
    (∀ᵐ ω ∂WP2.law dd, WP2.forest ω = WP2.wired ω ∧ ∀ m : ℕ, ∃ seeds : Fin m → Site dd,
      ∀ i j, i ≠ j → ¬ WP2.connected univ (WP2.forest ω) (seeds i) (seeds j))

def classicalBarMajorant : ℝ :=
  max (alpha ^ 3 * greenIntegral 3 0 0 - 1) (alpha ^ 3 * greenIntegral 3 0 eOne) +
    3 * (787 / 100000) * ((5 / 4) * alpha) ^ 4 * greenIntegral 4 0 0

def classicalOpenMajorant : ℝ :=
  (20 * pTwo + 787 / 100000) * (alpha ^ 3 * greenIntegral 3 0 eOne +
    3 * (787 / 100000) * ((5 / 4) * alpha) ^ 4 *
      (greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0))

/-- [NUMERICAL] The tight Green enclosures of the certificate bundle. They are sharper than the
`green_I…` fields of `NumericCertificate`, and `claim19` needs the sharper ones: the coarse
bounds give `classicalBarMajorant ≥ 0.38465`, above the manuscript's `0.38464`. -/
def classicalGreenEnclosures : Prop :=
  greenIntegral 2 0 0 ≤ 12056074822403689204821332 / 10^25 ∧
  15081744308525308181100075 / 10^25 ≤ greenIntegral 3 0 0 ∧
  greenIntegral 3 0 0 ≤ 15081744308525308181100076 / 10^25 ∧
  greenIntegral 3 0 eOne ≤ 3025669486121618976278745 / 10^25 ∧
  greenIntegral 4 0 0 ≤ 22026877070138562541546255 / 10^25

/-- [PROPOSITION] The four analytic comparisons behind `claim:classical-BT`, lines 458–508:
the Green shell maximum `I₃(x) ≤ I₃(e₁)`, the two-bond diagram bound, and the two integrated
triangle comparisons. Everything else in `claim19` is arithmetic on these. -/
structure ClassicalTriangleComparison : Prop where
  greenShell : ∀ x : Site dd, x ≠ 0 → greenIntegral 3 0 x ≤ greenIntegral 3 0 eOne
  twoBond : ∀ p ∈ Ico pTwo pc,
    (∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k) →
    sSup (Set.range (V p 4 2)) ≤ ((5 : ℝ) / 4 * alpha) ^ 4 *
      (greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0)
  barCompare : classicalBarTriangle (tau pc) ≤ classicalBarMajorant
  openCompare : classicalOpenTriangle pc (tau pc) ≤ classicalOpenMajorant

/-- [PROPOSITION] What survives of the four comparisons once the two-bond diagram and the
Green shell bound are proved: the two integrated triangle comparisons. -/
structure ClassicalTriangleResidual : Prop where
  alphaCompare : ∀ x : Site dd, cpow (tau pTwo) 3 x ≤ alpha ^ 3 * greenIntegral 3 0 x
  openCompare : classicalOpenTriangle pc (tau pc) ≤ classicalOpenMajorant
/-- [PROPOSITION] `claim:classical-BT`, lines 458–508. Integrating the classical triangle
estimates gives both triangle ceilings and the two smallness comparisons. -/
def claim19 : Prop :=
  classicalGreenEnclosures →
  pTwo < pc →
  ∀ c : Fin 6 → ℝ, (∀ i, 0 < c i) →
    (∀ x, tau pTwo x ≤ alpha * G x) → 20 * (pc - pTwo) ≤ 787 / 100000 →
    (∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k) →
    BddAbove (Set.range fun p : Ico pTwo pc => F3 p.val c) →
    let B := classicalBarTriangle (tau pc)
    let T := classicalOpenTriangle pc (tau pc)
    let I := fun n x => greenIntegral n 0 x
    let A : ℝ := (5 / 4) * alpha
    (∀ x : Site dd, x ≠ 0 → I 3 x ≤ I 3 eOne) ∧
    (∀ p ∈ Ico pTwo pc,
      sSup (Set.range (V p 4 1)) ≤ A ^ 4 * I 4 0 ∧
      sSup (Set.range (V p 4 2)) ≤ A ^ 4 * (I 4 0 - 2 * I 3 0 + I 2 0)) ∧
    B ≤ classicalBarMajorant ∧ classicalBarMajorant < 38464 / 100000 ∧
    T ≤ classicalOpenMajorant ∧ classicalOpenMajorant < 29280 / 100000 ∧
    T * (1 + 2 * B) < 519 / 1000 ∧ 2 * T * (1 + B) < 811 / 1000

private abbrev LadderEndpoints := Site dd × Site dd

private def criticalLadderBlock (reverse : Bool) (kind : Option Bool)
    (a b : LadderEndpoints) : ℝ≥0∞ :=
  let B₂ := match kind with
    | none => BCHSS.B2 pc
    | some t => BCHSS.B2Type pc t
  if reverse then
    ∑' s : Site dd, ∑' t : Site dd, B₂ b.1 b.2 s t * BCHSS.B1 pc s t a.1 a.2
  else
    ∑' u : Site dd, ∑' v : Site dd, BCHSS.B1 pc a.1 a.2 u v * B₂ u v b.1 b.2

private def criticalLadderMass (reverse : Bool) (kinds : List (Option Bool)) :
    LadderEndpoints → ℝ≥0∞ :=
  kinds.foldr (fun kind remaining a => ∑' b, criticalLadderBlock reverse kind a b * remaining b)
    (fun _ => 1)

private def criticalSquareSup : ℝ≥0∞ :=
  let f := fun x => ENNReal.ofReal (tau pc x)
  ⨆ a, ∑' x : Site dd, ∑' y : Site dd, ∑' z : Site dd,
    f x * f (y - x) * f (z - y) * f (a - z)

/-- [PROPOSITION] `claim:marked-diagrams`, lines 509–554. The certified triangle caps
control intact ladder runs in BCHSS v1, (4.45)–(4.47) and the reverse chain after (4.57).
The weighted bounds supply finite diagrams for Hara v3, Lemma 1.8(ii) and §§3.4–3.5. -/
def claim20 : Prop :=
  NumericCertificate → BCHSSInput →
  let B := classicalBarTriangle (tau pc)
  let T := classicalOpenTriangle pc (tau pc)
  let T' := sSup (Set.range (cpow (tau pc) 3))
  classicalGreenEnclosures → B ≤ classicalBarMajorant → T ≤ classicalOpenMajorant →
  BCHSS.plainTriangle pc < ∞ → BCHSS.openTriangle pc < ∞ →
  B < 384629 / 10^6 ∧ T < 292793 / 10^6 ∧ T' ≤ 1 + B ∧
  T * (1 + 2 * B) < 519 / 1000 ∧ 2 * T * (1 + B) < 811 / 1000 ∧
  BCHSS.plainTriangle pc = ENNReal.ofReal T' ∧ BCHSS.openTriangle pc = ENNReal.ofReal T ∧
  BCHSS.triangleProduct pc ≤ ENNReal.ofReal (T * (1 + B)) ∧
  Hara.triangle 0 0 = ENNReal.ofReal B ∧
  (∀ reverse a (types : List Bool),
    criticalLadderMass reverse (types.map some) a ≤ ENNReal.ofReal ((T * T') ^ types.length)) ∧
  (∀ reverse a (r : ℕ),
    criticalLadderMass reverse (List.replicate r none) a ≤ ENNReal.ofReal ((2 * T * T') ^ r)) ∧
  (∀ m : ℕ, Summable (fun r : ℕ => ((r : ℝ) + 1) ^ m * (2 * T * (1 + B)) ^ r)) ∧
  ∀ c : Fin 6 → ℝ, (∀ i, 0 < c i) → pTwo < pc →
    BddAbove (Set.range fun p : Ico pTwo pc => F3 p.val c) →
    (∀ y v, tau pc y ≤ (pc ^ latticeL1 v)⁻¹ * tau pc (y + v)) ∧
    Hara.lineSup 2 < ∞ ∧ Hara.bubble 2 0 < ∞ ∧
    Hara.hDiagram 2 ≤ Hara.lineSup 2 * BCHSS.plainTriangle pc * criticalSquareSup ∧
    (criticalSquareSup < ∞ → Hara.hDiagram 2 < ∞)

/-- The critical asymptotic in line 604, using the cofinite filter of lattice sites. -/
def criticalAsymptotic : Prop :=
  ∃ a : ℝ, 0 < a ∧ Tendsto (fun x => tau pc x * normsq x ^ 4) cofinite (𝓝 a)

private def sixDerivativeCutoffError (i : Fin dd) (cut u : Frequency → ℝ) (k : Frequency) : ℝ :=
  ∑ j ∈ Finset.range 6, (Nat.choose 6 j : ℝ) *
    coordDerivIter i (6 - j) cut k * coordDerivIter i j u k

/-- [PROPOSITION] `claim:six-derivative`, lines 555–607. Hara v3, Lemmas 1.7–1.9 and
(1.62), give the spatial moments. The two lace symbols have pure sixth derivatives in `L²`.
The differentiated critical quotient has an integrable periodic sixth derivative, which gives
the coordinate and radial decay bounds. Corollary 1.6 then gives the critical asymptotic.
The disconnection conjunct uses Bai–Gu–Peres `claim-v0.1.0`, Theorem 2, with its literature inputs. -/
def claim21 : Prop :=
  HaraInput → ∀ lace : Site dd → ℝ, Hara.CriticalExpansion lace → Hara.MarkedEstimates lace →
    Hara.hDiagram 2 < ∞ → (∀ x σ sign, lace (signedPermutation x σ sign) = lace x) →
    let r := fun x => 1 + latticeNorm x
    let g := fourierReal (Hara.numerator lace)
    let K := fourierReal (Hara.stepKernel lace)
    let u := Hara.criticalSymbol lace
    Hara.Moment lace (7 / 2) ∧ Hara.Moment lace (9 / 2) ∧
    Summable (fun x => r x ^ (11 / 2 : ℝ) * |lace x|) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x, tau pc x ≤ C * r x ^ (-11 / 2 : ℝ) ∧
      |lace x| ≤ C / r x ^ 11) ∧
    Summable (fun x => r x ^ 12 * |lace x| ^ 2) ∧
    TorusPeriodic g ∧ TorusPeriodic K ∧ TorusPeriodic u ∧ MemLp u 2 torusMeasure ∧
    ContDiff ℝ 5 g ∧ ContDiff ℝ 5 K ∧ ContDiffOn ℝ 5 u {k | 1 - K k ≠ 0} ∧
    (∃ C : ℝ, 0 < C ∧
      (∀ j ≤ 5, ∀ k ∈ torusBox, ‖iteratedFDeriv ℝ j g k‖ ≤ C ∧ ‖iteratedFDeriv ℝ j K k‖ ≤ C) ∧
      (∀ i, ∀ k ∈ torusBox, k ≠ 0 →
        (∀ j : ℕ, 1 ≤ j → j ≤ 5 →
          |coordDerivIter i j K k| ≤ C * frequencyNorm k ^ (2 - (j : ℤ))) ∧
        ∀ j ≤ 5, |coordDerivIter i j u k| ≤ C / frequencyNorm k ^ (2 + j)) ∧
      ∀ i : Fin dd, ∃ d6g d6K d6u lower : Frequency → ℝ,
        HasTorusWeakCoordDeriv i 6 g d6g ∧ MemLp d6g 2 torusMeasure ∧
        HasTorusWeakCoordDeriv i 6 K d6K ∧ MemLp d6K 2 torusMeasure ∧
        HasTorusWeakCoordDeriv i 6 u d6u ∧
        (∀ᵐ k ∂torusMeasure, k ≠ 0 →
          let high := d6g k / (1 - K k) + g k * d6K k / (1 - K k) ^ 2
          d6u k = lower k + high ∧ |lower k| ≤ C / frequencyNorm k ^ 8 ∧
            |high| ≤ C / frequencyNorm k ^ 4 * (|d6g k| + |d6K k|)) ∧
        (∀ η ∈ Ioc (0 : ℝ) 1, ∃ cut : Frequency → ℝ,
          TorusPeriodic cut ∧ (∀ n : ℕ, ContDiff ℝ n cut) ∧
          (∀ k ∈ torusBox, cut k ∈ Icc 0 1 ∧
            (frequencyNorm k ≤ η → cut k = 0) ∧ (2 * η ≤ frequencyNorm k → cut k = 1) ∧
            ∀ j ≤ 6, |coordDerivIter i j cut k| ≤ C / η ^ j) ∧
          let error := sixDerivativeCutoffError i cut u
          Integrable error torusMeasure ∧ torusIntegral (fun k => |error k|) ≤ C * η ^ 2 ∧
          HasTorusWeakCoordDeriv i 6 (fun k => cut k * u k) (fun k => cut k * d6u k + error k)) ∧
        ∀ x : Site dd, (inverseFourier (fun k => (d6u k : ℂ)) x).re = -(x i : ℝ) ^ 6 * tau pc x) ∧
    (∃ C : ℝ, 0 < C ∧ (∀ i x, |(x i : ℝ)| ^ 6 * tau pc x ≤ C) ∧
      ∀ x, tau pc x ≤ C / r x ^ 6 ∧ |lace x| ≤ C / r x ^ 12 ∧
        |Hara.numerator lace x| ≤ C / r x ^ 12 ∧ |Hara.stepKernel lace x| ≤ C / r x ^ 12) ∧
    criticalAsymptotic ∧
    (criticalAsymptotic → MSF.Highdim.paperLemPercolationInputs → MSF.Highdim.ForestMeetingInput →
      ∀ᵐ ω ∂WP2.law dd, ∃ seeds : ℕ → Site dd,
        Pairwise (fun i j => ¬ WP2.connected univ (WP2.forest ω) (seeds i) (seeds j)))

/-- [PROPOSITION] `claim:MF-and-BGP`, lines 608–613. The critical asymptotic gives `(MF)` and
the two-sided invasion and forest comparisons for every pair of sites. -/
def claim22 : Prop :=
  criticalAsymptotic → MeanField dd 1 ∧
    (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : Site dd,
      c * (1 + latticeNorm x) ^ (-8 : ℤ) ≤ tau pc x ∧ tau pc x ≤ C * (1 + latticeNorm x) ^ (-8 : ℤ)) ∧
    (MSF.Highdim.paperLemPercolationInputs → MSF.Highdim.ForestMeetingInput →
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x y : Site dd,
        let r := 1 + latticeNorm (y - x)
        let invasion := WP2.prob {ω | y ∈ WP2.invasion ω x}
        let forest := WP2.prob {ω | WP2.connected univ (WP2.forest ω) x y}
        (c * r ^ (-6 : ℤ) ≤ invasion ∧ invasion ≤ C * r ^ (-6 : ℤ)) ∧
        (c * r ^ (-4 : ℤ) ≤ forest ∧ forest ≤ C * r ^ (-4 : ℤ)))

private def besselI (a : ℕ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, (t / 2) ^ (2 * j + a) / ((j.factorial : ℝ) * (j + a).factorial)

private def quadratureErrorBound (n : ℕ) : ℝ :=
  let B : ℝ := 1 / (97 * (Nat.choose 96 48 : ℝ) ^ 2)
  (B * 2 ^ 96 * (5 / 2) ^ (n - 1) * (Real.pi * 10 / 4) ^ 5) /
    ((n - 1).factorial * (1 - (2 : ℝ) ^ ((n : ℤ) - 5))) +
  (B * 2 ^ (n - 1) * Real.exp 2) / (n - 1).factorial +
  ((Real.pi * 10 / 8) ^ 5 * ((2 : ℝ) ^ (100 : ℕ)) ^ ((n : ℤ) - 5)) /
    ((n - 1).factorial * (5 - (n : ℝ)))

private def bondAvoidingCount (n : ℕ) (x : Site dd) : ℕ :=
  {w : Fin (n + 1) → Site dd | w 0 = 0 ∧ w (Fin.last n) = x ∧
    (∀ i : Fin n, spreadAdj 1 (w i.castSucc) (w i.succ)) ∧
    Function.Injective (fun i : Fin n => s(w i.castSucc, w i.succ))}.ncard

/-- [PROPOSITION] `claim:appendix-arithmetic`, lines 1169–1258. The Green integral identities,
quadrature error bound and corrected short-walk count support the numerical enclosures. -/
def claim25 : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 4 →
    (∀ x : Site dd, greenIntegral n 0 x =
      ∫ t in Ioi (0 : ℝ), (t ^ (n - 1) / (n - 1).factorial) *
        ∏ i : Fin dd, (Real.exp (-t / 10) * besselI (x i).natAbs (t / 10))) ∧
    quadratureErrorBound n < 31 / 10^25 ∧
    (∀ l x, greenIntegral n (l + 1) x = greenIntegral n l x - greenIntegral (n - 1) l x)) ∧
  (∀ (l : ℕ) (x : Site dd), greenIntegral 0 l x = Jpow l x) ∧
  bondAvoidingCount 9 (fun i => if i.val < 9 then 1 else 0) = Nat.factorial 9

end MSF10
