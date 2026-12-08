import MSF10.Statements

/-! Statement layer for [9], `support/msf_one_sided_decay.tex` (5 December 2026).
The scope paragraph at lines 37–38 places the dimension-seven and dimension-eight arguments,
the sharper rectangular-box thresholds and the logarithmic endpoint outside the
dimension-ten formalization. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open WP2 (Site)
open scoped Classical ENNReal Topology

namespace OneSided

/-- The convolution `k * μ` with `μ` supported on the finite source `U`. -/
def potential (k : Site dd → ℝ) {U : Finset (Site dd)} (μ : U → ℝ) (y : Site dd) : ℝ :=
  ∑ z : U, k (y - z.val) * μ z

/-- Admissible finite-source measures are nonnegative and have potential at most one everywhere. -/
def Admissible (k : Site dd → ℝ) {U : Finset (Site dd)} (μ : U → ℝ) : Prop :=
  (∀ z, 0 ≤ μ z) ∧ ∀ y, potential k μ y ≤ 1

/-- The capacity `m(U)` for the kernel `k`. -/
def capacity (k : Site dd → ℝ) (U : Finset (Site dd)) : ℝ :=
  sSup {M | ∃ μ : U → ℝ, Admissible k μ ∧ M = ∑ z : U, μ z}

/-- An admissible measure attaining the full capacity of its source. -/
def Maximizes (k : Site dd → ℝ) {U : Finset (Site dd)} (μ : U → ℝ) : Prop :=
  Admissible k μ ∧ ∑ z : U, μ z = capacity k U

/-- The kernel hypotheses for attainment of the finite-source capacity. -/
def SourceKernel (k : Site dd → ℝ) : Prop :=
  (∀ x, 0 ≤ k x) ∧ BddAbove (Set.range k) ∧ 0 < k 0

/-- The critical domination hypothesis of `prop:kernel-transfer`. -/
def CriticalMajorant (k : Site dd → ℝ) : Prop :=
  SourceKernel k ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, tau pc x ≤ C * k x

/-- The uniform square-sum hypothesis with exponent `1 + γ` for maximizing measures. -/
def CapacityEnergy (k : Site dd → ℝ) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (U : Finset (Site dd)), U.Nonempty → ∀ μ : U → ℝ, Maximizes k μ →
    Summable (fun y => potential k μ y ^ 2) ∧
    (∑' y, potential k μ y ^ 2) ≤ C * capacity k U ^ (1 + γ)

/-- The inhomogeneous edge densities in the reference flux model of [9], lines 96–104. -/
def sourceDensity (U : Finset (Site dd)) (δ : ℝ) (u v : Site dd) : ℝ :=
  if u ∈ U ∧ v ∈ U then 0 else if u ∈ U ∨ v ∈ U then δ else pc

/-- The reference escape flux through the outgoing edges of the finite set `W`. -/
def escapeFlux (U W : Finset (Site dd)) (δ : ℝ) : ℝ :=
  ∑ u ∈ W, ∑' v : Site dd,
    if v ∉ W ∧ WP2.adj u v then
      sourceDensity U δ u v * WP2.prob {ω | ∃ z ∈ U,
        WP2.connected (W : Set (Site dd)) (fun a b => WP2.opened ω (sourceDensity U δ a b) a b) z u}
    else 0

/-- The outside of a cube and the vertices that can reach it without passing through the source. -/
def deletedSourceBasin (ω : WP2.Wgt dd) (p : ℝ) (U : Finset (Site dd))
    (D : Set (Site dd)) : Set (Site dd) :=
  Dᶜ ∪ {x | x ∈ D ∧ x ∉ U ∧ ∃ y ∉ D,
    WP2.connected (U : Set (Site dd))ᶜ (WP2.opened ω p) x y}

/-- The number of lattice edges oriented from the source into its disjoint basin. -/
def interfaceCount (U : Finset (Site dd)) (S : Set (Site dd)) : ℕ :=
  {uv : Site dd × Site dd | uv.1 ∈ U ∧ uv.2 ∈ S ∧ WP2.adj uv.1 uv.2}.ncard

/-- The first `n` invaded sites, starting with the origin. -/
def prefixSites (ω : WP2.Wgt dd) (n : ℕ) : Finset (Site dd) :=
  (Finset.range n).image (WP2.primAt ω univ 0)

/-- The event `X_h ≥ n`. The first `n` invaded sites precede contact with an infinite
`(pc + h)`-cluster. With no contact the event holds for every `n`. -/
def entranceTail (h : ℝ) (n : ℕ) : Set (WP2.Wgt dd) :=
  {ω | ∀ j < n, ¬ (WP2.cluster ω (pc + h) univ (WP2.primAt ω univ 0 j)).Infinite}

/-- The `j`th moment of `X_h` in tail-sum form. The value can be infinite. -/
def entranceMoment (h : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ j - (n : ℝ) ^ j) *
    WP2.law dd (entranceTail h (n + 1))

/-- Admissibility of a moment exponent, with a constant for each positive integer moment. -/
def AdmissibleMomentExponent (t : ℝ) : Prop :=
  ∃ h₀ : ℝ, 0 < h₀ ∧ pc + h₀ ≤ 1 ∧ ∀ j : ℕ, 1 ≤ j →
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Ioc 0 h₀,
      entranceMoment h j ≤ ENNReal.ofReal (C * h ^ (-(j : ℝ) * t))

/-- The critical summability hypothesis used in the dimension-ten manuscript. -/
def CriticalSummability (q : ℝ) : Prop :=
  1 < q ∧ q < 4 / 3 ∧ Summable (fun x => tau pc x ^ q)

/-- The critical clusters in the common label field are almost surely finite. -/
def FiniteCriticalClusters : Prop :=
  ∀ᵐ ω ∂WP2.law dd, ∀ o : Site dd, (WP2.cluster ω pc univ o).Finite

/-- The open intrinsic ball of radius `r` includes the centre and sites reached in at most `r` steps. -/
def intrinsicBall (ω : WP2.Wgt dd) (p : ℝ) (r : ℕ) (o : Site dd) : Set (Site dd) :=
  {x | ∃ w : WP2.Walk dd, w.len ≤ r ∧ w.atSite 0 = o ∧ w.atSite w.len = x ∧
    w.inside univ (WP2.opened ω p)}

/-- The nonnegative weight of a set of sites, allowing infinite mass. -/
def occupation (w : Site dd → ℝ) (S : Set (Site dd)) : ℝ≥0∞ :=
  ∑' z : Site dd, if z ∈ S then ENNReal.ofReal (w z) else 0

/-- The probability that `x` is the first invaded site of its critical cluster, including the seed. -/
def entranceProbability (x : Site dd) : ℝ :=
  WP2.prob {ω | ∃ n : ℕ, WP2.primAt ω univ 0 n = x ∧
    ∀ j < n, WP2.primAt ω univ 0 j ∉ WP2.cluster ω pc univ x}

/-- The finite set and all its nearest neighbours. -/
def neighbourhood (U : Finset (Site dd)) : Finset (Site dd) :=
  U ∪ U.biUnion (fun x => Finset.univ.biUnion (fun i : Fin dd => {x + basisSite i, x - basisSite i}))

/-- A bound of order `m ^ a` on the sum of `f` over every nonempty set of `m` sites. -/
def MassBound (f : Site dd → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ U : Finset (Site dd), U.Nonempty → (∑ x ∈ U, f x) ≤ C * (U.card : ℝ) ^ a

/-- The first-moment hypothesis from the entrance argument, for sufficiently small `h > 0`. -/
def EntranceFirstMoment (t : ℝ) : Prop :=
  ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ pc + h₀ ≤ 1 ∧ ∀ h ∈ Ioc 0 h₀,
    entranceMoment h 1 ≤ ENNReal.ofReal (C * h ^ (-t))

/-- The successive exponents in the entrance recursion, starting from `v₀ = 0`. -/
def entranceExponent (t lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / t - lam + (1 - 1 / t) * entranceExponent t lam n

/-- The decreasing rearrangement satisfies `f*(j) ≤ C j^(-v)` for every `j ≥ 1`.
The strict superlevel count gives the rank inequality even with equal values. -/
def RearrangementBound (f : Site dd → ℝ) (v : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → {x | C * (j : ℝ) ^ (-v) < f x}.encard < j

/-- A sequence of sites in distinct free minimal spanning forest components. -/
def InfinitelyManyComponents (ω : WP2.Wgt dd) : Prop :=
  ∃ seeds : ℕ → Site dd,
    Pairwise (fun i j => ¬ WP2.connected univ (WP2.forest ω) (seeds i) (seeds j))

end OneSided

open OneSided

/-- [PROPOSITION] [9], `prop:kernel-transfer`, lines 62–85 and 88–90. The finite-source
capacity is attained, and its critical-kernel specialization is `tauCapacity`. -/
def onesided01 : Prop :=
  (∀ k : Site dd → ℝ, SourceKernel k →
    ∀ U : Finset (Site dd), U.Nonempty → ∃ μ : U → ℝ, Maximizes k μ) ∧
  ∀ U, capacity (tau pc) U = tauCapacity U

/-- [PROPOSITION] [9], `prop:kernel-transfer`, lines 70–94 and 284–288. For `1 < q < 4/3`,
the source potential has a uniform square-sum bound, capacity grows at least as `|U|^(1/q)`,
and critical domination gives the initial moment exponent `2q`. -/
def onesided02 : Prop :=
  ∀ (k : Site dd → ℝ) (q : ℝ), SourceKernel k → 1 < q → q < 4 / 3 →
    Summable (fun x => k x ^ q) →
    let normq := (∑' x, k x ^ q) ^ (1 / q)
    (∀ U : Finset (Site dd), U.Nonempty →
      (U.card : ℝ) ^ (1 / q) / normq ≤ capacity k U ∧
      ∀ μ : U → ℝ, Maximizes k μ →
        Summable (fun y => potential k μ y ^ 2) ∧
        (∑' y, potential k μ y ^ 2) ≤ normq ^ q * capacity k U ^ q) ∧
    (CriticalMajorant k → AdmissibleMomentExponent (2 * q))

/-- [PROPOSITION] [9], `prop:kernel-transfer`, `eq:onesided-flux` and
`eq:onesided-set-escape`, lines 70–76 and 96–209. Critical domination and the energy estimate
give the reference flux and the deleted-source basin bound. The sharpness input is
Duminil-Copin–Tassion, arXiv:1502.03051v1, Theorem 1.1. -/
def onesided03 : Prop :=
  ∀ (k : Site dd → ℝ) (γ : ℝ), CriticalMajorant k → 0 ≤ γ → γ < 1 → CapacityEnergy k γ →
    (∃ c : ℝ, 0 < c ∧ ∀ (U W : Finset (Site dd)), U.Nonempty → U ⊆ W →
      ∀ δ ∈ Ioo (0 : ℝ) (pc / 2),
        c * δ * capacity k U / (1 + δ * capacity k U ^ γ) ≤ escapeFlux U W δ) ∧
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ pc + h₀ ≤ 1 ∧ 3 * h₀ / 2 ≤ 1 ∧
      ∀ h ∈ Ioc 0 h₀, ∀ (y : Site dd) (r : ℕ) (U : Finset (Site dd)), U.Nonempty →
        (U : Set (Site dd)) ⊆ WP2.box y r →
        let m := capacity k U
        (∫ ω, (1 - 3 * h / 2) ^
          interfaceCount U (deletedSourceBasin ω (pc + h / 2) U (WP2.box y r)) ∂WP2.law dd) ≤
          Real.exp (-c * (h ^ 2 * m / (1 + h * m ^ γ)))

/-- [PROPOSITION] [9], `prop:kernel-transfer` and `eq:onesided-transfer`, lines 70–76
and 211–282. The finite-source estimate transfers to the invasion prefix with `κ = 1 - γ`. -/
def onesided04 : Prop :=
  ∀ (k : Site dd → ℝ) (γ : ℝ), CriticalMajorant k → 0 ≤ γ → γ < 1 → CapacityEnergy k γ →
    let κ := 1 - γ
    ∃ C c h₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < h₀ ∧ pc + h₀ ≤ 1 ∧
      ∀ h ∈ Ioc 0 h₀, ∀ n : ℕ, 1 ≤ n → ∀ M : ℝ, 0 < M →
        WP2.prob (entranceTail h n) ≤ C * Real.exp (-c * min (h ^ 2 * M) (h * M ^ κ)) +
          WP2.prob {ω | capacity k (prefixSites ω n) < M}

/-- [PROPOSITION] [9], `prop:kernel-transfer`, lines 77–85 and 284–288, and Dec6
`claim:summability-invasion`, lines 401–418. With the critical kernel, the uniform potential
bound has exponent `q`, the prefix capacity dominates `n^(1/q)`, and `2q` is admissible. -/
def onesided05 : Prop :=
  ∀ q : ℝ, CriticalSummability q →
    CriticalMajorant (tau pc) ∧ CapacityEnergy (tau pc) (q - 1) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ ω (n : ℕ), c * (n : ℝ) ^ (1 / q) ≤ tauCapacity (prefixSites ω n)) ∧
    (∃ C c h₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < h₀ ∧ pc + h₀ ≤ 1 ∧
      ∀ h ∈ Ioc 0 h₀, ∀ n : ℕ, 1 ≤ n → ∀ M : ℝ, 0 < M →
        WP2.prob (entranceTail h n) ≤ C * Real.exp (-c * min (h ^ 2 * M) (h * M ^ (2 - q))) +
          WP2.prob {ω | tauCapacity (prefixSites ω n) < M}) ∧
    AdmissibleMomentExponent (2 * q)

/-- [PROPOSITION] [9], `sec:prefix`, lines 304–329, and Dec6
`claim:summability-invasion`, lines 402–405 and 420–432. The triangle bound gives finite
critical clusters, and the weighted occupation moments extend to short supercritical intrinsic
balls. For critical finiteness one may use Hutchcroft, arXiv:2002.02916v2, Lemma 2.1. -/
def onesided06 : Prop :=
  ∀ q : ℝ, CriticalSummability q →
    Summable (fun xy : Site dd × Site dd => tau pc xy.1 * tau pc (xy.2 - xy.1) * tau pc xy.2) ∧
    FiniteCriticalClusters ∧
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ pc + h₀ ≤ 1 ∧
      ∀ (o y : Site dd) (w : Site dd → ℝ) (j : ℕ), 1 ≤ j →
        (∀ z, 0 ≤ w z ∧ w z ≤ tau pc (y - z)) →
        (∫⁻ ω, occupation w (WP2.cluster ω pc univ o) ^ j ∂WP2.law dd) ≤
          ENNReal.ofReal (C ^ j * j.factorial) ∧
        ∀ h ∈ Ioc 0 h₀,
          (∫⁻ ω, occupation w (intrinsicBall ω (pc + h) (2 * ⌊h⁻¹⌋₊ + 2) o) ^ j ∂WP2.law dd) ≤
            ENNReal.ofReal (C ^ j * j.factorial)

/-- [PROPOSITION] [9], `sec:prefix`, lines 347–439, and Dec6
`claim:summability-invasion`, lines 434–454. The dimension-ten capacity upgrade gives
`n/log²(2n)` outside polynomially small tails of every order and makes every `t > 2` admissible.
The separated-representative estimate uses Hutchcroft, arXiv:2002.02916v2, Lemma 2.1. -/
def onesided07 : Prop :=
  ∀ q : ℝ, CriticalSummability q →
    (∀ H : ℝ, 0 < H → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      WP2.prob {ω | tauCapacity (prefixSites ω n) < c * (n : ℝ) / Real.log (2 * n) ^ 2} ≤
        C * (n : ℝ) ^ (-H)) ∧
    ∀ t : ℝ, 2 < t → AdmissibleMomentExponent t

/-- [PROPOSITION] [9], `sec:entrance`, lines 443–488. The critical cluster entrance
probability bounds the invasion kernel by convolution and obeys the finite-set splitting inequality. -/
def onesided08 : Prop :=
  ∀ t lam : ℝ, 1 < t → 0 < lam → lam < 1 / t → FiniteCriticalClusters →
    EntranceFirstMoment t → MassBound (tau pc) lam →
    (∀ x, Summable (fun z => tau pc (x - z) * entranceProbability z) ∧
      WP2.g dd x ≤ conv (tau pc) entranceProbability x) ∧
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ pc + 2 * h₀ < 1 ∧ ∀ h ∈ Ioc 0 h₀,
      ∀ S : Finset (Site dd), S.Nonempty →
        (∑ z ∈ S, entranceProbability z) ≤ C * h ^ (1 - t) + C * h * ∑ z ∈ neighbourhood S, WP2.g dd z

/-- [PROPOSITION] [9], `sec:entrance`, lines 443–448 and 489–509. The entrance recursion
improves the finite-set invasion exponents to the limit `1 - t λ` and gives the rank bound
for every positive exponent below that limit. -/
def onesided09 : Prop :=
  ∀ t lam : ℝ, 1 < t → 0 < lam → lam < 1 / t → FiniteCriticalClusters →
    EntranceFirstMoment t → MassBound (tau pc) lam →
    StrictMono (entranceExponent t lam) ∧ Tendsto (entranceExponent t lam) atTop (𝓝 (1 - t * lam)) ∧
    (∀ n, MassBound (WP2.g dd) (1 - entranceExponent t lam n)) ∧
    ∀ v : ℝ, 0 < v → v < 1 - t * lam → RearrangementBound (WP2.g dd) v

/-- [PROPOSITION] [9], `prop:kernel-transfer` and `sec:entrance`, lines 77–84 and
504–510, and Dec6 `claim:summability-invasion`, lines 453–454. With `λ = 1 - 1/q` and
`κ = 2 - q`, one can choose an admissible `t > 2` with `1 - t λ > 1/2`. -/
def onesided10 : Prop :=
  (∀ q : ℝ, CriticalSummability q →
    let lam : ℝ := 1 - 1 / q
    let κ : ℝ := 2 - q
    0 < lam ∧ lam < 1 / 4 ∧ 1 / 2 < κ ∧ MassBound (tau pc) lam ∧
    (∃ t : ℝ, 2 < t ∧ AdmissibleMomentExponent t ∧ 2 * t * lam < 1) ∧
    ∀ t : ℝ, 2 < t → ∀ v : ℝ, 0 < v → v < 1 - t * lam → RearrangementBound (WP2.g dd) v) ∧
  1 - (41 / 20 : ℝ) * (1 - 1 / (21 / 16)) = 43 / 84

/-- [PROPOSITION] [9], `sec:entrance`, lines 443–448 and 504–510, and Dec6
`claim:summability-invasion`, lines 453–454. The invasion occupation is square summable
under the entrance criterion and, in particular, under critical `ℓ^q` summability. -/
def onesided11 : Prop :=
  (∀ t lam : ℝ, 1 < t → 0 < lam → 2 * t * lam < 1 → FiniteCriticalClusters →
    EntranceFirstMoment t → MassBound (tau pc) lam → Summable (fun x => WP2.g dd x ^ 2)) ∧
  ∀ q : ℝ, CriticalSummability q → Summable (fun x => WP2.g dd x ^ 2)

/-- [PROPOSITION] [9], `sec:entrance`, lines 510–512. Square summability implies infinitely
many pairwise vertex-disjoint invasions in the common field, by Newman–Stein,
arXiv:adap-org/9505005v1, Section 5, unnumbered theorem and equations (7)–(12). -/
def onesided12 : Prop :=
  Summable (fun x => WP2.g dd x ^ 2) → ∀ᵐ ω ∂WP2.law dd,
    ∃ seeds : ℕ → Site dd, Pairwise (fun i j => Disjoint (WP2.invasion ω (seeds i))
      (WP2.invasion ω (seeds j)))

/-- [PROPOSITION] [9], `sec:entrance`, lines 510–518, and Dec6
`claim:summability-invasion`, line 454. Invasions generate the wired forest and those in
one component have finite symmetric difference. The free and wired forests coincide, and
the Newman–Stein criterion gives infinitely many components. Lyons–Peres–Schramm,
arXiv:math/0412263v5, Propositions 3.3, 3.4, 3.5(c) and 3.6. -/
def onesided13 : Prop :=
  (∀ᵐ ω ∂WP2.law dd,
    (∀ x y, WP2.wired ω x y ↔ ∃ z n, let e := WP2.primEdge ω univ z n
      WP2.sameBond e.1 e.2 x y) ∧
    (∀ x y, WP2.connected univ (WP2.wired ω) x y →
      (symmDiff (WP2.invasion ω x) (WP2.invasion ω y)).Finite ∧
      (symmDiff (WP2.invasionBonds ω x) (WP2.invasionBonds ω y)).Finite) ∧
    WP2.forest ω = WP2.wired ω) ∧
  (Summable (fun x => WP2.g dd x ^ 2) → ∀ᵐ ω ∂WP2.law dd, InfinitelyManyComponents ω)

/-- [PROPOSITION] [9], `th:main` and its scope paragraph, lines 19–48. The sufficient
power criterion for the dimension-ten route is `b > 3d/4 = 15/2`. -/
def onesided14 : Prop :=
  ∀ b : ℝ, 15 / 2 < b →
    (∃ C : ℝ, 0 < C ∧ ∀ x : Site dd, tau pc x ≤ C * (1 + (WP2.rad x : ℝ)) ^ (-b)) →
      ∀ᵐ ω ∂WP2.law dd, InfinitelyManyComponents ω

end MSF10
