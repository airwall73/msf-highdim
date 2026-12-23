module

public import MSF.Highdim.Vocabulary

@[expose] public section


/-! Definitions for *The minimal spanning forest is disconnected in high dimensions*.
Line numbers refer to the manuscript's `paper/main.tex`. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site rad box latticeConv)
open scoped BigOperators Classical

variable {d R : ℕ}

/-- Paper lines 89–93. The ℓ¹ adjacency of `G_d(R)`, with nearest neighbours at `R = 1`. -/
def spreadAdj (R : ℕ) (x y : Site d) : Prop :=
  let dist := ∑ i : Fin d, (x i - y i).natAbs
  0 < dist ∧ dist ≤ R

/-- Paper lines 89–93. The simple graph `G_d(R)`. -/
def spreadGraph (d R : ℕ) : SimpleGraph (Site d) where
  Adj := spreadAdj R
  symm := ⟨by
    intro x y h
    have hdist : (∑ i : Fin d, (y i - x i).natAbs) = ∑ i : Fin d, (x i - y i).natAbs := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Int.natAbs_neg (y i - x i), neg_sub]
    simpa only [spreadAdj, hdist] using h⟩
  loopless := ⟨by intro x; simp [spreadAdj]⟩

/-- Paper lines 89–91. Each bond is one unordered adjacent pair. -/
abbrev SpreadBond (d R : ℕ) := ↥((spreadGraph d R).edgeSet)

/-- Paper lines 395 and 419. The kernel `k_j` with real exponent parameter `j`. -/
def k (j : ℝ) (z : Site d) : ℝ := (1 + (rad z : ℝ)) ^ (j - (d : ℝ))

/-- Paper lines 668 and 392–398. Convolution on the whole lattice, using a `tsum`
as in `WP2.latticeConv`. The reversed arguments put `f` at the summation site
by commutativity of real multiplication. The full sum also covers kernels of
infinite support, with summability needed for estimates of such sums. -/
abbrev conv (f g : Site d → ℝ) : Site d → ℝ := latticeConv g f

/-- Paper line 1261. The indicator of the punctured interaction ball. -/
def oneR (R : ℕ) (z : Site d) : ℝ := if spreadAdj R 0 z then 1 else 0

/-- Paper line 1262. The critical kernel restricted to `B(0, 3ℓ)`. -/
def K_ℓ (ℓ : ℕ) (z : Site d) : ℝ := (box 0 (3 * ℓ)).indicator WP2.k z

/-- Paper line 1263. The averaging kernel of weight `ℓ⁻ᵈ` on `B(0, 3ℓ)`. -/
def φ_ℓ (ℓ : ℕ) (z : Site d) : ℝ :=
  (box 0 (3 * ℓ)).indicator (fun _ => (ℓ : ℝ) ^ (-(d : ℝ))) z

/-- Paper lines 97 and 89–91. A label configuration on the spread-out bonds. -/
abbrev SpreadWgt (d R : ℕ) := SpreadBond d R → unitInterval

/-- Paper lines 97 and 137–139. The independent uniform labels for ordinary percolation. -/
def spreadLaw (d R : ℕ) : Measure (SpreadWgt d R) :=
  Measure.infinitePi (fun _bond : SpreadBond d R => (volume : Measure unitInterval))

/-- Paper lines 89–91 and 137–138. The label of a bond, with zero as a default off edges. -/
def spreadWeight (ω : SpreadWgt d R) (x y : Site d) : ℝ :=
  if h : spreadAdj R x y then (ω ⟨s(x, y), h⟩ : ℝ) else 0

/-- Paper lines 137–138. A spread-out bond open at level `p`. -/
def spreadOpened (ω : SpreadWgt d R) (p : ℝ) (x y : Site d) : Prop :=
  spreadAdj R x y ∧ spreadWeight ω x y ≤ p

/-- Paper lines 137–140. The cluster of `x` reached by finite open paths. -/
def spreadCluster (ω : SpreadWgt d R) (p : ℝ) (x : Site d) : Set (Site d) :=
  {y | Relation.ReflTransGen (spreadOpened ω p) x y}

/-- Paper lines 139–140. The critical threshold on `G_d(R)`, defined by percolation from the origin. -/
def spreadPc (d R : ℕ) : unitInterval :=
  sInf {p : unitInterval | 0 < (spreadLaw d R) {ω | (spreadCluster ω (p : ℝ) 0).Infinite}}

/-- Paper lines 553–561. The bonds incident to the finite domain `D`. -/
abbrev IncidentBond (R : ℕ) (D : Finset (Site d)) :=
  {e : SpreadBond d R // ∃ x ∈ e.val, x ∈ D}

/-- Paper lines 554–561. Configurations for the weak-exit label law. -/
abbrev WeakExitWgt (R : ℕ) (D : Finset (Site d)) := IncidentBond R D → unitInterval

/-- Paper lines 554–566. The label law for `ℙ_o^D`. Exit labels are the affine
images `p_c + (1 - p_c)u` of uniform labels `u`. The seed affects the exploration. -/
def weakExitLaw (R : ℕ) (D : Finset (Site d)) : Measure (WeakExitWgt R D) := by
  let marginal (e : IncidentBond R D) : Measure unitInterval :=
    if ∃ x ∈ e.val.val, x ∉ D then
      (volume : Measure unitInterval).map (Icc.convexComb (spreadPc d R) 1)
    else volume
  letI (e : IncidentBond R D) : IsProbabilityMeasure (marginal e) := by
    dsimp [marginal]
    split <;> infer_instance
  exact Measure.infinitePi marginal

variable {D : Finset (Site d)}

/-- Paper lines 554–563. Extend incident labels by zero off the domain's incident bonds
for use with `spreadWeight`. All paths and steps in the stopped process use incident bonds. -/
def weakExitExtend (ω : WeakExitWgt R D) : SpreadWgt d R :=
  fun e => if h : ∃ x ∈ e.val, x ∈ D then ω ⟨e, h⟩ else 0

/-- Paper lines 93–108 and 563. Choose a minimum eligible edge until the run leaves `D`.
As in `WP2.nextEdge`, any minimizer can be used on a tie. An absent step is `none`. -/
def weakPrimNext (ω : WeakExitWgt R D) (seen : Finset (Site d)) : Option (Site d × Site d) :=
  let eligible (e : Site d × Site d) :=
    seen ⊆ D ∧ e.1 ∈ seen ∧ e.2 ∉ seen ∧ spreadAdj R e.1 e.2
  let label (e : Site d × Site d) := spreadWeight (weakExitExtend ω) e.1 e.2
  if h : ∃ e, eligible e ∧ ∀ e', eligible e' → label e ≤ label e' then some h.choose else none

/-- Paper lines 93–108 and 563. The visited set at time `n`, including the exit vertex once visited. -/
def weakPrimVisited (ω : WeakExitWgt R D) (o : D) : ℕ → Finset (Site d)
  | 0 => {o.val}
  | n + 1 =>
    let seen := weakPrimVisited ω o n
    match weakPrimNext ω seen with
    | some e => insert e.2 seen
    | none => seen

/-- Paper lines 107–108 and 563. The winning edge from time `n` to `n + 1`. -/
def weakPrimEdge (ω : WeakExitWgt R D) (o : D) (n : ℕ) : Option (Site d × Site d) :=
  weakPrimNext ω (weakPrimVisited ω o n)

/-- Paper lines 1170–1172 and 563. The site discovered at time `n`, with the seed at time zero. -/
def weakPrimAt (ω : WeakExitWgt R D) (o : D) : ℕ → Option (Site d)
  | 0 => some o.val
  | n + 1 => (weakPrimEdge ω o n).map Prod.snd

/-- Paper lines 1166–1169. `Dᶜ` together with sites having a path open at `p_c + b`
to `Dᶜ`. Requiring the source of each step to be in `D` stops paths at their first exit. -/
def S_b (ω : WeakExitWgt R D) (b : ℝ) : Set (Site d) :=
  (D : Set (Site d))ᶜ ∪ {x | x ∈ D ∧ ∃ y ∉ D,
    Relation.ReflTransGen
      (fun u v => u ∈ D ∧ spreadOpened (weakExitExtend ω) ((spreadPc d R : ℝ) + b) u v) x y}

/-- Paper line 1169. The interior part of `S_b(D)`. -/
def C_b (ω : WeakExitWgt R D) (b : ℝ) : Set (Site d) := S_b ω b ∩ (D : Set (Site d))

/-- Paper lines 1169–1173. Sites visited strictly before first contact, including the
seed only when it lies outside `S_b(D)`. -/
def V_b (ω : WeakExitWgt R D) (o : D) (b : ℝ) : Set (Site d) :=
  {z | ∃ n, weakPrimAt ω o n = some z ∧
    ∀ i ≤ n, ∀ x, weakPrimAt ω o i = some x → x ∉ S_b ω b}

/-- Paper lines 1170–1173. The number of sites visited strictly before first contact. -/
def X_b (ω : WeakExitWgt R D) (o : D) (b : ℝ) : ℕ := (V_b ω o b).ncard

/-- Paper lines 1227 and 1230–1231. The probability `f_b^D(z)` of a visit before contact. -/
def f_b (R : ℕ) (o : D) (b : ℝ) (z : Site d) : ℝ :=
  (weakExitLaw R D).real {ω | z ∈ V_b ω o b}

/-- Paper lines 1228–1231. The probability `a_b^D(z)` of entering on an interior
edge with label above `p_c + b`, extended by zero at the seed and outside `D`. -/
def a_b (R : ℕ) (o : D) (b : ℝ) (z : Site d) : ℝ :=
  (weakExitLaw R D).real {ω | z ∈ D ∧ z ≠ o.val ∧ ∃ n u, u ∈ D ∧
    weakPrimEdge ω o n = some (u, z) ∧
    (spreadPc d R : ℝ) + b < spreadWeight (weakExitExtend ω) u z}

/-- Paper lines 1233–1235. The largest winning label strictly after discovering `z`
through the exit step, with default `p_c` on a missed visit. -/
def M_D (ω : WeakExitWgt R D) (o : D) (z : Site d) : ℝ :=
  let later := {l : ℝ | z ∈ D ∧ ∃ t n e, weakPrimAt ω o t = some z ∧ t ≤ n ∧
    weakPrimEdge ω o n = some e ∧ l = spreadWeight (weakExitExtend ω) e.1 e.2}
  if later.Nonempty then sSup later else (spreadPc d R : ℝ)

/-- Paper lines 429 and 1339–1343. The weighted sum `F_D(z)` with `b_star` denoting `b_*`.
Indexing by `n : ℕ` starts at the paper's `j = n + 1`. -/
def F_D (R : ℕ) (o : D) (b_star : ℝ) (z : Site d) : ℝ :=
  ∑' n : ℕ, let b := b_star / (2 : ℝ) ^ (n + 1); b * f_b R o b z

/-- Paper lines 1247–1256. Domain- and seed-independent cutoffs. The caller supplies
the range `armMax` of the near-critical arm estimate, the cube constant `c_cube`,
and the coefficient `absorbCoeff` of `b_*` in the absorption bound. -/
structure Cutoffs (d R : ℕ) (armMax c_cube absorbCoeff : ℝ) where
  /-- Paper lines 1247–1249. The exploration and transfer cutoff. -/
  b_max : ℝ
  /-- Paper lines 1250–1251. The cutoff for the near-critical arm estimate. -/
  h_0 : ℝ
  /-- Paper lines 1251–1253. `b_star` denotes the dyadic cutoff `b_*`. -/
  b_star : ℝ
  /-- Paper lines 1247–1248. The strict inequalities for the exploration cutoff. -/
  b_max_bounds : 0 < b_max ∧ 3 * b_max / 2 < (spreadPc d R : ℝ) ∧
    (spreadPc d R : ℝ) + 2 * b_max < 1
  /-- Paper lines 1250–1256. The cutoffs are positive and ordered. -/
  ordered : 0 < b_star ∧ b_star ≤ h_0 ∧ h_0 ≤ b_max
  /-- Paper lines 1250–1251 and 1798–1805. Stay in the range of the near-critical arm estimate. -/
  arm_admissible : h_0 ≤ armMax
  /-- Paper lines 1268 and 2357–2362. A sufficient bound for the radius `2R + 2`
  to be admissible at every dyadic level. -/
  cube_admissible : 4 * b_star * (2 * (R : ℝ) + 2) ^ (2 : ℕ) ≤ c_cube
  /-- Paper lines 2378–2389. Leave room below one half for the term in `α²`. -/
  absorption_small : absorbCoeff * b_star < 1 / 2

/-- Paper lines 1365–1371. The capacity `Cap(U)` is the supremum of admissible masses.
Weights indexed by `U` represent a measure supported on `U`. The potential sums
over `U`, and its bound is imposed at every lattice site. -/
def Cap (U : Finset (Site d)) : ℝ :=
  sSup {mass : ℝ | ∃ μ : U → ℝ, (∀ u, 0 ≤ μ u) ∧
    (∀ x : Site d, (∑ u : U, WP2.k (x - u.val) * μ u) ≤ 1) ∧
    mass = ∑ u : U, μ u}

/-- Paper lines 419–420. `energy j U` denotes `ℰ_j(U)`, summed over ordered pairs. -/
def energy (j : ℝ) (U : Finset (Site d)) : ℝ := ∑ u ∈ U, ∑ v ∈ U, k j (u - v)

/-- Paper lines 137–139 and 141–142. `t_c` denotes the ordinary critical two-point function. -/
def t_c (R : ℕ) (y : Site d) : ℝ :=
  (spreadLaw d R).real {ω | y ∈ spreadCluster ω (spreadPc d R : ℝ) 0}

/-- Paper lines 143–145. The mean-field hypothesis (MF) on `G_d(R)`. -/
structure MeanField (d R : ℕ) : Prop where
  /-- Paper line 146. The dimension is strictly greater than six. -/
  dim_gt_six : 6 < d
  /-- Paper line 146. The interaction range is positive. -/
  range_pos : 1 ≤ R
  /-- Paper lines 142–147. Uniform two-sided comparison with `k₂`. -/
  bounds : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ y : Site d,
    c * WP2.k y ≤ t_c R y ∧ t_c R y ≤ C * WP2.k y

end MSF.Highdim

end
