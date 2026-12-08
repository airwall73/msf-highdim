import MSF10.Invasion
import MSF10.MeanFieldBridge
import MSF.Highdim.MainTheorem

/-! Claim 22 and the all-pairs transfer of the released invasion and forest bounds. -/

noncomputable section

namespace MSF10

open MeasureTheory Set
open MSF.Highdim
open WP2 (Site rad)
open scoped Classical

open private connectedIn forestAdj fullPrimNext fullPrimVisited invasionSites
  from MSF.Highdim.StatementsA
open private forest_stationary from MSF.Highdim.ProofPropUpper
open private nearestLabels nearestProb_eq nearestOpened_iff nearestWeight_eq wp2_adj_iff
  wp2_connectedIn_iff from MSF10.FiniteSource

/-- The probability `π_inv(y - x)` that the invasion from `x` visits `y`. -/
def piInv (x y : Site dd) : ℝ :=
  (spreadLaw dd 1).real {ω | y ∈ invasionSites ω x}

/-- The probability `τ_F(y - x)` that `x` and `y` belong to the same forest tree. -/
def tauF (x y : Site dd) : ℝ :=
  (spreadLaw dd 1).real {ω | Relation.ReflTransGen (forestAdj ω) x y}

/-- [PROVED] The invasion probability depends only on the displacement from its root.
The marginal translation theorem uses injective labels almost surely. -/
theorem piInv_stationary (x y : Site dd) : piInv x y = piInv 0 (y - x) := by
  simp only [piInv, measureReal_def, invasion_marginal_translate, sub_zero]

/-- [PROVED] The forest connection probability depends only on the displacement. -/
theorem tauF_stationary (x y : Site dd) : tauF x y = tauF 0 (y - x) :=
  forest_stationary x y

private theorem connected_univ_iff {adj : Site dd → Site dd → Prop}
    (hAdj : ∀ u v, adj u v → WP2.adj u v) (x y : Site dd) :
    WP2.connected univ adj x y ↔ Relation.ReflTransGen adj x y := by
  simpa only [connectedIn, mem_univ, true_and] using wp2_connectedIn_iff univ hAdj x y

private theorem nearestForest_iff (ω : SpreadWgt dd 1) (x y : Site dd) :
    WP2.forest (nearestLabels ω) x y ↔ forestAdj ω x y := by
  by_cases hAdj : WP2.adj x y
  · have hAlt (u v : Site dd) : WP2.alternative (nearestLabels ω) x y u v ↔
        spreadOpened ω (spreadWeight ω x y) u v ∧ ¬ WP2.sameBond x y u v := by
      unfold WP2.alternative
      rw [nearestWeight_eq ω hAdj, nearestOpened_iff]
    have hPath := connected_univ_iff
      (adj := WP2.alternative (nearestLabels ω) x y) (fun _ _ h => h.1.1) x y
    refine and_congr (wp2_adj_iff x y) (not_congr (hPath.trans ?_))
    exact ⟨fun h => h.mono (fun u v => (hAlt u v).mp) _ _,
      fun h => h.mono (fun u v => (hAlt u v).mpr) _ _⟩
  · simp [WP2.forest, forestAdj, ← wp2_adj_iff, hAdj]

private theorem nearestForestConnected_iff (ω : SpreadWgt dd 1) (x y : Site dd) :
    WP2.connected univ (WP2.forest (nearestLabels ω)) x y ↔
    Relation.ReflTransGen (forestAdj ω) x y := by
  refine (connected_univ_iff (fun _ _ h => h.1) x y).trans ?_
  exact ⟨fun h => h.mono (fun u v => (nearestForest_iff ω u v).mp) _ _,
    fun h => h.mono (fun u v => (nearestForest_iff ω u v).mpr) _ _⟩

-- Both Prim steps minimize over the same predicate on oriented boundary edges.
private theorem nearestNext_eq (ω : SpreadWgt dd 1) (seen : Finset (Site dd)) (root : Site dd) :
    WP2.nextEdge (nearestLabels ω) univ (seen : Set (Site dd)) root = fullPrimNext ω seen root := by
  let eligible (e : Site dd × Site dd) :=
    e.1 ∈ seen ∧ e.2 ∉ seen ∧ spreadAdj 1 e.1 e.2
  let weight (e : Site dd × Site dd) := spreadWeight ω e.1 e.2
  let nearestEligible (e : Site dd × Site dd) :=
    e.1 ∈ (seen : Set (Site dd)) ∧ e.2 ∈ univ ∧ e.2 ∉ (seen : Set (Site dd)) ∧ WP2.adj e.1 e.2
  let nearestWeight (e : Site dd × Site dd) := WP2.weight (nearestLabels ω) e.1 e.2
  have hEligible (e) : nearestEligible e ↔ eligible e := by
    simp only [nearestEligible, eligible, Finset.mem_coe, mem_univ, true_and, wp2_adj_iff]
  have hWeight (e) (he : eligible e) : nearestWeight e = weight e :=
    nearestWeight_eq ω ((wp2_adj_iff _ _).mpr he.2.2)
  have hMinimum : (fun e => nearestEligible e ∧
      ∀ e', nearestEligible e' → nearestWeight e ≤ nearestWeight e') =
      (fun e => eligible e ∧ ∀ e', eligible e' → weight e ≤ weight e') := by
    funext e
    apply propext
    simp only [hEligible]
    refine and_congr_right (fun he => forall_congr' fun e' => ?_)
    exact imp_congr_right fun he' => by rw [hWeight e he, hWeight e' he']
  change (if h : ∃ e, (fun e => nearestEligible e ∧
      ∀ e', nearestEligible e' → nearestWeight e ≤ nearestWeight e') e then h.choose else (root, root)) =
    (if h : ∃ e, (fun e => eligible e ∧
      ∀ e', eligible e' → weight e ≤ weight e') e then h.choose else (root, root))
  rw [hMinimum]

private theorem nearestVisited_eq (ω : SpreadWgt dd 1) (root : Site dd) (n : ℕ) :
    WP2.visited (nearestLabels ω) univ root n = (fullPrimVisited ω root n : Set (Site dd)) := by
  induction n with
  | zero => simp [WP2.visited, fullPrimVisited]
  | succ n ih => simp only [WP2.visited, fullPrimVisited, ih, nearestNext_eq, Finset.coe_insert]

private theorem wp2_mem_visited_iff (η : WP2.Wgt dd) (x y : Site dd) (n : ℕ) :
    y ∈ WP2.visited η univ x n ↔ ∃ j ≤ n, WP2.primAt η univ x j = y := by
  induction n with
  | zero => simp [WP2.visited, WP2.primAt, eq_comm]
  | succ n ih =>
    simp only [WP2.visited, mem_insert_iff, ih]
    constructor
    · rintro (he | ⟨j, hj, he⟩)
      · exact ⟨n + 1, le_rfl, he.symm⟩
      · exact ⟨j, hj.step, he⟩
    · rintro ⟨j, hj, he⟩
      rcases hj.eq_or_lt with rfl | hj
      · exact Or.inl he.symm
      · exact Or.inr ⟨j, Nat.lt_succ_iff.mp hj, he⟩

private theorem nearestInvasion_iff (ω : SpreadWgt dd 1) (x y : Site dd) :
    y ∈ WP2.invasion (nearestLabels ω) x ↔ y ∈ invasionSites ω x := by
  simp only [WP2.invasion, invasionSites, mem_range, mem_ofPred_eq, ← Finset.mem_coe,
    ← nearestVisited_eq, wp2_mem_visited_iff]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, j, le_rfl, hj⟩, fun ⟨_, j, _, hj⟩ => ⟨j, hj⟩⟩

private theorem piInv_eq_nearestProb (x y : Site dd) :
    piInv x y = WP2.prob {ω | y ∈ WP2.invasion ω x} := by
  rw [piInv, nearestProb_eq]
  congr 1
  exact Set.ext fun ω => (nearestInvasion_iff ω x y).symm

private theorem tauF_eq_nearestProb (x y : Site dd) :
    tauF x y = WP2.prob {ω | WP2.connected univ (WP2.forest ω) x y} := by
  rw [tauF, nearestProb_eq]
  congr 1
  exact Set.ext fun ω => (nearestForestConnected_iff ω x y).symm

-- Use the same norm comparison factors for both exponents, four and six.
private theorem euclidean_bounds_of_k {c C p j : ℝ} (hc : 0 < c) (hC : 0 < C)
    {m : ℕ} (hm : m ≤ 6) (hexp : j - (dd : ℝ) = -(m : ℝ))
    (z : Site dd) (h : c * k j z ≤ p ∧ p ≤ C * k j z) :
    c / 64 * (1 + latticeNorm z) ^ (-(m : ℤ)) ≤ p ∧
      p ≤ C * (1 + Real.sqrt dd) ^ 6 * (1 + latticeNorm z) ^ (-(m : ℤ)) := by
  rw [k, hexp, Real.rpow_neg_natCast] at h
  have hNorm : 0 ≤ latticeNorm z := Real.sqrt_nonneg _
  have hBase : 1 ≤ 1 + Real.sqrt (dd : ℝ) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hTwo : (2 : ℝ) ^ m ≤ 64 := calc
    (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) hm
    _ = 64 := by norm_num
  have hLower := mul_le_mul_of_nonneg_left
    ((zpow_neg_le_rad m z).trans (mul_le_mul_of_nonneg_right hTwo (by positivity)))
    (show 0 ≤ c / 64 by positivity)
  have hCancel : c / 64 * 64 = c := by ring
  rw [← mul_assoc, hCancel] at hLower
  have hUpper := (zpow_neg_rad_le m z).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBase hm) (by positivity))
  refine ⟨hLower.trans h.1, h.2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hUpper hC.le

/-- [PROVED] The critical asymptotic gives the mean-field estimates. Applying
Bai–Gu–Peres `claim-v0.1.0`, Theorem 2, with its two literature inputs gives
two-sided invasion and forest bounds for every pair of sites. -/
theorem claim22_proved : claim22 := by
  intro hAsymptotic
  have hMF := meanField_dd_one hAsymptotic
  refine ⟨hMF, meanField_proved hAsymptotic, ?_⟩
  intro percolation meeting
  obtain ⟨c, hc, C, hC, hBounds⟩ := (criterion_of_literature percolation meeting dd 1 hMF).1
  have hk : 0 < k 4 (0 : Site dd) := by
    unfold k
    positivity
  have hcC : c ≤ C := le_of_mul_le_mul_right ((hBounds 0).1.1.trans (hBounds 0).1.2) hk
  refine ⟨c / 64, C * (1 + Real.sqrt dd) ^ 6, by positivity, ?_, ?_⟩
  · have hBase : 1 ≤ 1 + Real.sqrt (dd : ℝ) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    exact (div_le_self hc.le (by norm_num)).trans
      (hcC.trans (le_mul_of_one_le_right hC.le (one_le_pow₀ hBase)))
  · intro x y
    dsimp only
    rw [← piInv_eq_nearestProb x y, ← tauF_eq_nearestProb x y,
      piInv_stationary x y, tauF_stationary x y]
    exact ⟨euclidean_bounds_of_k hc hC (m := 6) le_rfl (by norm_num [dd]) (y - x) (hBounds _).1,
      euclidean_bounds_of_k hc hC (m := 4) (by decide) (by norm_num [dd]) (y - x) (hBounds _).2⟩

end MSF10
