import MSF.Highdim.ProofLocalTests
import MSF.Highdim.ProofTargetDensity
import MSF.Highdim.ProofPrefixRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Energy of the post-contact prefix, Lemma 21 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open Filter MeasureTheory Set
open WP2 (Site box rad)
open WP2.FaceMass (finiteBox mem_finiteBox card_finiteBox)
open scoped BigOperators Classical Topology

open private gridCube gridOrigin isVolumeExponent labelsInBox localTargetTest
  localTargetTestCount localTestRadius measurable_reflTransGen measurable_weakWeight
  pathInSet postContactSites preContactMoment targetDensityBounds V_b_subset_domain
  weakExitLaw_isProbabilityMeasure weakPrefixRetained weakPrefixSites from MSF.Highdim.StatementsB
open private mem_weakPrimVisited_iff rad_le_of_spreadAdj rad_triangle weakPrimEdge_minimizes
  from MSF.Highdim.ProofDyadicDensity
open private at_succ_iff contact_of_open_step priorSites prior_subset_visited rad_sub_rev
  from MSF.Highdim.ProofExploration
open private first_contact_boundary integrable_mass_pow visited_radius_le winner_open_of_contact
  from MSF.Highdim.ProofPrefixRadius
open private stretchedExp_le_rpow weakPrefixSites_card from MSF.Highdim.ProofCapacityVolume
open private spreadOpened_symm from MSF.Highdim.ProofForestLower
open private measurable_weakLabels weakLabels weakLabels_map weakLabels_weight
  weakThreshold from MSF.Highdim.ProofPropUpper
open private basin_subset_localTargetTest localTargetTest_mono from MSF.Highdim.ProofTargetDensity

attribute [local instance] weakExitLaw_isProbabilityMeasure

variable {d R : ℕ} {D : Finset (Site d)}

/- Retained prefixes and the pre-contact moment, paper lines 1497–1500. -/

private theorem rad_triangle_nat (x y z : Site d) :
    rad (x - z) ≤ rad (x - y) + rad (y - z) := by
  exact_mod_cast rad_triangle x y z

private theorem retained_subset_domain {ω : WeakExitWgt R D} {o : D} {n : ℕ}
    (hn : 1 ≤ n) (hRetained : weakPrefixRetained ω o n) : weakPrefixSites ω o n ⊆ D := by
  intro z hz
  obtain ⟨i, hi, hAt⟩ := (mem_weakPrimVisited_iff ω o z (n - 1)).mp hz
  obtain ⟨x, hx, hAt'⟩ := hRetained i (by omega)
  rwa [Option.some.inj (hAt.symm.trans hAt')]

private theorem visited_connected (ω : WeakExitWgt R D) (o : D) (m : ℕ) :
    o.val ∈ weakPrimVisited ω o m ∧
      ∀ z ∈ weakPrimVisited ω o m,
        pathInSet (weakPrimVisited ω o m : Set (Site d)) (spreadAdj R) o.val z := by
  induction m with
  | zero =>
    refine ⟨by simp [weakPrimVisited], ?_⟩
    intro z hz
    have he : z = o.val := Finset.mem_singleton.mp hz
    exact ⟨by simp [weakPrimVisited], hz, he ▸ Relation.ReflTransGen.refl⟩
  | succ m ih =>
    cases he : weakPrimEdge ω o m with
    | none =>
      have hEq : weakPrimVisited ω o (m + 1) = weakPrimVisited ω o m := by
        rw [weakPrimVisited, ← weakPrimEdge, he]
      simpa only [hEq] using ih
    | some e =>
      have hEdge := (weakPrimEdge_minimizes he).1
      have hEq : weakPrimVisited ω o (m + 1) = insert e.2 (weakPrimVisited ω o m) := by
        rw [weakPrimVisited, ← weakPrimEdge, he]
      rw [hEq]
      have hSub : weakPrimVisited ω o m ⊆ insert e.2 (weakPrimVisited ω o m) :=
        Finset.subset_insert _ _
      have hOld (z) (hz : z ∈ weakPrimVisited ω o m) :
          pathInSet (↑(insert e.2 (weakPrimVisited ω o m))) (spreadAdj R) o.val z := by
        obtain ⟨ho, hz', hp⟩ := ih.2 z hz
        exact ⟨hSub ho, hSub hz', Relation.ReflTransGen.mono
          (fun _ _ h => ⟨hSub h.1, hSub h.2.1, h.2.2⟩) _ _ hp⟩
      refine ⟨hSub ih.1, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ⟨hSub ih.1, hz, (hOld e.1 hEdge.2.1).2.2.tail
          ⟨hSub hEdge.2.1, hz, hEdge.2.2.2⟩⟩
      · exact hOld z hz'

/-- An open winning edge after contact cannot have its parent strictly before first contact. -/
private theorem before_contact_of_not_target {ω : WeakExitWgt R D} {o : D} {h : ℝ}
    {j : ℕ} {z : Site d} (hz : weakPrimAt ω o j = some z) (hNot : z ∉ S_b ω h) :
    z ∈ V_b ω o h := by
  refine ⟨j, hz, ?_⟩
  intro i hij x hx hContact
  let P (k : ℕ) := ∃ y, weakPrimAt ω o k = some y ∧ y ∈ S_b ω h
  have hExists : ∃ k, P k := ⟨i, x, hx, hContact⟩
  let k := Nat.find hExists
  have hFirst : P k := Nat.find_spec hExists
  obtain ⟨y, hy, hyS⟩ := hFirst
  have hk : k ≤ i := Nat.find_min' hExists ⟨x, hx, hContact⟩
  have hBoundary := (first_contact_boundary hy hyS (fun l hl w hw hwS =>
    Nat.find_min hExists hl ⟨w, hw, hwS⟩)).2
  have hAfter (m : ℕ) : k ≤ m → ∀ w, weakPrimAt ω o m = some w → w ∈ S_b ω h := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hkm w hw
      rcases hkm.eq_or_lt with heq | hlt
      · have hw' : weakPrimAt ω o k = some w := by rw [heq, hw]
        rwa [← Option.some.inj (hy.symm.trans hw')]
      cases m with
      | zero => omega
      | succ l =>
        obtain ⟨u, he⟩ := at_succ_iff.mp hw
        have hEdge := (weakPrimEdge_minimizes he).1
        have hySeen := (mem_weakPrimVisited_iff ω o y l).mpr ⟨k, by omega, hy⟩
        have hOpen := winner_open_of_contact he hySeen hyS
        obtain ⟨s, hs, hu⟩ := (mem_weakPrimVisited_iff ω o u l).mp hEdge.2.1
        have hks : k ≤ s := by
          by_contra! hsk
          have huOld : u ∈ priorSites ω o k := by
            obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            rw [hq]
            exact (mem_weakPrimVisited_iff ω o u q).mpr ⟨s, by omega, hu⟩
          have hwNew : w ∉ priorSites ω o k := fun hwOld =>
            hEdge.2.2.1 (prior_subset_visited ω o (by omega : k ≤ l) hwOld)
          exact hBoundary u huOld w hwNew hOpen
        by_cases hwD : w ∈ D
        · exact contact_of_open_step hwD (spreadOpened_symm hOpen)
            (ih s (by omega) hks u hu)
        · exact Or.inl hwD
  exact hNot (hAfter j (hk.trans hij) z hz)

private theorem postContact_card_le {ω : WeakExitWgt R D} {o : D} {n : ℕ} {h : ℝ}
    (hn : 1 ≤ n) (hRetained : weakPrefixRetained ω o n) :
    n ≤ (postContactSites ω o n h).card + X_b ω o h := by
  let U := weakPrefixSites ω o n
  have hSub : (↑(U.filter fun z => z ∉ C_b ω h) : Set (Site d)) ⊆ V_b ω o h := by
    intro z hz
    obtain ⟨hzU, hzNot⟩ := Finset.mem_filter.mp hz
    obtain ⟨i, _, hAt⟩ := (mem_weakPrimVisited_iff ω o z (n - 1)).mp hzU
    exact before_contact_of_not_target hAt fun hzS => hzNot
      ⟨hzS, retained_subset_domain hn hRetained hzU⟩
  have hCard := Set.ncard_le_ncard hSub (D.finite_toSet.subset (V_b_subset_domain ω o h))
  rw [Set.ncard_coe_finset] at hCard
  change _ ≤ X_b ω o h at hCard
  have hSplit := Finset.card_filter_add_card_filter_not (s := U) (p := fun z => z ∈ C_b ω h)
  change (postContactSites ω o n h).card + _ = U.card at hSplit
  rw [weakPrefixSites_card hn hRetained] at hSplit
  omega

private theorem postContact_size_tail {h₀ t a H : ℝ} (hh₀ : 0 < h₀) (ht : 0 < t)
    (hVolume : isVolumeExponent d R h₀ t) (ha : 0 < a) (hat : a < 1 / t) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D : Finset (Site d)) (o : D) (n : ℕ), 1 ≤ n →
      (weakExitLaw R D).real {ω | (n : ℝ) / 2 ≤ (X_b ω o (h₀ * (n : ℝ) ^ (-a)) : ℝ)}
        ≤ K * (n : ℝ) ^ (-H) := by
  have hGap : 0 < 1 - a * t := sub_pos.mpr ((lt_div_iff₀ ht).mp hat)
  let j := max 1 ⌈H / (1 - a * t)⌉₊
  have hj : 1 ≤ j := le_max_left _ _
  have hExponent : (j : ℝ) * (a * t - 1) ≤ -H := by
    have hJ := (Nat.le_ceil (H / (1 - a * t))).trans
      (Nat.cast_le.mpr (le_max_right 1 ⌈H / (1 - a * t)⌉₊))
    linarith only [(div_le_iff₀ hGap).mp hJ]
  obtain ⟨C, hC, hMoment⟩ := hVolume j hj
  refine ⟨C * h₀ ^ (-(j : ℝ) * t) * (2 : ℝ) ^ j, by positivity, ?_⟩
  intro D o n hn
  let h := h₀ * (n : ℝ) ^ (-a)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hh : 0 < h := by dsimp [h]; positivity
  have hhLe : h ≤ h₀ :=
    mul_le_of_le_one_right hh₀.le (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (neg_nonpos.mpr ha.le))
  have hMarkov :
      (weakExitLaw R D).real {ω | (n : ℝ) / 2 ≤ (X_b ω o h : ℝ)} ≤
        preContactMoment R o h j / ((n : ℝ) / 2) ^ j := by
    apply (le_div_iff₀ (show 0 < ((n : ℝ) / 2) ^ j by positivity)).mpr
    rw [mul_comm]
    have hSub : {ω : WeakExitWgt R D | (n : ℝ) / 2 ≤ (X_b ω o h : ℝ)} ⊆
        {ω | ((n : ℝ) / 2) ^ j ≤ (X_b ω o h : ℝ) ^ j} :=
      fun ω hω => pow_le_pow_left₀ (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
        (show (n : ℝ) / 2 ≤ (X_b ω o h : ℝ) from hω) j
    refine (mul_le_mul_of_nonneg_left (measureReal_mono hSub) (by positivity)).trans
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by positivity)
        (integrable_mass_pow o h j) (((n : ℝ) / 2) ^ j))
  calc
    _ ≤ preContactMoment R o h j / ((n : ℝ) / 2) ^ j := hMarkov
    _ ≤ C * h ^ (-(j : ℝ) * t) / ((n : ℝ) / 2) ^ j :=
      div_le_div_of_nonneg_right (hMoment D o h hh hhLe) (by positivity)
    _ = (C * h₀ ^ (-(j : ℝ) * t) * (2 : ℝ) ^ j) * (n : ℝ) ^ ((j : ℝ) * (a * t - 1)) := by
      dsimp only [h]
      rw [Real.mul_rpow hh₀.le (by positivity), ← Real.rpow_mul hnPos.le, div_pow,
        div_div_eq_mul_div]
      calc
        _ = (C * h₀ ^ (-(j : ℝ) * t) * (2 : ℝ) ^ j) *
            ((n : ℝ) ^ (-a * (-(j : ℝ) * t)) / (n : ℝ) ^ j) := by ring
        _ = _ := by
          rw [← Real.rpow_natCast (n : ℝ) j, ← Real.rpow_sub hnPos]
          congr 2
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hExponent)
      (by positivity)

/- Local density and the grid cover, paper lines 1502–1516. -/

private theorem mem_box_iff_coordinates (x y : Site d) (r : ℕ) :
    y ∈ box x r ↔ ∀ j, -(r : ℤ) ≤ y j - x j ∧ y j - x j ≤ (r : ℤ) := by
  change rad (y - x) ≤ r ↔ _
  rw [WP2.ModelChecks.rad_le_iff]
  simp only [Pi.sub_apply]
  exact forall_congr' fun _ => by omega

private def gridIndex (r : ℕ) (y : Site d) : Site d := fun j => y j / (r : ℤ)

private theorem mem_gridCube_gridIndex {r : ℕ} (hr : 0 < r) (y : Site d) :
    y ∈ gridCube r (gridIndex r y) := by
  intro j
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hMul := Int.ediv_mul_le (y j) hr'.ne'
  have hMod := Int.emod_lt_of_pos (y j) hr'
  have hDiv := Int.emod_add_mul_ediv (y j) (r : ℤ)
  dsimp [gridOrigin, gridIndex]
  rw [mul_comm] at hMul
  omega

private theorem gridCube_subset_box (r : ℕ) (i : Site d) :
    gridCube r i ⊆ box (gridOrigin r i) r := by
  intro y hy
  rw [mem_box_iff_coordinates]
  intro j
  obtain ⟨hl, hu⟩ := hy j
  omega

private theorem gridIndex_mem_box {m r : ℕ} (hm : 0 < m) {y : Site d}
    (hy : y ∈ box 0 r) : gridIndex m y ∈ box 0 (r / m + 1) := by
  rw [mem_box_iff_coordinates] at hy ⊢
  intro j
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hDiv : r < (r / m + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have hDiv' : (r : ℤ) < ((r / m + 1 : ℕ) : ℤ) * (m : ℤ) := by exact_mod_cast hDiv
  have hBounds := hy j
  simp only [Pi.zero_apply, sub_zero] at hBounds
  have hLower := Int.le_ediv_of_mul_le hm'
    (show -((r / m + 1 : ℕ) : ℤ) * m ≤ y j by rw [neg_mul]; omega)
  have hUpper := Int.ediv_le_of_le_mul hm'
    (show y j ≤ ((r / m + 1 : ℕ) : ℤ) * m by omega)
  simpa only [gridIndex, Pi.zero_apply, sub_zero] using And.intro hLower hUpper

private theorem gridCover_center {m r : ℕ} (hm : m ≤ r) {x o i : Site d} {M : ℕ}
    (hx : x ∈ box o M) (hr : r ≤ M) (hi : i ∈ box 0 (r / m + 1)) :
    x + gridOrigin m i ∈ box o (3 * M) := by
  have hMul : (r / m + 1) * m ≤ 2 * M := by
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self r m
    omega
  have hNear : x + gridOrigin m i ∈ box x (2 * M) := by
    rw [mem_box_iff_coordinates] at hi ⊢
    intro j
    have h := hi j
    simp only [Pi.zero_apply, sub_zero] at h
    have hl := mul_le_mul_of_nonneg_left h.1 (show (0 : ℤ) ≤ m from Int.natCast_nonneg _)
    have hu := mul_le_mul_of_nonneg_left h.2 (show (0 : ℤ) ≤ m from Int.natCast_nonneg _)
    have hMul' : (m : ℤ) * ((r / m + 1 : ℕ) : ℤ) ≤ ((2 * M : ℕ) : ℤ) := by
      rw [mul_comm]
      exact_mod_cast hMul
    simp only [Pi.add_apply, gridOrigin, add_sub_cancel_left]
    rw [mul_neg] at hl
    omega
  exact (rad_triangle_nat (x + gridOrigin m i) x o).trans (by
    have h₁ : rad (x + gridOrigin m i - x) ≤ 2 * M := hNear
    have h₂ : rad (x - o) ≤ M := hx
    omega)

private def sitesInBox (S : Set (Site d)) (x : Site d) (r : ℕ) : Finset (Site d) :=
  (finiteBox x r).filter fun z => z ∈ S

private theorem mem_sitesInBox {S : Set (Site d)} {x z : Site d} {r : ℕ} :
    z ∈ sitesInBox S x r ↔ z ∈ S ∧ z ∈ box x r := by
  simp only [sitesInBox, Finset.mem_filter, mem_finiteBox, and_comm]

private theorem card_sitesInBox (S : Set (Site d)) (x : Site d) (r : ℕ) :
    (sitesInBox S x r).card = (S ∩ box x r).ncard := by
  rw [← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext fun _ => mem_sitesInBox)

private theorem box_card_le (x : Site d) {r : ℕ} (hr : 1 ≤ r) :
    ((finiteBox x r).card : ℝ) ≤ (3 * (r : ℝ)) ^ d := by
  rw [card_finiteBox, Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  push_cast
  linarith

private theorem gridCover_card (S : Set (Site d)) (x : Site d) {m r : ℕ}
    (hm : 0 < m) (hmr : m ≤ r) {A : ℝ} (hA : 0 ≤ A)
    (hEach : ∀ i ∈ box (0 : Site d) (r / m + 1),
      ((sitesInBox S (x + gridOrigin m i) m).card : ℝ) ≤ A) :
    ((sitesInBox S x r).card : ℝ) ≤ (5 * (r : ℝ) / (m : ℝ)) ^ d * A := by
  let I := finiteBox (0 : Site d) (r / m + 1)
  let B (i : Site d) := sitesInBox S (x + gridOrigin m i) m
  have hCover : sitesInBox S x r ⊆ I.biUnion B := by
    intro y hy
    obtain ⟨hyS, hyB⟩ := mem_sitesInBox.mp hy
    let i := gridIndex m (y - x)
    have hIndex : i ∈ I := (mem_finiteBox ..).mpr
      (gridIndex_mem_box hm (show rad ((y - x) - 0) ≤ r by
        rw [sub_zero]
        exact hyB))
    refine Finset.mem_biUnion.mpr ⟨i, hIndex, mem_sitesInBox.mpr ⟨hyS, ?_⟩⟩
    have hBox := gridCube_subset_box m i (mem_gridCube_gridIndex hm (y - x))
    rw [mem_box_iff_coordinates] at hBox ⊢
    simpa only [Pi.sub_apply, Pi.add_apply, sub_sub] using hBox
  have hI : (I.card : ℝ) ≤ (5 * (r : ℝ) / m) ^ d := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hmr' : (m : ℝ) ≤ r := Nat.cast_le.mpr hmr
    have hDiv : ((r / m : ℕ) : ℝ) * (m : ℝ) ≤ r := by exact_mod_cast Nat.div_mul_le_self r m
    dsimp only [I]
    rw [card_finiteBox, Nat.cast_pow]
    apply pow_le_pow_left₀ (by positivity)
    apply (le_div_iff₀ hm').mpr
    push_cast
    nlinarith only [hDiv, hmr']
  calc
    _ ≤ ((I.biUnion B).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hCover)
    _ ≤ ∑ i ∈ I, ((B i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, A := Finset.sum_le_sum fun i hi => hEach i ((mem_finiteBox ..).mp hi)
    _ = (I.card : ℝ) * A := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hI hA

private theorem localCover_radius (hd : 6 ≤ d) {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hLarge : 2 ≤ (c / 8) / Real.sqrt h) :
    let m := ⌊(c / 8) / Real.sqrt h⌋₊
    1 ≤ m ∧ 4 * m ≤ localTestRadius c h ∧
      (m : ℝ) ^ (4 : ℕ) ≤ (16 / c) ^ (2 : ℕ) * h * (m : ℝ) ^ d := by
  dsimp only
  let m := ⌊(c / 8) / Real.sqrt h⌋₊
  change 1 ≤ m ∧ 4 * m ≤ localTestRadius c h ∧ _
  have hm : 1 ≤ m := Nat.le_floor (by norm_cast; linarith)
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hRoot := Real.sqrt_pos.2 hh
  have hUpper : (m : ℝ) ≤ (c / 8) / Real.sqrt h := Nat.floor_le (by positivity)
  have hLower : c / 16 ≤ (m : ℝ) * Real.sqrt h := by
    have hFloor : (c / 8) / Real.sqrt h < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h := (div_le_iff₀ hRoot).mp (show (c / 8) / Real.sqrt h ≤ 2 * (m : ℝ) by
      linarith only [hFloor, hm₁])
    linarith only [h]
  have hRadius : 4 * m ≤ localTestRadius c h := by
    apply Nat.le_floor
    push_cast
    rw [div_div] at hUpper
    have hu := (le_div_iff₀ (show 0 < 8 * Real.sqrt h by positivity)).mp hUpper
    apply (le_div_iff₀ hRoot).mpr
    nlinarith only [hu, mul_nonneg (Nat.cast_nonneg m) hRoot.le]
  have hSq : 1 ≤ (16 / c) ^ (2 : ℕ) * h * (m : ℝ) ^ (2 : ℕ) := by
    have hOne : 1 ≤ (16 / c) * Real.sqrt h * (m : ℝ) := by
      have hMul := (div_le_iff₀ (show (0 : ℝ) < 16 by norm_num)).mp hLower
      calc
        1 = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
        _ ≤ c⁻¹ * ((m : ℝ) * Real.sqrt h * 16) :=
          mul_le_mul_of_nonneg_left hMul (by positivity)
        _ = _ := by rw [div_eq_mul_inv]; ring
    have hPower := one_le_pow₀ (n := 2) hOne
    rwa [mul_pow, mul_pow, Real.sq_sqrt hh.le] at hPower
  refine ⟨hm, hRadius, ?_⟩
  calc
    _ ≤ ((16 / c) ^ 2 * h * (m : ℝ) ^ 2) * (m : ℝ) ^ 4 :=
      le_mul_of_one_le_left (by positivity) hSq
    _ = (16 / c) ^ 2 * h * (m : ℝ) ^ 6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm₁ hd) (by positivity)

private def densityFailure (R : ℕ) (D : Finset (Site d)) (o : Site d) (M m : ℕ)
    (h s A : ℝ) : Set (WeakExitWgt R D) :=
  ⋃ x ∈ finiteBox o (3 * M), ⋃ r ∈ (Finset.Icc 1 M).filter (· ≤ m),
    {ω | A * (s ^ 2 * (r : ℝ) ^ 4 + h * (r : ℝ) ^ d) <
      ((sitesInBox (C_b ω h) x r).card : ℝ)}

private theorem density_failure_probability (o : Site d) {M m : ℕ} (hM : 1 ≤ M)
    {h s A : ℝ} (hA : 0 < A)
    (hLocal : ∀ x : Site d, ∀ r : ℕ, 1 ≤ r → r ≤ m →
      (weakExitLaw R D).real {ω | A * (s ^ 2 * (r : ℝ) ^ 4 + h * (r : ℝ) ^ d) <
        ((sitesInBox (C_b ω h) x r).card : ℝ)} ≤ A * (r : ℝ) ^ d * Real.exp (-s)) :
    (weakExitLaw R D).real (densityFailure R D o M m h s A) ≤
      (2 * (9 : ℝ) ^ d * A) * (M : ℝ) ^ (2 * d + 1) * Real.exp (-s) := by
  let μ := weakExitLaw R D
  let I := finiteBox o (3 * M)
  let J := (Finset.Icc 1 M).filter (· ≤ m)
  let E (x : Site d) (r : ℕ) : Set (WeakExitWgt R D) :=
    {ω | A * (s ^ 2 * (r : ℝ) ^ 4 + h * (r : ℝ) ^ d) <
      ((sitesInBox (C_b ω h) x r).card : ℝ)}
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hI : (I.card : ℝ) ≤ (9 * (M : ℝ)) ^ d := by
    have h := box_card_le o (show 1 ≤ 3 * M by omega)
    push_cast at h
    simpa only [I, ← mul_assoc, show (3 : ℝ) * 3 = 9 by norm_num] using h
  have hJ : (J.card : ℝ) ≤ 2 * (M : ℝ) := by
    have hSub : J ⊆ Finset.range (M + 1) := fun r hr =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2)
    have hc := Finset.card_le_card hSub
    rw [Finset.card_range] at hc
    have hc' : (J.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hc
    linarith only [hc', hM₁]
  have hAt (x : Site d) :
      μ.real (⋃ r ∈ J, E x r) ≤ (2 * (M : ℝ)) * (A * (M : ℝ) ^ d * Real.exp (-s)) := by
    calc
      _ ≤ ∑ r ∈ J, μ.real (E x r) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _r ∈ J, A * (M : ℝ) ^ d * Real.exp (-s) := by
        refine Finset.sum_le_sum fun r hr => ?_
        obtain ⟨hr', hrm⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr₁, hrM⟩ := Finset.mem_Icc.mp hr'
        exact (hLocal x r hr₁ hrm).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hrM) _)
            hA.le) (Real.exp_nonneg _))
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hJ (by positivity)
  calc
    _ ≤ ∑ x ∈ I, μ.real (⋃ r ∈ J, E x r) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ I, (2 * (M : ℝ)) * (A * (M : ℝ) ^ d * Real.exp (-s)) :=
      Finset.sum_le_sum fun x _ => hAt x
    _ ≤ (9 * (M : ℝ)) ^ d * ((2 * (M : ℝ)) * (A * (M : ℝ) ^ d * Real.exp (-s))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hI (by positivity)
    _ = _ := by rw [mul_pow, pow_succ, Nat.mul_comm 2 d, pow_mul]; ring

private theorem density_of_not_failure {o x : Site d} {M m r : ℕ} {h s A B : ℝ}
    {ω : WeakExitWgt R D} (hh : 0 < h) (hs : 1 ≤ s) (hA : 0 < A) (hB : 0 ≤ B)
    (hm : 1 ≤ m) (hmass : (m : ℝ) ^ (4 : ℕ) ≤ B * h * (m : ℝ) ^ d)
    (hx : x ∈ box o M) (hr : 1 ≤ r) (hrM : r ≤ M)
    (hGood : ω ∉ densityFailure R D o M m h s A) :
    ((sitesInBox (C_b ω h) x r).card : ℝ) ≤
      (A * (1 + (5 : ℝ) ^ d * (B + 1))) * s ^ 2 * ((r : ℝ) ^ 4 + h * (r : ℝ) ^ d) := by
  have hs₂ : 1 ≤ s ^ (2 : ℕ) := one_le_pow₀ hs
  have hLocal (y : Site d) (q : ℕ) (hy : y ∈ box o (3 * M)) (hq : 1 ≤ q)
      (hqM : q ≤ M) (hqm : q ≤ m) :
      ((sitesInBox (C_b ω h) y q).card : ℝ) ≤ A * (s ^ 2 * (q : ℝ) ^ 4 + h * (q : ℝ) ^ d) :=
    le_of_not_gt fun h => hGood (mem_iUnion₂.mpr ⟨y, (mem_finiteBox ..).mpr hy,
      mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq, hqM⟩, hqm⟩, h⟩⟩)
  by_cases hrm : r ≤ m
  · refine (hLocal x r (show rad (x - o) ≤ 3 * M from
        (show rad (x - o) ≤ M from hx).trans (by omega)) hr hrM hrm).trans ?_
    have hTerm : h * (r : ℝ) ^ d ≤ s ^ 2 * (h * (r : ℝ) ^ d) :=
      le_mul_of_one_le_left (by positivity) hs₂
    calc
      _ ≤ A * (s ^ 2 * (r : ℝ) ^ 4 + s ^ 2 * (h * (r : ℝ) ^ d)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hTerm _) hA.le
      _ = A * s ^ 2 * ((r : ℝ) ^ 4 + h * (r : ℝ) ^ d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA.le
          (le_add_of_nonneg_right (by positivity))) (by positivity)) (by positivity)
  · have hmr := (lt_of_not_ge hrm).le
    have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hAt (i : Site d) (hi : i ∈ box 0 (r / m + 1)) :
        ((sitesInBox (C_b ω h) (x + gridOrigin m i) m).card : ℝ) ≤
          A * (B + 1) * s ^ 2 * h * (m : ℝ) ^ d := by
      refine (hLocal _ _ (gridCover_center hmr hx hrM hi) hm (hmr.trans hrM) le_rfl).trans ?_
      have hTerm : h * (m : ℝ) ^ d ≤ s ^ 2 * (h * (m : ℝ) ^ d) :=
        le_mul_of_one_le_left (by positivity) hs₂
      calc
        _ ≤ A * (s ^ 2 * (B * h * (m : ℝ) ^ d) + s ^ 2 * (h * (m : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hmass (sq_nonneg _)) hTerm) hA.le
        _ = _ := by ring
    calc
      _ ≤ (5 * (r : ℝ) / (m : ℝ)) ^ d * (A * (B + 1) * s ^ 2 * h * (m : ℝ) ^ d) :=
        gridCover_card _ _ hm hmr (by positivity) hAt
      _ = A * ((5 : ℝ) ^ d * (B + 1)) * s ^ 2 * (h * (r : ℝ) ^ d) := by
        rw [div_pow, mul_pow]
        field_simp
      _ ≤ _ := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hA.le
        · exact le_add_of_nonneg_left (by positivity)
        · positivity
        · positivity

private theorem log_scale {H : ℝ} (hH : 0 < H) (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let s := 1 + ((p : ℝ) + H) * Real.log (2 * (n : ℝ))
    1 ≤ s ∧ s ≤ (1 / Real.log 2 + (p : ℝ) + H) * Real.log (2 * (n : ℝ)) ∧
      (n : ℝ) ^ p * Real.exp (-s) ≤ (n : ℝ) ^ (-H) := by
  dsimp only
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hLog := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) ≤ 2 * (n : ℝ) by linarith only [hn₁])
  have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogn := Real.log_le_log hn₀ (show (n : ℝ) ≤ 2 * (n : ℝ) by linarith only [hn₁])
  have hPH : 0 ≤ (p : ℝ) + H := by positivity
  refine ⟨le_add_of_nonneg_right (mul_nonneg hPH (hLog₂.le.trans hLog)), ?_, ?_⟩
  · have hOne : 1 ≤ 1 / Real.log 2 * Real.log (2 * (n : ℝ)) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hLog₂, one_mul]
      exact hLog
    linarith only [hOne]
  · have hExp : Real.exp (-(1 + ((p : ℝ) + H) * Real.log (2 * (n : ℝ)))) ≤
        (n : ℝ) ^ (-((p : ℝ) + H)) := by
      rw [Real.rpow_def_of_pos hn₀]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hLogn hPH])
    refine (mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast (n : ℝ) p, ← Real.rpow_add hn₀]
    congr 1
    ring

/- Local flags under the weak-exit law, paper lines 1530–1554. -/

private theorem measurable_targetCount {Ω : Type*} [MeasurableSpace Ω]
    (labels : Ω → WeakExitWgt R D) (h : ℝ) (x : Site d) (r L : ℕ)
    (hOpen : ∀ u ∈ D, ∀ v, u ∈ box x L →
      Measurable (fun ω => spreadOpened (weakExitExtend (labels ω)) ((spreadPc d R : ℝ) + h) u v)) :
    Measurable (fun ω => (localTargetTestCount (labels ω) h x r L : ℝ)) := by
  let T := (D : Set (Site d)) ∩ box x L
  let edge (ω : Ω) := spreadOpened (weakExitExtend (labels ω)) ((spreadPc d R : ℝ) + h)
  have hEdge (u v : Site d) : Measurable (fun ω => u ∈ T ∧ v ∈ T ∧ edge ω u v) := by
    by_cases hu : u ∈ T
    · exact measurable_const.and (measurable_const.and (hOpen u hu.1 v hu.2))
    · simp [hu]
  refine (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp <|
    measurable_ncard.comp (measurable_set_iff.mpr fun z => ?_)
  refine measurable_const.and (measurable_const.and (.exists fun y => ?_))
  change Measurable (fun ω => pathInSet T (edge ω) z y ∧ _)
  by_cases hy : y ∈ T
  · exact (measurable_const.and (measurable_const.and (measurable_reflTransGen hEdge z y))).and
      (measurable_const.or (.exists fun v => measurable_const.and (hOpen y hy.1 v hy.2)))
  · simp [pathInSet, hy]

private def flagRadius (d r : ℕ) : ℕ := 8 * r ^ d

private def flagLevel (d r : ℕ) (c : ℝ) : ℝ := (c / (flagRadius d r : ℝ)) ^ 2

private def flagThreshold (d r : ℕ) (c A : ℝ) : ℝ :=
  A * (((r : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) * ((2 * r : ℕ) : ℝ) ^ (4 : ℕ) +
    flagLevel d r c * ((2 * r : ℕ) : ℝ) ^ d)

private def cubeFlag (R : ℕ) (D : Finset (Site d)) (r : ℕ) (c A : ℝ) (i : Site d) :
    Set (WeakExitWgt R D) :=
  {ω | flagThreshold d r c A <
    (localTargetTestCount ω (flagLevel d r c) (gridOrigin r i) (2 * r) (flagRadius d r) : ℝ)}

private def flaggedIndices {Ω : Type*} (flag : Site d → Set Ω) (r : ℕ)
    (U : Finset (Site d)) (ω : Ω) : Set (Site d) :=
  {i | ω ∈ flag i ∧ ∃ z ∈ U, z ∈ gridCube r i}

private def flagFailure {Ω : Type*} (R : ℕ) (flag : Site d → Set Ω) (r n : ℕ)
    (ν : ℝ) (o : Site d) : Set Ω :=
  {ω | ∃ U : Finset (Site d), U.card = n ∧ o ∈ U ∧
    (∀ z ∈ U, pathInSet (U : Set (Site d)) (spreadAdj R) o z) ∧
    (n : ℝ) * (r : ℝ) ^ (-ν) < ((flaggedIndices flag r U ω).ncard : ℝ)}

private theorem measurable_flagFailure {Ω : Type*} [MeasurableSpace Ω]
    (flag : Site d → Set Ω) (hFlag : ∀ i, MeasurableSet (flag i)) (r n : ℕ) (ν : ℝ) (o : Site d) :
    MeasurableSet (flagFailure R flag r n ν o) := by
  have hCount (U : Finset (Site d)) : Measurable (fun ω => ((flaggedIndices flag r U ω).ncard : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_ncard.comp <|
      measurable_set_iff.mpr fun i => (measurableSet_setOfPred.mp (hFlag i)).and measurable_const)
  exact (Measurable.exists fun U => measurable_const.and (measurable_const.and
    (measurable_const.and (Measurable.lt measurable_const (hCount U))))).setOf

private theorem cubeFlag_measurable (r : ℕ) (c A : ℝ) (i : Site d) :
    MeasurableSet (cubeFlag R D r c A i) :=
  measurableSet_lt measurable_const (measurable_targetCount id _ _ _ _
    fun u _ v _ => measurable_const.and ((measurable_weakWeight u v).le' measurable_const))

private theorem cubeFlag_label_measurable (r : ℕ) (c A : ℝ) (i : Site d) {M : ℕ}
    (hM : flagRadius d r + R ≤ M) :
    MeasurableSet[labelsInBox R (box (gridOrigin r i) M)]
      (weakLabels D ⁻¹' cubeFlag R D r c A i) := by
  let x := gridOrigin r i
  let L := flagRadius d r
  let E := {e : SpreadBond d R // ∀ z ∈ e.val, z ∈ box x M}
  let _ : MeasurableSpace (SpreadWgt d R) := labelsInBox R (box x M)
  refine measurableSet_lt measurable_const (measurable_targetCount (weakLabels D) _ _ _ _
    fun u hu v hBox => ?_)
  by_cases ha : spreadAdj R u v
  · have hu' : u ∈ box x M := (show rad (u - x) ≤ L from hBox).trans (by omega)
    have hv' : v ∈ box x M := (rad_triangle_nat v u x).trans (by
      have hVU := rad_le_of_spreadAdj ha
      rw [rad_sub_rev] at hVU
      have hUX : rad (u - x) ≤ L := hBox
      omega)
    let e : SpreadBond d R := ⟨s(u, v), ha⟩
    have he : ∀ z ∈ e.val, z ∈ box x M := by
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hu'
      · exact hv'
    have hEval : Measurable (fun ω : SpreadWgt d R => ω e) :=
      (measurable_pi_apply (⟨e, he⟩ : E)).comp
        (comap_measurable (fun (ω : SpreadWgt d R) (f : E) => ω f.val))
    have hWeight : Measurable (fun ω : SpreadWgt d R =>
        spreadWeight (weakExitExtend (weakLabels D ω)) u v) := by
      have hEq (ω : SpreadWgt d R) : spreadWeight (weakExitExtend (weakLabels D ω)) u v =
          (Icc.convexComb (weakThreshold (D : Set (Site d)) e) 1 (ω e) : ℝ) := by
        rw [weakLabels_weight ω hu ha, spreadWeight, dite_eq_left ha]
        rfl
      simp only [hEq]
      exact continuous_subtype_val.measurable.comp
        ((Icc.continuous_convexComb (weakThreshold (D : Set (Site d)) e) 1).measurable.comp hEval)
    exact measurable_const.and (hWeight.le' measurable_const)
  · simp [spreadOpened, ha]

private theorem flagLevel_pos {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) :
    0 < flagLevel d r c := by
  have hL : (0 : ℝ) < (flagRadius d r : ℝ) := by
    simp only [flagRadius, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  unfold flagLevel
  positivity

private theorem flagLevel_radius {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) :
    localTestRadius c (flagLevel d r c) = flagRadius d r := by
  have hL : (0 : ℝ) < (flagRadius d r : ℝ) :=
    Nat.cast_pos.mpr (by unfold flagRadius; positivity)
  rw [localTestRadius, flagLevel, Real.sqrt_sq (by positivity), div_div_eq_mul_div,
    mul_comm, mul_div_cancel_right₀ _ hc.ne', Nat.floor_natCast]

private theorem flagLevel_mul_pow {r : ℕ} (hr : 1 ≤ r) (c : ℝ) :
    flagLevel d r c * (r : ℝ) ^ (2 * d) = (c / 8) ^ 2 := by
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [flagLevel, flagRadius, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm 2 d,
    pow_mul, div_pow, mul_pow]
  field_simp

private theorem flagLevel_eq {r : ℕ} (hr : 1 ≤ r) (c : ℝ) :
    flagLevel d r c = (c / 8) ^ 2 * (r : ℝ) ^ (-(2 * (d : ℝ))) := by
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [Real.rpow_neg hr₀.le, ← div_eq_mul_inv, eq_div_iff (Real.rpow_pos_of_pos hr₀ _).ne',
    show 2 * (d : ℝ) = ((2 * d : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  exact flagLevel_mul_pow hr c

private theorem flagThreshold_le {r : ℕ} (hr : 1 ≤ r) {c A : ℝ} (hA : 0 ≤ A) :
    flagThreshold d r c A ≤
      (A * (16 + (c / 8) ^ 2 * (2 : ℝ) ^ d)) * (r : ℝ) ^ (9 / 2 : ℝ) := by
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hFirst :
      ((r : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) * ((2 * r : ℕ) : ℝ) ^ (4 : ℕ) =
        16 * (r : ℝ) ^ (9 / 2 : ℝ) := by
    push_cast
    rw [← Real.rpow_mul_natCast hr₀.le, mul_pow, mul_left_comm, ← Real.rpow_natCast (r : ℝ) 4,
      ← Real.rpow_add hr₀]
    norm_num
  have hSecond : flagLevel d r c * ((2 * r : ℕ) : ℝ) ^ d ≤ (c / 8) ^ 2 * (2 : ℝ) ^ d := by
    push_cast
    rw [mul_pow, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (?_ : flagLevel d r c * (r : ℝ) ^ d ≤ (c / 8) ^ 2)
      (by positivity) |>.trans_eq (mul_comm ..)
    rw [← flagLevel_mul_pow hr c]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ (by omega)) (by unfold flagLevel; positivity)
  have hOne : 1 ≤ (r : ℝ) ^ (9 / 2 : ℝ) := Real.one_le_rpow hr₁ (by norm_num)
  rw [flagThreshold, hFirst]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right (hSecond.trans
    (le_mul_of_one_le_right (by positivity) hOne)) _) hA).trans_eq ?_
  ring

private theorem flag_box_radius {r : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    4 * (2 * r) ≤ flagRadius d r := by
  have h := Nat.pow_le_pow_right hr hd
  rw [pow_one] at h
  simpa only [flagRadius, ← Nat.mul_assoc] using Nat.mul_le_mul_left 8 h

private theorem flag_label_radius {r : ℕ} (hr : 1 ≤ r) {Cstar : ℝ} (hC : 8 + (R : ℝ) ≤ Cstar) :
    flagRadius d r + R ≤ ⌊Cstar * (r : ℝ) ^ d⌋₊ := by
  apply Nat.le_floor
  simp only [flagRadius, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hPow : (1 : ℝ) ≤ (r : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hr)
  calc
    _ ≤ 8 * (r : ℝ) ^ d + R * (r : ℝ) ^ d := add_le_add_right
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hPow) _
    _ = (8 + (R : ℝ)) * (r : ℝ) ^ d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

/-- Transfer the flagged-cube estimate from independent uniform labels to the weak-exit labels. -/
private theorem flag_failure_probability (flaggedCubes : paperLemFlaggedCubes) (mf : MeanField d R)
    {A c : ℝ} (ν ξ : ℝ)
    (hν : (d : ℝ) + 3 < ν) (hξ : ν + (d : ℝ) * ((d : ℝ) - 1) + 3 < ξ) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ r n : ℕ, r₀ ≤ r → (r : ℝ) ^ ξ ≤ Real.sqrt n → ∀ (o : Site d) (D : Finset (Site d)),
      (∀ i, (weakExitLaw R D).real (cubeFlag R D r c A i) ≤
        A * ((2 * r : ℕ) : ℝ) ^ d * Real.exp (-((r : ℝ) ^ (1 / 4 : ℝ)))) →
      (weakExitLaw R D).real (flagFailure R (cubeFlag R D r c A) r n ν o) ≤
        Real.exp (-(κ * Real.sqrt n)) := by
  let Cstar := max (8 + (R : ℝ)) (A * (2 : ℝ) ^ d)
  have hCstar : 0 < Cstar := (show 0 < 8 + (R : ℝ) by positivity).trans_le (le_max_left _ _)
  obtain ⟨r₀, hr₀, κ, hκ, hFlagged⟩ :=
    flaggedCubes d R mf Cstar 1 hCstar zero_lt_one ν ξ hν hξ
  refine ⟨r₀, hr₀, κ, hκ, ?_⟩
  intro r n hr hn o D hLocal
  let marginal (_ : SpreadBond d R) : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  let flag (i : Site d) := weakLabels D ⁻¹' cubeFlag R D r c A i
  have hMeas (i : Site d) :
      MeasurableSet[labelsInBox R (box (gridOrigin r i) ⌊Cstar * (r : ℝ) ^ d⌋₊)] (flag i) :=
    cubeFlag_label_measurable r c A i (flag_label_radius (hr₀.trans hr) (le_max_left _ _))
  have hProb (i : Site d) : (spreadLaw d R).real (flag i) ≤
      Cstar * (r : ℝ) ^ d * Real.exp (-1 * (r : ℝ) ^ (1 / 4 : ℝ)) := by
    change (spreadLaw d R).real (weakLabels D ⁻¹' cubeFlag R D r c A i) ≤ _
    rw [← map_measureReal_apply (measurable_weakLabels D) (cubeFlag_measurable r c A i), weakLabels_map]
    refine (hLocal i).trans ?_
    rw [neg_one_mul]
    push_cast
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_nonneg _)
  have hMeasFail := measurable_flagFailure (R := R) (cubeFlag R D r c A) (cubeFlag_measurable r c A)
    r n ν o
  rw [← weakLabels_map D, map_measureReal_apply (measurable_weakLabels D) hMeasFail]
  have hPullback : weakLabels D ⁻¹' flagFailure R (cubeFlag R D r c A) r n ν o =
      flagFailure R flag r n ν o := by ext ω; rfl
  rw [hPullback]
  simpa only [spreadLaw, marginal, ProbabilityMeasure.coe_mk, flagFailure, flaggedIndices, neg_mul]
    using hFlagged r n hr hn o marginal flag hMeas hProb

private theorem gridIndex_eq_of_mem_gridCube {r : ℕ} (hr : 1 ≤ r) {i y : Site d}
    (hy : y ∈ gridCube r i) : gridIndex r y = i := by
  funext j
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  obtain ⟨hl, hu⟩ := hy j
  change (r : ℤ) * i j ≤ y j at hl
  change y j < (r : ℤ) * i j + (r : ℤ) at hu
  exact le_antisymm ((Int.ediv_le_iff_le_mul hr').mpr (by rwa [mul_comm]))
    (Int.le_ediv_of_mul_le hr' (by rwa [mul_comm]))

private theorem flaggedIndices_finite {Ω : Type*} (flag : Site d → Set Ω)
    {r : ℕ} (hr : 1 ≤ r) (V : Finset (Site d)) (ω : Ω) :
    (flaggedIndices flag r V ω).Finite :=
  (V.image (gridIndex r)).finite_toSet.subset fun _ ⟨_, y, hy, hyQ⟩ =>
    Finset.mem_image.mpr ⟨y, hy, gridIndex_eq_of_mem_gridCube hr hyQ⟩

private theorem flagged_centers_card {Ω : Type*} (flag : Site d → Set Ω) {r : ℕ} (hr : 1 ≤ r)
    {U V : Finset (Site d)} (hUV : U ⊆ V) (ω : Ω) :
    (((U.filter fun x => ω ∈ flag (gridIndex r x)).card : ℕ) : ℝ) ≤
      ((flaggedIndices flag r V ω).ncard : ℝ) * (3 * (r : ℝ)) ^ d := by
  let B := U.filter fun x => ω ∈ flag (gridIndex r x)
  let I := B.image (gridIndex r)
  have hSub : B ⊆ I.biUnion (fun i => finiteBox (gridOrigin r i) r) := fun x hx =>
    Finset.mem_biUnion.mpr ⟨gridIndex r x, Finset.mem_image_of_mem _ hx, (mem_finiteBox ..).mpr
      (gridCube_subset_box r _ (mem_gridCube_gridIndex hr x))⟩
  have hI : (I.card : ℝ) ≤ ((flaggedIndices flag r V ω).ncard : ℝ) := by
    apply Nat.cast_le.mpr
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun i hi => ?_) (flaggedIndices_finite flag hr V ω)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hxU, hxFlag⟩ := Finset.mem_filter.mp hx
    exact ⟨hxFlag, x, hUV hxU, mem_gridCube_gridIndex hr x⟩
  calc
    _ ≤ ((I.biUnion fun i => finiteBox (gridOrigin r i) r).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hSub)
    _ ≤ ∑ i ∈ I, ((finiteBox (gridOrigin r i) r).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, (3 * (r : ℝ)) ^ d := Finset.sum_le_sum fun i _ => box_card_le (gridOrigin r i) hr
    _ = (I.card : ℝ) * (3 * (r : ℝ)) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hI (by positivity)

/- Summing dyadic annuli, paper lines 1518–1528 and 1556–1564. -/

private def dyadicRadius (j : ℕ) : ℕ := 2 ^ (j + 1)

private theorem dyadicRadius_pos (j : ℕ) : 1 ≤ dyadicRadius j := by
  change 0 < (2 : ℕ) ^ (j + 1)
  positivity

private def annulusSites (U : Finset (Site d)) (x : Site d) (j : ℕ) : Finset (Site d) :=
  U.filter fun y => 2 ^ j < rad (y - x) ∧ rad (y - x) ≤ dyadicRadius j

private def annulusEnergy (U : Finset (Site d)) (j : ℕ) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ annulusSites U x j, k 2 (x - y)

private def dyadicScales (r₀ M : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter fun j => r₀ ≤ dyadicRadius j ∧ dyadicRadius j ≤ M

private theorem kernel_le_one (hd : 2 ≤ d) (z : Site d) : k 2 z ≤ 1 := by
  apply Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith only [hd']

private theorem energy_le_annuli (hd : 2 ≤ d) (U : Finset (Site d)) {r₀ M : ℕ}
    (hr₀ : 1 ≤ r₀) (hPair : ∀ x ∈ U, ∀ y ∈ U, 2 * rad (y - x) ≤ M) :
    energy 2 U ≤ (3 * (r₀ : ℝ)) ^ d * (U.card : ℝ) +
      ∑ j ∈ dyadicScales r₀ M, annulusEnergy U j := by
  let J := dyadicScales r₀ M
  let close (x y : Site d) := if rad (y - x) ≤ r₀ then k 2 (x - y) else 0
  let band (j : ℕ) (x y : Site d) :=
    if 2 ^ j < rad (y - x) ∧ rad (y - x) ≤ dyadicRadius j then k 2 (x - y) else 0
  have hBand (x y : Site d) (hx : x ∈ U) (hy : y ∈ U) :
      k 2 (x - y) ≤ close x y + ∑ j ∈ J, band j x y := by
    by_cases hNear : rad (y - x) ≤ r₀
    · simp only [close, ite_eq_left hNear]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ?_)
      unfold band
      split <;> (try unfold k) <;> positivity
    · let m := rad (y - x)
      have hm : 1 < m := lt_of_le_of_lt hr₀ (lt_of_not_ge hNear)
      let j := Nat.clog 2 m - 1
      have hC : j + 1 = Nat.clog 2 m := by
        have := Nat.clog_pos (by norm_num : 1 < (2 : ℕ)) hm
        dsimp [j]
        omega
      have hlo : 2 ^ j < m := Nat.pow_pred_clog_lt_self (by norm_num) hm
      have hhi : m ≤ dyadicRadius j := by rw [dyadicRadius, hC]; exact Nat.le_pow_clog (by norm_num) m
      have hRM : dyadicRadius j ≤ M := by
        rw [dyadicRadius, pow_succ]
        have h := hPair x hx y hy
        change 2 * m ≤ M at h
        omega
      have hj : j ∈ J := by
        have hJ : j < (2 : ℕ) ^ j := Nat.lt_two_pow_self
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          (lt_of_not_ge hNear).le.trans hhi, hRM⟩
      simp only [close, ite_eq_right hNear, zero_add]
      have hSingle := Finset.single_le_sum (f := fun j => band j x y)
        (fun i _ => by unfold band; split <;> (try unfold k) <;> positivity) hj
      have hInside : 2 ^ j < rad (y - x) ∧ rad (y - x) ≤ dyadicRadius j := ⟨hlo, hhi⟩
      exact (show k 2 (x - y) = band j x y by simp only [band, ite_eq_left hInside]).le.trans hSingle
  have hClose (x : Site d) : (∑ y ∈ U, close x y) ≤ (3 * (r₀ : ℝ)) ^ d := by
    rw [show (∑ y ∈ U, close x y) =
      ∑ y ∈ U.filter (fun y => rad (y - x) ≤ r₀), k 2 (x - y) by rw [Finset.sum_filter]]
    calc
      _ ≤ ∑ _y ∈ U.filter (fun y => rad (y - x) ≤ r₀), (1 : ℝ) :=
        Finset.sum_le_sum fun y _ => kernel_le_one hd _
      _ = ((U.filter fun y => rad (y - x) ≤ r₀).card : ℝ) := by simp
      _ ≤ ((finiteBox x r₀).card : ℝ) := Nat.cast_le.mpr
        (Finset.card_le_card fun _ hy => (mem_finiteBox ..).mpr (Finset.mem_filter.mp hy).2)
      _ ≤ _ := box_card_le x hr₀
  calc
    _ ≤ ∑ x ∈ U, (∑ y ∈ U, (close x y + ∑ j ∈ J, band j x y)) :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hBand x y hx hy
    _ = (∑ x ∈ U, ∑ y ∈ U, close x y) + ∑ j ∈ J, annulusEnergy U j := by
      simp only [Finset.sum_add_distrib, annulusEnergy, annulusSites, Finset.sum_filter, band]
      congr 1
      rw [Finset.sum_comm (s := J)]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ ≤ _ := by
      apply add_le_add_left
      calc
        _ ≤ ∑ _x ∈ U, (3 * (r₀ : ℝ)) ^ d := Finset.sum_le_sum fun x _ => hClose x
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem annulus_card_box (U : Finset (Site d)) (x : Site d) (j : ℕ) :
    ((annulusSites U x j).card : ℝ) ≤ (3 * (dyadicRadius j : ℝ)) ^ d := by
  refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (box_card_le x (dyadicRadius_pos j))
  exact fun _ hy => (mem_finiteBox ..).mpr (Finset.mem_filter.mp hy).2.2

private theorem annulus_le_counts (hd : 2 ≤ d) (U : Finset (Site d)) (j : ℕ) :
    annulusEnergy U j ≤ ((2 : ℝ) ^ ((d : ℝ) - 2) * (dyadicRadius j : ℝ) ^ (2 - (d : ℝ))) *
      ∑ x ∈ U, ((annulusSites U x j).card : ℝ) := by
  let r := dyadicRadius j
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (dyadicRadius_pos j)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold annulusEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [show ((2 : ℝ) ^ ((d : ℝ) - 2) * (r : ℝ) ^ (2 - (d : ℝ))) *
      ((annulusSites U x j).card : ℝ) =
      ∑ _y ∈ annulusSites U x j, (2 : ℝ) ^ ((d : ℝ) - 2) * (r : ℝ) ^ (2 - (d : ℝ)) by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]]
  refine Finset.sum_le_sum fun y hy => ?_
  have hDist : (r : ℝ) / 2 ≤ 1 + (rad (x - y) : ℝ) := by
    have h := (Finset.mem_filter.mp hy).2.1
    rw [rad_sub_rev y x] at h
    have hN : r ≤ 2 * rad (x - y) := by
      dsimp [r, dyadicRadius]
      rw [pow_succ]
      omega
    have hR : (r : ℝ) ≤ 2 * (rad (x - y) : ℝ) := by exact_mod_cast hN
    linarith only [hR]
  calc
    k 2 (x - y) ≤ ((r : ℝ) / 2) ^ (2 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hDist (sub_nonpos.mpr hd')
    _ = _ := by
      rw [Real.div_rpow hr.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        neg_sub, mul_comm]

private theorem annulus_le_of_rows (hd : 2 ≤ d) {U : Finset (Site d)} {n j : ℕ}
    (hCard : U.card ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (hRows : ∀ x ∈ U, ((annulusSites U x j).card : ℝ) ≤ B) :
    annulusEnergy U j ≤
      ((2 : ℝ) ^ ((d : ℝ) - 2) * (dyadicRadius j : ℝ) ^ (2 - (d : ℝ))) * ((n : ℝ) * B) := by
  refine (annulus_le_counts hd U j).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∑ _x ∈ U, B := Finset.sum_le_sum hRows
    _ = (U.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) hB

private theorem annulus_le_of_flags (hd : 6 < d) {U V : Finset (Site d)} {ω : WeakExitWgt R D}
    {h c A ν : ℝ} (hA : 0 < A) {n j : ℕ} (hUV : U ⊆ V) (hCard : V.card = n)
    (hU : (U : Set (Site d)) ⊆ C_b ω h) (hLevel : h ≤ flagLevel d (dyadicRadius j) c)
    (hFlags : ((flaggedIndices (cubeFlag R D (dyadicRadius j) c A) (dyadicRadius j) V ω).ncard : ℝ) ≤
      (n : ℝ) * (dyadicRadius j : ℝ) ^ (-ν)) :
    let r := dyadicRadius j
    annulusEnergy U j ≤ (n : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2) *
      ((A * (16 + (c / 8) ^ 2 * (2 : ℝ) ^ d)) * (r : ℝ) ^ (13 / 2 - (d : ℝ)) +
        ((3 : ℝ) ^ d) ^ 2 * (r : ℝ) ^ ((d : ℝ) + 2 - ν)) := by
  intro r
  let flag := cubeFlag R D r c A
  let flagged (x : Site d) : Prop := ω ∈ flag (gridIndex r x)
  let F := A * (16 + (c / 8) ^ 2 * (2 : ℝ) ^ d)
  have hr : 1 ≤ r := dyadicRadius_pos j
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hBadCard : ((U.filter flagged).card : ℝ) ≤
      ((n : ℝ) * (r : ℝ) ^ (-ν)) * (3 * (r : ℝ)) ^ d :=
    (flagged_centers_card flag hr hUV ω).trans (mul_le_mul_of_nonneg_right hFlags (by positivity))
  have hGoodCard : ((U.filter fun x => ¬flagged x).card : ℝ) ≤ n := Nat.cast_le.mpr
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans ((Finset.card_le_card hUV).trans_eq hCard))
  have hGoodRow (x : Site d) (hx : ¬flagged x) :
      ((annulusSites U x j).card : ℝ) ≤ F * (r : ℝ) ^ (9 / 2 : ℝ) := by
    let x₀ := gridOrigin r (gridIndex r x)
    have hxB : x ∈ box x₀ r := gridCube_subset_box r _ (mem_gridCube_gridIndex hr x)
    have hL : 2 * r ≤ flagRadius d r := (by omega : 2 * r ≤ 4 * (2 * r)).trans
      (flag_box_radius hr (by omega))
    have hSub : (annulusSites U x j : Set (Site d)) ⊆
        {z ∈ box x₀ (2 * r) | z ∈ D ∧
          localTargetTest ω (flagLevel d r c) x₀ (flagRadius d r) z} := by
      intro z hz
      obtain ⟨hzU, _, hzDist⟩ := Finset.mem_filter.mp hz
      have hzB : z ∈ box x₀ (2 * r) := (rad_triangle_nat z x x₀).trans (by
        have hxDist : rad (x - x₀) ≤ r := hxB
        change rad (z - x) ≤ r at hzDist
        omega)
      obtain ⟨_, hzD, hPass⟩ := basin_subset_localTargetTest ω h x₀ hL ⟨hU hzU, hzB⟩
      exact ⟨hzB, hzD, localTargetTest_mono ω hLevel hPass⟩
    have hcount := Set.ncard_le_ncard hSub ((finiteBox x₀ (2 * r)).finite_toSet.subset
      fun _ hz => (mem_finiteBox ..).mpr hz.1)
    rw [Set.ncard_coe_finset] at hcount
    exact (Nat.cast_le.mpr hcount).trans ((le_of_not_gt hx).trans (flagThreshold_le hr hA.le))
  have hCount :
      (∑ x ∈ U, ((annulusSites U x j).card : ℝ)) ≤
        ((n : ℝ) * (r : ℝ) ^ (-ν)) * ((3 * (r : ℝ)) ^ d) ^ 2 +
          (n : ℝ) * (F * (r : ℝ) ^ (9 / 2 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not U flagged]
    apply add_le_add
    · calc
        _ ≤ ∑ _x ∈ U.filter flagged, (3 * (r : ℝ)) ^ d := Finset.sum_le_sum fun x _ =>
          annulus_card_box U x j
        _ = ((U.filter flagged).card : ℝ) * (3 * (r : ℝ)) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := (mul_le_mul_of_nonneg_right hBadCard (by positivity)).trans_eq (by ring)
    · calc
        _ ≤ ∑ _x ∈ U.filter (fun x => ¬flagged x), F * (r : ℝ) ^ (9 / 2 : ℝ) :=
          Finset.sum_le_sum fun x hx => hGoodRow x (Finset.mem_filter.mp hx).2
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hGoodCard (by dsimp [F]; positivity)
  refine ((annulus_le_counts (by omega) U j).trans (mul_le_mul_of_nonneg_left hCount
    (by positivity))).trans_eq ?_
  have hGoodPow : (r : ℝ) ^ (2 - (d : ℝ)) * (r : ℝ) ^ (9 / 2 : ℝ) =
      (r : ℝ) ^ (13 / 2 - (d : ℝ)) := by rw [← Real.rpow_add hr₀]; congr 1; ring
  have hBadPow : (r : ℝ) ^ (2 - (d : ℝ)) * (r : ℝ) ^ (-ν) * (((r : ℝ) ^ d) ^ 2) =
      (r : ℝ) ^ ((d : ℝ) + 2 - ν) := by
    rw [← Real.rpow_natCast (r : ℝ) d, ← Real.rpow_mul_natCast hr₀.le,
      ← Real.rpow_add hr₀, ← Real.rpow_add hr₀]
    congr 1
    push_cast
    ring
  change ((2 : ℝ) ^ ((d : ℝ) - 2) * (r : ℝ) ^ (2 - (d : ℝ))) * _ = _
  rw [mul_pow (3 : ℝ), mul_pow ((3 : ℝ) ^ d), ← hGoodPow, ← hBadPow]
  ring

private theorem annulus_le_of_density (hd : 2 ≤ d) {U : Finset (Site d)} {n j : ℕ} {h B : ℝ}
    (hCard : U.card ≤ n) (hh : 0 < h) (hB : 0 ≤ B)
    (hRows : ∀ x ∈ U, ((annulusSites U x j).card : ℝ) ≤
      B * ((dyadicRadius j : ℝ) ^ 4 + h * (dyadicRadius j : ℝ) ^ d)) :
    let r := dyadicRadius j
    annulusEnergy U j ≤ (n : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2) * B *
      ((r : ℝ) ^ (6 - (d : ℝ)) + h * (r : ℝ) ^ (2 : ℕ)) := by
  intro r
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (dyadicRadius_pos j)
  refine (annulus_le_of_rows hd hCard (by positivity) hRows).trans_eq ?_
  have hDecay : (r : ℝ) ^ (2 - (d : ℝ)) * (r : ℝ) ^ (4 : ℕ) = (r : ℝ) ^ (6 - (d : ℝ)) := by
    rw [← Real.rpow_natCast (r : ℝ) 4, ← Real.rpow_add hr]
    congr 1
    norm_num
    ring
  have hGrow : (r : ℝ) ^ (2 - (d : ℝ)) * (r : ℝ) ^ d = (r : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast (r : ℝ) d, ← Real.rpow_add hr, sub_add_cancel, Real.rpow_two]
  change ((2 : ℝ) ^ ((d : ℝ) - 2) * (r : ℝ) ^ (2 - (d : ℝ))) * _ = _
  rw [← hDecay, ← hGrow]
  ring

private def geometricFactor (p : ℝ) : ℝ := (1 - (2 : ℝ) ^ p)⁻¹

private theorem geometricFactor_pos {p : ℝ} (hp : p < 0) : 0 < geometricFactor p :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hp))

private theorem dyadicRadius_rpow (j : ℕ) (p : ℝ) :
    (dyadicRadius j : ℝ) ^ p = ((2 : ℝ) ^ p) ^ (j + 1) := by
  rw [dyadicRadius, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num),
    mul_comm, Real.rpow_mul_natCast (by norm_num)]

private theorem sum_dyadic_negative {p X : ℝ} (hp : p < 0) (hX : 0 < X) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, X ≤ (dyadicRadius j : ℝ)) :
    (∑ j ∈ J, (dyadicRadius j : ℝ) ^ p) ≤ geometricFactor p * X ^ p := by
  by_cases hEmpty : J.Nonempty
  · let m := J.min' hEmpty
    have hm : m ∈ J := J.min'_mem hEmpty
    have hmj (j) (hj : j ∈ J) : m ≤ j := J.min'_le j hj
    let q := (2 : ℝ) ^ p
    have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
    have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hp
    have hInj : Set.InjOn (fun j => j - m) (J : Set ℕ) := by
      intro i hi j hj he
      have := hmj i hi
      have := hmj j hj
      dsimp only at he
      omega
    calc
      _ = ∑ j ∈ J, (dyadicRadius m : ℝ) ^ p * q ^ (j - m) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [dyadicRadius_rpow, dyadicRadius_rpow, ← pow_add]
        congr 1
        have := hmj j hj
        omega
      _ = (dyadicRadius m : ℝ) ^ p * ∑ k ∈ J.image (fun j => j - m), q ^ k := by
        rw [Finset.sum_image hInj, Finset.mul_sum]
      _ ≤ (dyadicRadius m : ℝ) ^ p * geometricFactor p := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [show geometricFactor p = ∑' k : ℕ, q ^ k from (tsum_geometric_of_lt_one hq hq₁).symm]
        exact (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ (fun k _ => pow_nonneg hq k)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hX (hJ m hm) hp.le)
          (geometricFactor_pos hp).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.sum_empty]
    exact mul_nonneg (geometricFactor_pos hp).le (Real.rpow_nonneg hX.le _)

private theorem sum_dyadic_squares {X : ℝ} (J : Finset ℕ)
    (hJ : ∀ j ∈ J, (dyadicRadius j : ℝ) ≤ X) :
    (∑ j ∈ J, (dyadicRadius j : ℝ) ^ (2 : ℕ)) ≤ 2 * X ^ 2 := by
  have hRange (m : ℕ) : (∑ j ∈ Finset.range m, (dyadicRadius j : ℝ) ^ (2 : ℕ)) ≤
      2 * ((2 : ℝ) ^ m) ^ 2 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      simp only [dyadicRadius, Nat.cast_pow, Nat.cast_ofNat] at ih
      simp only [Finset.sum_range_succ, dyadicRadius, Nat.cast_pow, Nat.cast_ofNat,
        pow_succ (2 : ℝ) m]
      nlinarith only [ih, sq_nonneg ((2 : ℝ) ^ m)]
  by_cases hEmpty : J.Nonempty
  · let m := J.max' hEmpty
    have hm : m ∈ J := J.max'_mem hEmpty
    have hSub : J ⊆ Finset.range (m + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (J.le_max' j hj))
    calc
      _ ≤ ∑ j ∈ Finset.range (m + 1), (dyadicRadius j : ℝ) ^ (2 : ℕ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ ≤ 2 * ((2 : ℝ) ^ (m + 1)) ^ 2 := hRange _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by simpa only [dyadicRadius, Nat.cast_pow, Nat.cast_ofNat] using hJ m hm) _) (by positivity)
  · simpa [Finset.not_nonempty_iff_eq_empty.mp hEmpty] using sq_nonneg X

/-- Sum the flagged scales, the density scales below the crossover, and the remaining scales. -/
private theorem energy_of_annulus_bounds (hd : 6 < d) {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    {F G ν : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G) (hν : (d : ℝ) + 2 < ν) :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (U : Finset (Site d)) (n M : ℕ), 1 ≤ n → U.card ≤ n →
      (∀ x ∈ U, ∀ y ∈ U, 2 * rad (y - x) ≤ M) →
      ∀ (h s T : ℝ), 0 < h → 1 ≤ s → 0 < T →
      (∀ j ∈ dyadicScales r₀ M, (dyadicRadius j : ℝ) < T →
        annulusEnergy U j ≤ (n : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2) *
          (F * (dyadicRadius j : ℝ) ^ (13 / 2 - (d : ℝ)) +
            ((3 : ℝ) ^ d) ^ 2 * (dyadicRadius j : ℝ) ^ ((d : ℝ) + 2 - ν))) →
      (∀ j ∈ dyadicScales r₀ M, ∀ x ∈ U, ((annulusSites U x j).card : ℝ) ≤
        G * s ^ 2 * ((dyadicRadius j : ℝ) ^ 4 + h * (dyadicRadius j : ℝ) ^ d)) →
      energy 2 U ≤ (n : ℝ) * (C₀ + C₁ * s ^ 2 * T ^ (6 - (d : ℝ)) +
        C₂ * s ^ 2 * (h * ((n : ℝ) / h) ^ (2 / (d : ℝ)))) := by
  let K := (2 : ℝ) ^ ((d : ℝ) - 2)
  let p₁ := 13 / 2 - (d : ℝ)
  let p₂ := (d : ℝ) + 2 - ν
  let p₃ := 6 - (d : ℝ)
  let p₄ := 2 - (d : ℝ)
  have hd₇ : (7 : ℝ) ≤ d := by exact_mod_cast (show 7 ≤ d by omega)
  have hd₀ : (0 : ℝ) < d := by linarith only [hd₇]
  have hp₁ : p₁ < 0 := by dsimp only [p₁]; linarith only [hd₇]
  have hp₂ : p₂ < 0 := sub_neg.mpr hν
  have hp₃ : p₃ < 0 := by dsimp only [p₃]; linarith only [hd₇]
  have hp₄ : p₄ < 0 := by dsimp only [p₄]; linarith only [hd₇]
  have hg₁ := geometricFactor_pos hp₁
  have hg₂ := geometricFactor_pos hp₂
  have hg₃ := geometricFactor_pos hp₃
  have hg₄ := geometricFactor_pos hp₄
  let Csmall := K * (F * geometricFactor p₁ + ((3 : ℝ) ^ d) ^ 2 * geometricFactor p₂)
  let C₀ := (3 * (r₀ : ℝ)) ^ d + Csmall
  let C₁ := K * G * geometricFactor p₃
  let C₂ := K * (2 * G + geometricFactor p₄)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hCsmall : 0 ≤ Csmall := by dsimp only [Csmall]; positivity
  refine ⟨C₀, C₁, C₂, by dsimp only [C₀]; positivity, by dsimp only [C₁]; positivity,
    by dsimp only [C₂]; positivity, ?_⟩
  intro U n M hn hCard hPair h s T hh hs hT hSmall hRows
  let J := dyadicScales r₀ M
  let small (j : ℕ) : Prop := (dyadicRadius j : ℝ) < T
  let X := ((n : ℝ) / h) ^ (1 / (d : ℝ))
  let below (j : ℕ) : Prop := (dyadicRadius j : ℝ) ≤ X
  let J₁ := J.filter small
  let J₂ := (J.filter fun j => ¬small j).filter below
  let J₃ := (J.filter fun j => ¬small j).filter fun j => ¬below j
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hX : 0 < X := by dsimp only [X]; positivity
  have hXpow : X ^ (d : ℝ) = (n : ℝ) / h := by
    dsimp only [X]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd₀.ne', Real.rpow_one]
  have hXp : X ^ (2 : ℕ) = ((n : ℝ) / h) ^ (2 / (d : ℝ)) := by
    dsimp only [X]
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  have hCross : (n : ℝ) * X ^ p₄ = h * X ^ (2 : ℕ) := by
    calc
      _ = (h * X ^ (d : ℝ)) * X ^ p₄ := by rw [hXpow, mul_div_cancel₀ _ hh.ne']
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hX]
        have : (d : ℝ) + p₄ = 2 := by dsimp only [p₄]; ring
        rw [this, Real.rpow_two]
  have hOne (j : ℕ) : (1 : ℝ) ≤ (dyadicRadius j : ℝ) := by exact_mod_cast dyadicRadius_pos j
  have hNear : (∑ j ∈ J₁, annulusEnergy U j) ≤ (n : ℝ) * Csmall := by
    have hP₁ := sum_dyadic_negative hp₁ zero_lt_one J₁ (fun j _ => hOne j)
    have hP₂ := sum_dyadic_negative hp₂ zero_lt_one J₁ (fun j _ => hOne j)
    rw [Real.one_rpow, mul_one] at hP₁ hP₂
    calc
      _ ≤ ∑ j ∈ J₁, (n : ℝ) * K *
          (F * (dyadicRadius j : ℝ) ^ p₁ + ((3 : ℝ) ^ d) ^ 2 * (dyadicRadius j : ℝ) ^ p₂) :=
        Finset.sum_le_sum fun j hj => hSmall j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hP₁ hF)
          (mul_le_mul_of_nonneg_left hP₂ (sq_nonneg _))) (by positivity)).trans_eq (by
            dsimp only [Csmall]; ring)
  have hMid : (∑ j ∈ J₂, annulusEnergy U j) ≤
      (n : ℝ) * (C₁ * s ^ 2 * T ^ p₃ + (K * (2 * G)) * s ^ 2 * (h * X ^ 2)) := by
    have hP₃ := sum_dyadic_negative hp₃ hT J₂
      (fun j hj => le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)
    have hSq := sum_dyadic_squares J₂ (fun j hj => (Finset.mem_filter.mp hj).2)
    calc
      _ ≤ ∑ j ∈ J₂, (n : ℝ) * K * (G * s ^ 2) *
          ((dyadicRadius j : ℝ) ^ p₃ + h * (dyadicRadius j : ℝ) ^ (2 : ℕ)) := by
        refine Finset.sum_le_sum fun j hj => annulus_le_of_density (by omega) hCard hh
          (by positivity) (hRows j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (add_le_add hP₃ (mul_le_mul_of_nonneg_left hSq hh.le))
          (by positivity)).trans_eq (by dsimp only [C₁]; ring)
  have hFar : (∑ j ∈ J₃, annulusEnergy U j) ≤
      (n : ℝ) * (K * geometricFactor p₄ * s ^ 2 * (h * X ^ 2)) := by
    have hP₄ := sum_dyadic_negative hp₄ hX J₃
      (fun j hj => (lt_of_not_ge (Finset.mem_filter.mp hj).2).le)
    calc
      _ ≤ ∑ j ∈ J₃, (n : ℝ) * K * (n : ℝ) * (dyadicRadius j : ℝ) ^ p₄ := by
        refine Finset.sum_le_sum fun j _ => (annulus_le_of_rows (by omega) hCard
          (Nat.cast_nonneg n) (fun x _ => Nat.cast_le.mpr
            ((Finset.card_le_card (Finset.filter_subset _ U)).trans hCard))).trans_eq ?_
        dsimp only [K, p₄]
        ring
      _ ≤ (n : ℝ) * K * (n : ℝ) * (geometricFactor p₄ * X ^ p₄) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hP₄ (by positivity)
      _ = (n : ℝ) * (K * geometricFactor p₄ * (h * X ^ 2)) := by rw [← hCross]; ring
      _ ≤ _ := by
        have hS : 1 ≤ s ^ (2 : ℕ) := one_le_pow₀ hs
        have h := le_mul_of_one_le_right (show 0 ≤ K * geometricFactor p₄ by positivity) hS
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) hn₀.le
  have hSplit : (∑ j ∈ J, annulusEnergy U j) =
      (∑ j ∈ J₁, annulusEnergy U j) + (∑ j ∈ J₂, annulusEnergy U j) +
        ∑ j ∈ J₃, annulusEnergy U j := by
    rw [add_assoc, show (∑ j ∈ J₂, annulusEnergy U j) + ∑ j ∈ J₃, annulusEnergy U j =
      ∑ j ∈ J.filter (fun j => ¬small j), annulusEnergy U j from
        Finset.sum_filter_add_sum_filter_not _ below _]
    exact (Finset.sum_filter_add_sum_filter_not J small _).symm
  calc
    _ ≤ (3 * (r₀ : ℝ)) ^ d * (U.card : ℝ) + ∑ j ∈ J, annulusEnergy U j :=
      energy_le_annuli (by omega) U hr₀ hPair
    _ = _ := by rw [hSplit]
    _ ≤ (3 * (r₀ : ℝ)) ^ d * (n : ℝ) +
        ((n : ℝ) * Csmall + (n : ℝ) * (C₁ * s ^ 2 * T ^ p₃ + K * (2 * G) * s ^ 2 * (h * X ^ 2)) +
          (n : ℝ) * (K * geometricFactor p₄ * s ^ 2 * (h * X ^ 2))) :=
      add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hCard) (by positivity))
        (add_le_add (add_le_add hNear hMid) hFar)
    _ = _ := by
      dsimp only [C₀, C₂, p₃]
      rw [← hXp]
      ring

private theorem crossover_power {d₀ a h₀ x : ℝ} (hd : 0 < d₀) (hh : 0 < h₀) (hx : 0 < x) :
    let h := h₀ * x ^ (-a)
    h * (x / h) ^ (2 / d₀) = h₀ ^ (1 - 2 / d₀) * x ^ ((2 - (d₀ - 2) * a) / d₀) := by
  intro h
  have hPos : 0 < h := by dsimp only [h]; positivity
  calc
    _ = (h / h ^ (2 / d₀)) * x ^ (2 / d₀) := by
      rw [Real.div_rpow hx.le hPos.le]
      ring
    _ = h ^ (1 - 2 / d₀) * x ^ (2 / d₀) := by rw [Real.rpow_sub hPos, Real.rpow_one]
    _ = _ := by
      dsimp only [h]
      rw [Real.mul_rpow hh.le (by positivity), ← Real.rpow_mul hx.le, mul_assoc, ← Real.rpow_add hx]
      congr 2
      field_simp
      ring

private theorem tendsto_nat_rpow_of_neg {p : ℝ} (hp : p < 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ p) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_neg] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp tendsto_natCast_atTop_atTop

private theorem log_sq_mul_rpow_tendsto_zero {p : ℝ} (hp : p < 0) :
    Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ)) ^ (2 : ℕ) * (n : ℝ) ^ p) atTop (𝓝 0) := by
  have hLog : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℕ) * x ^ p) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_rpow_atTop 2 (neg_pos.mpr hp)).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_two, div_eq_mul_inv, ← Real.rpow_neg hx, neg_neg]
  have hScale : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (r := (2 : ℝ)) zero_lt_two).2 tendsto_natCast_atTop_atTop
  have hScaled := (hLog.comp hScale).div_const ((2 : ℝ) ^ p)
  rw [zero_div] at hScaled
  refine hScaled.congr fun n => ?_
  change Real.log (2 * (n : ℝ)) ^ (2 : ℕ) * (2 * (n : ℝ)) ^ p / (2 : ℝ) ^ p = _
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), mul_left_comm,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos zero_lt_two p).ne']

private theorem flag_scale_conditions {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {h₀ a δ ξ c : ℝ} (hh₀ : 0 < h₀) (hξ : 0 < ξ) (hδξ : δ * ξ ≤ 1 / 2)
    (hSmall : (r : ℝ) < (n : ℝ) ^ δ)
    (hPower : h₀ * (n : ℝ) ^ (δ * (2 * (d : ℝ)) - a) ≤ (c / 8) ^ 2) :
    h₀ * (n : ℝ) ^ (-a) ≤ flagLevel d r c ∧ (r : ℝ) ^ ξ ≤ Real.sqrt n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  refine ⟨?_, ?_⟩
  · have hRpow : (r : ℝ) ^ (2 * d) ≤ (n : ℝ) ^ (δ * (2 * (d : ℝ))) := by
      rw [show 2 * (d : ℝ) = ((2 * d : ℕ) : ℝ) by push_cast; rfl, Real.rpow_mul_natCast hn₀.le]
      exact pow_le_pow_left₀ hr₀.le hSmall.le _
    apply le_of_mul_le_mul_right _ (show 0 < (r : ℝ) ^ (2 * d) by positivity)
    calc
      _ ≤ (h₀ * (n : ℝ) ^ (-a)) * (n : ℝ) ^ (δ * (2 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hRpow (by positivity)
      _ = h₀ * (n : ℝ) ^ (δ * (2 * (d : ℝ)) - a) := by
        rw [mul_assoc, ← Real.rpow_add hn₀, add_comm (-a), sub_eq_add_neg]
      _ ≤ _ := hPower
      _ = _ := (flagLevel_mul_pow hr c).symm
  · calc
      _ ≤ ((n : ℝ) ^ δ) ^ ξ := Real.rpow_le_rpow hr₀.le hSmall.le hξ.le
      _ = (n : ℝ) ^ (δ * ξ) := (Real.rpow_mul hn₀.le _ _).symm
      _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hn₁ hδξ

/-- Lemma 21, using Lemma 20 for the small scales. The local window comes from
Lemmas 17 and 18, and the volume moment is taken at the specified cutoff. -/
theorem prefixEnergy_of_inputs (inputs : paperLemPercolationInputs)
    (flaggedCubes : paperLemFlaggedCubes) : paperLemPrefixEnergy := by
  intro d R mf armMax c_cube absorbCoeff cut _ _ _ _ t ht hVolume a ha hat
  obtain ⟨η, hη, _, c, hc, _, A, hA, hDensity⟩ :=
    targetDensity_proved inputs (localTests_proved inputs) d R mf cut.b_max cut.b_max_bounds
  let h₀ := cut.h_0
  have hh₀ : 0 < h₀ := cut.ordered.1.trans_le cut.ordered.2.1
  have hd := mf.dim_gt_six
  have hd₆ : (6 : ℝ) < d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith only [hd₆]
  let ν := (d : ℝ) + 4
  let ξ := ν + (d : ℝ) * ((d : ℝ) - 1) + 4
  have hν : (d : ℝ) + 3 < ν := by dsimp only [ν]; linarith
  have hξ : ν + (d : ℝ) * ((d : ℝ) - 1) + 3 < ξ := by dsimp only [ξ]; linarith
  have hξ₀ : 0 < ξ := by
    dsimp only [ξ, ν]
    nlinarith only [hd₆, mul_nonneg hd₀.le (show 0 ≤ (d : ℝ) - 1 by linarith only [hd₆])]
  let δ := min (a / (4 * (d : ℝ))) (1 / (4 * ξ))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδa : δ * (2 * (d : ℝ)) - a < 0 := by
    have h := (le_div_iff₀ (show 0 < 4 * (d : ℝ) by positivity)).mp
      (show δ ≤ a / (4 * (d : ℝ)) from min_le_left _ _)
    linarith only [h, ha]
  have hδξ : δ * ξ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 4 * ξ by positivity)).mp
      (show δ ≤ 1 / (4 * ξ) from min_le_right _ _)
    linarith only [h]
  obtain ⟨rFlag, hrFlag, κ, hκ, hFlag⟩ :=
    flag_failure_probability (c := c) (A := A) flaggedCubes mf ν ξ hν hξ
  have hFlagLevelEventually : ∀ᶠ r : ℕ in atTop,
      (c / 8) ^ 2 * (r : ℝ) ^ (-(2 * (d : ℝ))) < η := by
    have hPow := tendsto_nat_rpow_of_neg (neg_neg_of_pos (show 0 < 2 * (d : ℝ) by positivity))
    have h := hPow.const_mul ((c / 8) ^ (2 : ℕ))
    rw [mul_zero] at h
    exact h.eventually_lt_const hη
  obtain ⟨rLevel, hrLevel⟩ := eventually_atTop.mp hFlagLevelEventually
  let r₀ := max rFlag rLevel
  have hr₀ : 1 ≤ r₀ := hrFlag.trans (le_max_left _ _)
  have hFlagAt (r n : ℕ) (hr : r₀ ≤ r) (hScale : (r : ℝ) ^ ξ ≤ Real.sqrt n)
      (o : Site d) (D : Finset (Site d)) :
      (weakExitLaw R D).real (flagFailure R (cubeFlag R D r c A) r n ν o) ≤
        Real.exp (-(κ * Real.sqrt n)) := by
    have hr₁ := hr₀.trans hr
    have hb := flagLevel_pos (d := d) hr₁ hc
    have hbη : flagLevel d r c ≤ η := by
      rw [flagLevel_eq hr₁]
      exact (hrLevel r ((le_max_right _ _).trans hr)).le
    have hRadius := flagLevel_radius (d := d) hr₁ hc
    apply hFlag r n ((le_max_left _ _).trans hr) hScale o D
    intro i
    have hTest := (hDensity (flagLevel d r c) ((r : ℝ) ^ (1 / 4 : ℝ)) hb hbη
      (Real.one_le_rpow (by exact_mod_cast hr₁) (by norm_num)) (2 * r) (by omega)
      (by rw [hRadius]; exact flag_box_radius hr₁ (by omega)) D (gridOrigin r i)).1
    simpa only [cubeFlag, flagThreshold, hRadius] using hTest
  let B := (16 / c) ^ (2 : ℕ)
  let F := A * (16 + (c / 8) ^ 2 * (2 : ℝ) ^ d)
  let G := A * (1 + (5 : ℝ) ^ d * (B + 1))
  obtain ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, hEnergy⟩ := energy_of_annulus_bounds hd hr₀
    (F := F) (G := G) (ν := ν) (show 0 ≤ F by dsimp only [F]; positivity)
    (show 0 ≤ G by dsimp only [G, B]; positivity) (by linarith only [hν])
  let C := C₀ + 1
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hC₀]
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro H hH
  obtain ⟨Ksize, hKsize, hSize⟩ := postContact_size_tail (H := H) hh₀ ht hVolume ha hat
  obtain ⟨Kexp, hKexp, hExp⟩ :=
    stretchedExp_le_rpow (p := H + 1) hκ (show 0 < (1 / 2 : ℝ) by norm_num)
  let W := 4 * (R + 1)
  let p := 2 * d + 1
  let Kdensity := (2 * (9 : ℝ) ^ d * A) * (W : ℝ) ^ p
  let Kflag := ((W : ℝ) + 1) * Kexp
  let L := 1 / Real.log 2 + (p : ℝ) + H
  have hL : 0 < L := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    dsimp only [L]
    positivity
  have hLevels : ∀ᶠ n : ℕ in atTop, h₀ * (n : ℝ) ^ (-a) ≤ min η ((c / 16) ^ 2) := by
    have h := (tendsto_nat_rpow_of_neg (neg_neg_of_pos ha)).const_mul h₀
    rw [mul_zero] at h
    exact (h.eventually_lt_const (lt_min hη (by positivity))).mono fun _ hn => hn.le
  have hPowers : ∀ᶠ n : ℕ in atTop, h₀ * (n : ℝ) ^ (δ * (2 * (d : ℝ)) - a) ≤
      (c / 8) ^ 2 := by
    have h := (tendsto_nat_rpow_of_neg hδa).const_mul h₀
    rw [mul_zero] at h
    exact (h.eventually_lt_const (show 0 < (c / 8) ^ (2 : ℕ) by positivity)).mono fun _ hn => hn.le
  have hAbsorb : ∀ᶠ n : ℕ in atTop,
      (C₁ * L ^ 2) * (Real.log (2 * (n : ℝ)) ^ 2 * (n : ℝ) ^ (δ * (6 - (d : ℝ)))) ≤ 1 := by
    have hDecay := log_sq_mul_rpow_tendsto_zero (mul_neg_of_pos_of_neg hδ (sub_neg.mpr hd₆))
    have h := hDecay.const_mul (C₁ * L ^ 2)
    rw [mul_zero] at h
    exact (h.eventually_lt_const zero_lt_one).mono fun _ hn => hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hLevels.and (hPowers.and hAbsorb))
  let C_H := max (Ksize + Kdensity + Kflag)
    (max ((N : ℝ) ^ H) (C₂ * L ^ 2 * h₀ ^ (1 - 2 / (d : ℝ))))
  have hTailC : Ksize + Kdensity + Kflag ≤ C_H := le_max_left _ _
  have hFiniteC : (N : ℝ) ^ H ≤ C_H := (le_max_left _ _).trans (le_max_right _ _)
  have hEnergyC : C₂ * L ^ 2 * h₀ ^ (1 - 2 / (d : ℝ)) ≤ C_H :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hCH : 0 < C_H := (show 0 < Ksize + Kdensity + Kflag by
    dsimp only [Kdensity, Kflag]; positivity).trans_le hTailC
  refine ⟨C_H, hCH, ?_⟩
  intro D o n hn
  let μ := weakExitLaw R D
  let h := h₀ * (n : ℝ) ^ (-a)
  let χ := (2 - ((d : ℝ) - 2) * a) / (d : ℝ)
  let failure : Set (WeakExitWgt R D) := {ω | weakPrefixRetained ω o n ∧
    let U := postContactSites ω o n h
    ((U.card : ℝ) < (n : ℝ) / 2 ∨
      C * (n : ℝ) * (1 + C_H * Real.log (2 * (n : ℝ)) ^ 2 * (n : ℝ) ^ χ) < energy 2 U)}
  change μ.real failure ≤ C_H * (n : ℝ) ^ (-H)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hnN : N ≤ n
  · obtain ⟨hhWindow, hhPower, hnAbsorb⟩ := hN n hnN
    have hh : 0 < h := by dsimp only [h]; positivity
    have hhη : h ≤ η := hhWindow.trans (min_le_left _ _)
    let m := ⌊(c / 8) / Real.sqrt h⌋₊
    have hRoot : Real.sqrt h ≤ c / 16 := by
      have hLe := Real.sqrt_le_sqrt (hhWindow.trans (min_le_right η ((c / 16) ^ 2)))
      rwa [Real.sqrt_sq (by positivity)] at hLe
    have hmLarge : 2 ≤ (c / 8) / Real.sqrt h :=
      (le_div_iff₀ (Real.sqrt_pos.2 hh)).mpr (by linarith only [hRoot])
    obtain ⟨hm, hmRadius, hmPower⟩ := localCover_radius (by omega : 6 ≤ d) hc hh hmLarge
    let M := W * n
    have hM : 1 ≤ M := by change 0 < (4 * (R + 1)) * n; positivity
    let s := 1 + ((p : ℝ) + H) * Real.log (2 * (n : ℝ))
    obtain ⟨hs, hsL, hsTail⟩ := log_scale hH p hn
    let Esize : Set (WeakExitWgt R D) := {ω | (n : ℝ) / 2 ≤ (X_b ω o h : ℝ)}
    let Edensity := densityFailure R D o.val M m h s A
    let J := (dyadicScales r₀ M).filter fun j => (dyadicRadius j : ℝ) < (n : ℝ) ^ δ
    let E (j : ℕ) := flagFailure R (cubeFlag R D (dyadicRadius j) c A) (dyadicRadius j) n ν o.val
    let Eflags := ⋃ j ∈ J, E j
    have hDensityTail : μ.real Edensity ≤ Kdensity * (n : ℝ) ^ (-H) := by
      have hLocal (x : Site d) (r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
          μ.real {ω | A * (s ^ 2 * (r : ℝ) ^ 4 + h * (r : ℝ) ^ d) <
            ((sitesInBox (C_b ω h) x r).card : ℝ)} ≤ A * (r : ℝ) ^ d * Real.exp (-s) := by
        simpa only [card_sitesInBox] using
          (hDensity h s hh hhη hs r hr ((Nat.mul_le_mul_left 4 hrm).trans hmRadius) D x).2
      calc
        _ ≤ (2 * (9 : ℝ) ^ d * A) * (M : ℝ) ^ p * Real.exp (-s) :=
          density_failure_probability o.val hM hA hLocal
        _ = Kdensity * ((n : ℝ) ^ p * Real.exp (-s)) := by
          simp only [Kdensity, M, Nat.cast_mul, mul_pow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsTail (by dsimp only [Kdensity]; positivity)
    have hFlagsTail : μ.real Eflags ≤ Kflag * (n : ℝ) ^ (-H) := by
      have hJ : J ⊆ Finset.range (M + 1) := fun j hj =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      have hJCard : (J.card : ℝ) ≤ ((W : ℝ) + 1) * (n : ℝ) := by
        have hCard := Finset.card_le_card hJ
        rw [Finset.card_range] at hCard
        have hCast : (J.card : ℝ) ≤ (W : ℝ) * (n : ℝ) + 1 := by
          exact_mod_cast hCard
        linarith only [hCast, hn₁]
      have hAt (j : ℕ) (hj : j ∈ J) : μ.real (E j) ≤ Kexp * (n : ℝ) ^ (-(H + 1)) := by
        obtain ⟨hjScale, hjSmall⟩ := Finset.mem_filter.mp hj
        have hjr := (Finset.mem_filter.mp hjScale).2.1
        have hConditions := flag_scale_conditions (d := d) hn (hr₀.trans hjr) hh₀ hξ₀ hδξ
          hjSmall hhPower
        exact (hFlagAt _ _ hjr hConditions.2 o.val D).trans (by
          simpa only [Real.sqrt_eq_rpow] using hExp n hn₁)
      calc
        _ ≤ ∑ j ∈ J, μ.real (E j) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _j ∈ J, Kexp * (n : ℝ) ^ (-(H + 1)) := Finset.sum_le_sum hAt
        _ ≤ (((W : ℝ) + 1) * (n : ℝ)) * (Kexp * (n : ℝ) ^ (-(H + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hJCard (by positivity)
        _ = _ := by
          dsimp only [Kflag]
          have hRpow : (n : ℝ) * (n : ℝ) ^ (-(H + 1)) = (n : ℝ) ^ (-H) := by
            calc
              _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(H + 1)) := by rw [Real.rpow_one]
              _ = _ := by rw [← Real.rpow_add hn₀]; congr 1; ring
          calc
            _ = ((W : ℝ) + 1) * Kexp * ((n : ℝ) * (n : ℝ) ^ (-(H + 1))) := by ring
            _ = _ := by rw [hRpow]
    have hGoodEnergy (ω : WeakExitWgt R D) (hRetained : weakPrefixRetained ω o n)
        (hGoodD : ω ∉ Edensity) (hGoodF : ω ∉ Eflags) :
        energy 2 (postContactSites ω o n h) ≤
          C * (n : ℝ) * (1 + C_H * Real.log (2 * (n : ℝ)) ^ 2 * (n : ℝ) ^ χ) := by
      let V := weakPrefixSites ω o n
      let U := postContactSites ω o n h
      have hUV : U ⊆ V := Finset.filter_subset _ _
      have hVCard : V.card = n := weakPrefixSites_card hn hRetained
      have hUC : (U : Set (Site d)) ⊆ C_b ω h := fun _ hz => (Finset.mem_filter.mp hz).2
      have hRadius (z : Site d) (hz : z ∈ U) : rad (z - o.val) ≤ R * n :=
        (visited_radius_le ω o (n - 1) (hUV hz)).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have hPair (x : Site d) (hx : x ∈ U) (y : Site d) (hy : y ∈ U) : 2 * rad (y - x) ≤ M := by
        have hDist := rad_triangle_nat y o.val x
        rw [rad_sub_rev o.val x] at hDist
        have hM' : M = 4 * (R * n) + 4 * n := by dsimp only [M, W]; ring
        rw [hM']
        have := hRadius x hx
        have := hRadius y hy
        omega
      have hSmall (j : ℕ) (hj : j ∈ dyadicScales r₀ M) (hjSmall : (dyadicRadius j : ℝ) < (n : ℝ) ^ δ) :
          annulusEnergy U j ≤ (n : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2) *
            (F * (dyadicRadius j : ℝ) ^ (13 / 2 - (d : ℝ)) +
              ((3 : ℝ) ^ d) ^ 2 * (dyadicRadius j : ℝ) ^ ((d : ℝ) + 2 - ν)) := by
        have hjr := (Finset.mem_filter.mp hj).2.1
        have hConditions := flag_scale_conditions (d := d) hn (hr₀.trans hjr) hh₀ hξ₀ hδξ
          hjSmall hhPower
        have hNot : ω ∉ E j := fun h => hGoodF (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr
          ⟨hj, hjSmall⟩, h⟩)
        have hConn := visited_connected ω o (n - 1)
        exact annulus_le_of_flags hd hA hUV hVCard hUC hConditions.1 (le_of_not_gt fun h =>
          hNot ⟨V, hVCard, hConn.1, hConn.2, h⟩)
      have hRows (j : ℕ) (hj : j ∈ dyadicScales r₀ M) (x : Site d) (hx : x ∈ U) :
          ((annulusSites U x j).card : ℝ) ≤
            G * s ^ 2 * ((dyadicRadius j : ℝ) ^ 4 + h * (dyadicRadius j : ℝ) ^ d) := by
        have hrM := (Finset.mem_filter.mp hj).2.2
        have hxM : x ∈ box o.val M := (hRadius x hx).trans (by
          have hM' : M = 4 * (R * n) + 4 * n := by dsimp only [M, W]; ring
          omega)
        refine (Nat.cast_le.mpr (Finset.card_le_card (show annulusSites U x j ⊆
          sitesInBox (C_b ω h) x (dyadicRadius j) from fun z hz => mem_sitesInBox.mpr
            ⟨hUC (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.2⟩))).trans ?_
        exact density_of_not_failure hh hs hA (by dsimp only [B]; positivity) hm hmPower hxM
          (dyadicRadius_pos j) hrM hGoodD
      have hTotal := hEnergy U n M hn ((Finset.card_le_card hUV).trans_eq hVCard) hPair
        h s ((n : ℝ) ^ δ) hh hs (by positivity) hSmall hRows
      have hSq : s ^ (2 : ℕ) ≤ (L * Real.log (2 * (n : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (zero_le_one.trans hs) hsL _
      have hAbs : C₁ * s ^ 2 * ((n : ℝ) ^ δ) ^ (6 - (d : ℝ)) ≤ 1 := by
        rw [← Real.rpow_mul hn₀.le]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hC₁) (by positivity)).trans ?_
        convert hnAbsorb using 1
        ring
      have hScale : h * ((n : ℝ) / h) ^ (2 / (d : ℝ)) =
          h₀ ^ (1 - 2 / (d : ℝ)) * (n : ℝ) ^ χ := crossover_power hd₀ hh₀ hn₀
      have hCorrection : C₂ * s ^ 2 * (h * ((n : ℝ) / h) ^ (2 / (d : ℝ))) ≤
          C_H * Real.log (2 * (n : ℝ)) ^ 2 * (n : ℝ) ^ χ := by
        rw [hScale]
        calc
          _ ≤ C₂ * (L * Real.log (2 * (n : ℝ))) ^ 2 *
              (h₀ ^ (1 - 2 / (d : ℝ)) * (n : ℝ) ^ χ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hC₂) (by positivity)
          _ = (C₂ * L ^ 2 * h₀ ^ (1 - 2 / (d : ℝ))) * Real.log (2 * (n : ℝ)) ^ 2 *
              (n : ℝ) ^ χ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEnergyC (sq_nonneg _))
            (by positivity)
      refine hTotal.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hAbs C₀)
        hCorrection) hn₀.le) |>.trans ?_
      calc
        _ = C * (n : ℝ) + (n : ℝ) * (C_H * Real.log (2 * (n : ℝ)) ^ 2 * (n : ℝ) ^ χ) := by
          dsimp only [C]; ring
        _ ≤ C * (n : ℝ) + (C * (n : ℝ)) *
            (C_H * Real.log (2 * (n : ℝ)) ^ 2 * (n : ℝ) ^ χ) :=
          add_le_add_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hn₀.le hC) (by positivity)) _
        _ = _ := by ring
    have hSub : failure ⊆ Esize ∪ (Edensity ∪ Eflags) := by
      intro ω hω
      obtain ⟨hRet, hBad⟩ := hω
      rcases hBad with hSmall | hLarge
      · have hCard := postContact_card_le (h := h) hn hRet
        have hCast : (n : ℝ) ≤ ((postContactSites ω o n h).card : ℝ) + (X_b ω o h : ℝ) := by
          exact_mod_cast hCard
        exact Or.inl (show (n : ℝ) / 2 ≤ (X_b ω o h : ℝ) by linarith only [hCast, hSmall])
      · by_cases hD : ω ∈ Edensity
        · exact Or.inr (Or.inl hD)
        · by_cases hF : ω ∈ Eflags
          · exact Or.inr (Or.inr hF)
          · exact (hLarge.not_ge (hGoodEnergy ω hRet hD hF)).elim
    calc
      _ ≤ μ.real (Esize ∪ (Edensity ∪ Eflags)) := measureReal_mono hSub
      _ ≤ μ.real Esize + (μ.real Edensity + μ.real Eflags) :=
        (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
      _ ≤ Ksize * (n : ℝ) ^ (-H) + (Kdensity * (n : ℝ) ^ (-H) + Kflag * (n : ℝ) ^ (-H)) :=
        add_le_add (hSize D o n hn) (add_le_add hDensityTail hFlagsTail)
      _ ≤ _ := by
        rw [← add_mul, ← add_mul, ← add_assoc]
        exact mul_le_mul_of_nonneg_right hTailC (by positivity)
  · have hSmall : (n : ℝ) ≤ N := Nat.cast_le.mpr (le_of_not_ge hnN)
    refine measureReal_le_one.trans ?_
    calc
      1 = (n : ℝ) ^ H * (n : ℝ) ^ (-H) := by
        rw [← Real.rpow_add hn₀, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow hn₀.le hSmall hH.le).trans hFiniteC)
        (by positivity)

end MSF.Highdim
