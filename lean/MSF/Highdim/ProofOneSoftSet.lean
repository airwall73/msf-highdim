import MSF.Highdim.ProofTwoSoftSets

/-! Result 31 of the manuscript, the marked contact bound at a prescribed site. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site box rad)
open scoped BigOperators Classical ENNReal

open private exteriorCriticalCluster softSetBounds markedContactWeight
  from MSF.Highdim.StatementsB
open private spreadLaw_probability from MSF.Highdim.ProofForestLower
open private rad_triangle from MSF.Highdim.ProofDyadicDensity
open private rad_sub_rev from MSF.Highdim.ProofExploration
open private kernel_sub_comm from MSF.Highdim.ProofPropUpper
open private shellCount from MSF.Highdim.Vocabulary
open private witnessEvent apart witness_apart certified connectionEvent connectionProb
  measurable_connectionEvent simpleConnection segment_certified segment_open segment_disjoint
  connection_bk connection_symm ports mem_ports throughSite kernel_nonnegative bulk_bounds
  capacityCoefficient potential_weights box_distance separationFactor kernel_far full_symm
  bulkPotential bulkPotential_bound junctionKernel junction_summable triplet_bound
  countingPotential countingPotential_nonnegative portPotential portPotential_nonnegative
  rangeFactor rangeFactor_pos portPotential_bound energyPower energy_four_le kernel_product_sum
  countingPotential_square farFactor countingPotential_far clusterCount clusterCount_eq countAt
  countAt_eq_sum measurable_countAt card_mul_markPerContact markPerContact_lower markPerContact
  scaled_loss_small from MSF.Highdim.ProofTwoSoftSets

attribute [local instance] spreadLaw_probability

variable {d R : ℕ}

private def throughExit (R : ℕ) (W : Set (Site d)) (u x : Site d) (e : Site d × Site d) :
    Set (SpreadWgt d R) :=
  witnessEvent (apart (certified univ u e.1) (certified W e.2 x))

/-- A simple path either visits an early site or makes its final exit from a late site
(2210–2218). The two BK witnesses omit the crossing bond. -/
private theorem oneConnection_cover {U G : Finset (Site d)} {u x : Site d}
    (hu : u ∈ U) (hx : x ∉ U) {ω : SpreadWgt d R}
    (hω : ω ∈ connectionEvent univ u x) :
    (∃ a ∈ U \ G, ω ∈ throughSite R u a x) ∨
      ∃ e ∈ ports R G (U : Set (Site d))ᶜ, ω ∈ throughExit R (U : Set (Site d))ᶜ u x e := by
  obtain ⟨p, hp, _⟩ := simpleConnection hω
  let z := p.getVert
  have hz₀ : z 0 = u := p.getVert_zero
  have hzL : z p.length = x := p.getVert_length
  by_cases hA : ∃ j ≤ p.length, z j ∈ U \ G
  · obtain ⟨j, hj, hjA⟩ := hA
    refine Or.inl ⟨z j, hjA, ?_⟩
    have h₁ := segment_certified p (Nat.zero_le j) hj (D := univ) (fun _ _ _ => mem_univ _)
    have h₂ := segment_certified p hj le_rfl (D := univ) (fun _ _ _ => mem_univ _)
    rw [← hz₀, ← hzL]
    exact witness_apart (segment_open p 0 j) (segment_open p j p.length)
      (segment_disjoint hp le_rfl) h₁ h₂
  · let visits := (Finset.range (p.length + 1)).filter fun j => z j ∈ U
    have hVisit : visits.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, hz₀ ▸ hu⟩⟩
    let j := visits.max' hVisit
    obtain ⟨hjRange, hjU⟩ := Finset.mem_filter.mp (visits.max'_mem hVisit)
    have hjL : j ≤ p.length := by have := Finset.mem_range.mp hjRange; omega
    have hjLt : j < p.length := lt_of_le_of_ne hjL (fun h => hx (hzL ▸ h ▸ hjU))
    have hW (i : ℕ) (hi : j + 1 ≤ i) (hiL : i ≤ p.length) : z i ∈ (U : Set (Site d))ᶜ := by
      intro hiU
      have := visits.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hiU⟩)
      omega
    have hjG : z j ∈ G := by
      by_contra h
      exact hA ⟨j, hjL, Finset.mem_sdiff.mpr ⟨hjU, h⟩⟩
    refine Or.inr ⟨(z j, z (j + 1)), mem_ports.mpr
      ⟨hjG, hW _ le_rfl (by omega), (p.adj_getVert_succ hjLt).2.2.1⟩, ?_⟩
    have h₁ := segment_certified p (Nat.zero_le j) hjL (D := univ) (fun _ _ _ => mem_univ _)
    have h₂ := segment_certified p (by omega : j + 1 ≤ p.length) le_rfl hW
    rw [← hz₀, ← hzL]
    exact witness_apart (segment_open p 0 j) (segment_open p (j + 1) p.length)
      (segment_disjoint hp (by omega)) h₁ h₂

private theorem oneConnection_cost {U G : Finset (Site d)} {u x : Site d}
    (hu : u ∈ U) (hx : x ∉ U) :
    let W := (U : Set (Site d))ᶜ
    connectionProb R univ u x ≤
      (∑ a ∈ U \ G, connectionProb R univ u a * connectionProb R univ a x) +
      ∑ e ∈ ports R G W, connectionProb R univ u e.1 * connectionProb R W x e.2 := by
  let W := (U : Set (Site d))ᶜ
  let A := ⋃ a ∈ U \ G, throughSite R u a x
  let B := ⋃ e ∈ ports R G W, throughExit R W u x e
  have hSub : connectionEvent univ u x ⊆ A ∪ B := by
    intro ω hω
    rcases oneConnection_cover (G := G) hu hx hω with ⟨a, ha, h⟩ | ⟨e, he, h⟩
    · exact Or.inl (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, h⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he, h⟩⟩)
  refine ((measureReal_mono hSub).trans (measureReal_union_le A B)).trans (add_le_add ?_ ?_)
  · exact (measureReal_biUnion_finset_le (U \ G) _).trans
      (Finset.sum_le_sum fun a _ => connection_bk univ univ u a a x)
  · refine (measureReal_biUnion_finset_le (ports R G W) _).trans (Finset.sum_le_sum fun e _ => ?_)
    have he : connectionEvent (R := R) W x e.2 = connectionEvent W e.2 x :=
      Set.ext fun _ => ⟨connection_symm, connection_symm⟩
    exact (connection_bk (R := R) univ W u e.1 e.2 x).trans_eq
      (congrArg (fun E => connectionProb R univ u e.1 * (spreadLaw d R).real E) he.symm)

private abbrev contactMass (R : ℕ) (W : Set (Site d)) (G : Finset (Site d)) (x : Site d) :
    ℝ :=
  ∑ e ∈ ports R G W, connectionProb R W x e.2

private theorem rad_le_of_mem_centered_box {r : ℝ} (hr : 0 ≤ r) {u : Site d}
    (hu : u ∈ box 0 ⌊r / 10⌋₊) : (rad u : ℝ) ≤ r / 10 := by
  have h : rad (u - 0) ≤ ⌊r / 10⌋₊ := hu
  rw [sub_zero] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

/-- Capacity weights give the first moment lower bound (2206–2219). -/
private theorem firstContactMoment (mf : MeanField d R) {L : ℝ} (hL : 1 ≤ L) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {x : Site d} {U G : Finset (Site d)} {η m : ℝ}, η ≤ η₀ → 0 < m →
        let r := (rad x : ℝ)
        1 ≤ r → (U : Set (Site d)) ⊆ box 0 ⌊r / 10⌋₊ → softSetBounds G U L η m →
        c₀ * m * r ^ (2 - (d : ℝ)) ≤ contactMass R (U : Set (Site d))ᶜ G x := by
  obtain ⟨c, C, hc, hC, hLow, hHigh⟩ := bulk_bounds mf
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by have := mf.dim_gt_six; omega)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let a := capacityCoefficient d L
  let lower := c * (3 : ℝ) ^ (2 - (d : ℝ)) * a
  let loss := C ^ 2 * separationFactor d
  have ha : 0 < a := by unfold a capacityCoefficient; positivity
  have hlower : 0 < lower := by dsimp [lower]; positivity
  have hloss : 0 < loss := by unfold loss separationFactor; positivity
  refine ⟨min (1 / 4) (lower / (2 * loss)), lt_min (by norm_num) (by positivity),
    lower / (2 * C), by positivity, ?_⟩
  intro x U G η m hη hm r hr hU hG
  have hrpos := zero_lt_one.trans_le hr
  have hx : x ∉ U := by
    intro hx
    have h : r ≤ r / 10 := rad_le_of_mem_centered_box hrpos.le (hU hx)
    linarith only [h, hr]
  have hxBox : x ∈ box x ⌊r / 10⌋₊ := by simp [box, rad]
  have hCenters : (rad ((0 : Site d) - x) : ℝ) = r := by rw [rad_sub_rev, sub_zero]
  have hSep (u : Site d) (hu : u ∈ U) := box_distance hr hCenters (hU hu) hxBox
  let A := U \ G
  let W := (U : Set (Site d))ᶜ
  let E := ports R G W
  let scale := r ^ (2 - (d : ℝ))
  have hs : 0 < scale := Real.rpow_pos_of_pos hrpos _
  obtain ⟨T, hTG, μ, hμ, hμP, hμLo, _⟩ :=
    potential_weights mf hL (hη.trans (min_le_left ..)) hm hG
  have hTU := hTG.trans hG.1
  let P := bulkPotential R μ
  have hP (z : Site d) : P z ≤ C := by
    simpa only [mul_one] using bulkPotential_bound hμ hHigh hC.le z (hμP z)
  have hFull : lower * m * scale ≤ P x := by
    let lowPoint := c * (3 : ℝ) ^ (2 - (d : ℝ)) * scale
    have hPoint (u : T) : lowPoint ≤ connectionProb R univ x u.val := by
      have hle := (hSep u.val (hTU u.property)).2
      rw [rad_sub_rev u.val x] at hle
      have hpow : (3 * r) ^ (2 - (d : ℝ)) ≤ k 2 (x - u.val) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (sub_nonpos.mpr hd)
      rw [Real.mul_rpow (by norm_num) hrpos.le] at hpow
      simpa only [lowPoint, scale, mul_assoc] using
        (mul_le_mul_of_nonneg_left hpow hc.le).trans (hLow _ _)
    calc
      _ = (a * m) * lowPoint := by dsimp [lower, lowPoint]; ring
      _ ≤ (∑ u : T, μ u) * lowPoint := mul_le_mul_of_nonneg_right hμLo (by positivity)
      _ = ∑ u : T, μ u * lowPoint := Finset.sum_mul ..
      _ ≤ P x := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hPoint u) (hμ u)
  have hBound : P x ≤ (∑ z ∈ A, P z * connectionProb R univ z x) +
      ∑ e ∈ E, P e.1 * connectionProb R W x e.2 := by
    have hCost (u : T) : connectionProb R univ x u.val ≤
        (∑ z ∈ A, connectionProb R univ z u.val * connectionProb R univ z x) +
        ∑ e ∈ E, connectionProb R univ e.1 u.val * connectionProb R W x e.2 := by
      simpa only [full_symm R u.val] using
        (oneConnection_cost (R := R) (G := G) (hTU u.property) hx)
    calc
      _ ≤ ∑ u : T, μ u * ((∑ z ∈ A, connectionProb R univ z u.val * connectionProb R univ z x) +
          ∑ e ∈ E, connectionProb R univ e.1 u.val * connectionProb R W x e.2) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hCost u) (hμ u)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm (t := A), Finset.sum_comm (t := E)]
        simp only [← Finset.sum_mul]
        rfl
  have hBad : (∑ z ∈ A, P z * connectionProb R univ z x) ≤ (lower / 2) * m * scale := by
    calc
      _ ≤ ∑ _z ∈ A, loss * scale := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hFar := (hHigh z x).trans (mul_le_mul_of_nonneg_left
          (kernel_far hd hrpos (hSep z (Finset.mem_sdiff.mp hz).1).1) hC.le)
        calc
          _ ≤ C * (C * (separationFactor d * scale)) :=
            mul_le_mul (hP z) hFar measureReal_nonneg hC.le
          _ = _ := by dsimp [loss]; ring
      _ = (A.card : ℝ) * (loss * scale) := by simp
      _ ≤ (η * m) * (loss * scale) := mul_le_mul_of_nonneg_right hG.2.2.2.1 (by positivity)
      _ = (η * loss) * (m * scale) := by ring
      _ ≤ _ := by
        have hstep := (le_div_iff₀ (by positivity : 0 < 2 * loss)).mp (hη.trans (min_le_right ..))
        have hsmall : η * loss ≤ lower / 2 := by linarith only [hstep]
        exact (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ m * scale)).trans_eq
          (by ring)
  have hPorts : (∑ e ∈ E, P e.1 * connectionProb R W x e.2) ≤ C * contactMass R W G x := by
    change _ ≤ C * (∑ e ∈ E, connectionProb R W x e.2)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hP e.1) measureReal_nonneg
  have hMain := hFull.trans (hBound.trans (add_le_add hBad hPorts))
  change (lower / (2 * C)) * m * scale ≤ contactMass R W G x
  rw [show (lower / (2 * C)) * m * scale = (lower / 2 * m * scale) / C by ring]
  exact (div_le_iff₀ hC).mpr (by linarith only [hMain])

private abbrev contactSecondMass (R : ℕ) (W : Set (Site d)) (G : Finset (Site d))
    (x : Site d) : ℝ :=
  ∑ e ∈ ports R G W, ∑ f ∈ ports R G W,
    (spreadLaw d R).real (connectionEvent W x e.2 ∩ connectionEvent W x f.2)

/-- Sum the three-point tree bound over both incident bonds (2219–2222). -/
private theorem contactSecondMass_diagram (mf : MeanField d R) : ∃ K : ℝ, 0 < K ∧
    ∀ (W : Set (Site d)) (G : Finset (Site d)) (x : Site d) (B : ℝ),
      (∀ S : Finset (Site d), (∑ a ∈ S, (countingPotential G a) ^ 2 * k 2 (a - x)) ≤ B) →
      contactSecondMass R W G x ≤ K * B := by
  obtain ⟨_, C, _, hC, _, hBulk⟩ := bulk_bounds mf
  let D := rangeFactor d R
  have hD : 0 < D := rangeFactor_pos d R
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by have := mf.dim_gt_six; omega)
  refine ⟨C ^ 3 * D ^ 2, by positivity, fun W G x B hB => ?_⟩
  let E := ports R G W
  let f (e e' : Site d × Site d) (a : Site d) := C ^ 3 * junctionKernel x e.2 e'.2 a
  have hSummable (e e' : Site d × Site d) : Summable (f e e') :=
    (junction_summable mf.dim_gt_six _ _ _).mul_left _
  calc
    contactSecondMass R W G x ≤ ∑ e ∈ E, ∑ e' ∈ E, ∑' a, f e e' a :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ =>
        triplet_bound hC mf.dim_gt_six hBulk W x e.2 e'.2
    _ = ∑' a, (C ^ 3 * k 2 (a - x)) * (portPotential R G W a) ^ 2 := by
      simp_rw [← Summable.tsum_finsetSum (fun e' (_ : e' ∈ E) => hSummable _ e'),
        ← Summable.tsum_finsetSum (fun e (_ : e ∈ E) => summable_sum (s := E) (fun e' _ =>
          hSummable e e'))]
      congr 1
      funext a
      let F (e : Site d × Site d) := k 2 (a - e.2)
      change (∑ e ∈ E, ∑ e' ∈ E, C ^ 3 * (k 2 (a - x) * (F e * F e'))) =
        (C ^ 3 * k 2 (a - x)) * (∑ e ∈ E, F e) ^ 2
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by ring
    _ ≤ C ^ 3 * D ^ 2 * B := by
      apply Real.tsum_le_of_sum_le
      · intro a
        exact mul_nonneg (mul_nonneg (by positivity) (kernel_nonnegative _ _)) (sq_nonneg _)
      · intro S
        calc
          _ ≤ ∑ a ∈ S, (C ^ 3 * D ^ 2) * ((countingPotential G a) ^ 2 * k 2 (a - x)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have h := pow_le_pow_left₀ (portPotential_nonnegative R G W a)
              (portPotential_bound (R := R) hd G W a) 2
            exact (mul_le_mul_of_nonneg_left h
              (mul_nonneg (pow_nonneg hC.le 3) (kernel_nonnegative _ _))).trans_eq (by ring)
          _ = (C ^ 3 * D ^ 2) * ∑ a ∈ S, (countingPotential G a) ^ 2 * k 2 (a - x) :=
            (Finset.mul_sum ..).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hB S) (by positivity)

/-- The junction sum uses the energy bound away from the site and the quadratic
kernel mass near it (2223–2227). -/
private theorem sitePotential_bound (hd : 6 < d) {L : ℝ} (hL : 1 ≤ L) :
    ∃ D : ℝ, 0 < D ∧ ∀ {x : Site d} {G : Finset (Site d)} {m : ℝ},
      1 ≤ rad x → 0 < m →
      let r := (rad x : ℝ)
      (G : Set (Site d)) ⊆ box 0 ⌊r / 10⌋₊ → (G.card : ℝ) ≤ L * m →
      energy 2 G ≤ L * m → ∀ S : Finset (Site d),
      (∑ a ∈ S, (countingPotential G a) ^ 2 * k 2 (a - x)) ≤
        D * m * r ^ (2 - (d : ℝ)) * (m ^ energyPower d + m * r ^ (4 - (d : ℝ))) := by
  obtain ⟨K, hK, hConv⟩ := kernel_product_sum hd
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hLpos := zero_lt_one.trans_le hL
  let A := farFactor d * L
  have hA : 0 < A := by unfold A farFactor; positivity
  have hSep : 0 < separationFactor d := by unfold separationFactor; positivity
  have hShell : 0 ≤ shellCount d := by unfold shellCount; positivity
  let D₁ := separationFactor d * K * (L + L ^ 2)
  let D₂ := A ^ 2 * shellCount d
  have hD₁ : 0 < D₁ := by dsimp [D₁]; positivity
  have hD₂ : 0 ≤ D₂ := by dsimp [D₂]; positivity
  refine ⟨D₁ + D₂, add_pos_of_pos_of_nonneg hD₁ hD₂, ?_⟩
  intro x G m hn hm r hG hCard hEnergy S
  have hr : 0 < r := Nat.cast_pos.mpr (by omega)
  let scale := r ^ (2 - (d : ℝ))
  have hs : 0 < scale := Real.rpow_pos_of_pos hr _
  let near (a : Site d) := (rad (a - x) : ℝ) < r / 2
  let S₁ := S.filter fun a => ¬ near a
  let S₂ := S.filter near
  have hNear (a : Site d) (ha : near a) : countingPotential G a ≤ A * m * scale := by
    have h := countingPotential_far hd₂ hr G a hCard (fun u hu => by
      have hdist : (rad (a - x) : ℝ) < r / 2 := ha
      have h₁ := rad_triangle x a 0
      have h₂ := rad_triangle a u 0
      rw [rad_sub_rev x a, sub_zero x, sub_zero a] at h₁
      rw [sub_zero a, sub_zero u] at h₂
      change r ≤ _ at h₁
      linarith only [hdist, rad_le_of_mem_centered_box hr.le (hG hu), h₁, h₂, hr])
    simpa only [A, scale, mul_assoc] using h
  have hLocal : ∑ a ∈ S₂, k 2 (a - x) ≤ shellCount d * r ^ (2 : ℕ) := by
    have hin (a : Site d) (ha : a ∈ S₂) : rad (x - a) < rad x := by
      have hdist : (rad (a - x) : ℝ) < r / 2 := (Finset.mem_filter.mp ha).2
      rw [rad_sub_rev x a]
      exact Nat.cast_lt.mp (show (rad (a - x) : ℝ) < r by linarith only [hdist, hr])
    have h := WP2.lattice_kernel_row_mass (show 1 ≤ d by omega) x S₂ (rad x) hin
    rw [show (∑ a ∈ S₂, k 2 (a - x)) = ∑ a ∈ S₂, WP2.k (x - a) by
      exact Finset.sum_congr rfl fun a _ => kernel_sub_comm 2 a x]
    simpa only [shellCount, Nat.cast_mul, Nat.cast_ofNat] using h
  have h₁ : ∑ a ∈ S₁, (countingPotential G a) ^ 2 * k 2 (a - x) ≤
      D₁ * m * scale * m ^ energyPower d := by
    calc
      _ ≤ ∑ a ∈ S₁, (separationFactor d * scale) * (countingPotential G a) ^ 2 := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [mul_comm ((countingPotential G a) ^ 2)]
        have hFar : r / 2 ≤ (rad (a - x) : ℝ) := le_of_not_gt (Finset.mem_filter.mp ha).2
        exact mul_le_mul_of_nonneg_right (kernel_far hd₂ hr hFar) (sq_nonneg _)
      _ = (separationFactor d * scale) * ∑ a ∈ S₁, (countingPotential G a) ^ 2 :=
        (Finset.mul_sum ..).symm
      _ ≤ (separationFactor d * scale) * (K * ((L + L ^ 2) * m * m ^ energyPower d)) :=
        mul_le_mul_of_nonneg_left ((countingPotential_square hConv G S₁).trans
          (mul_le_mul_of_nonneg_left (energy_four_le hd hm hCard hEnergy) hK.le)) (by positivity)
      _ = _ := by dsimp [D₁]; ring
  have hScale : scale * r ^ (2 : ℕ) = r ^ (4 - (d : ℝ)) := by
    dsimp [scale]
    rw [← Real.rpow_two, ← Real.rpow_add hr]
    congr 1
    ring
  have h₂ : ∑ a ∈ S₂, (countingPotential G a) ^ 2 * k 2 (a - x) ≤
      D₂ * m * scale * (m * r ^ (4 - (d : ℝ))) := by
    calc
      _ ≤ ∑ a ∈ S₂, (A * m * scale) ^ 2 * k 2 (a - x) := by
        exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (countingPotential_nonnegative ..) (hNear a (Finset.mem_filter.mp ha).2) 2)
          (kernel_nonnegative _ _)
      _ = (A * m * scale) ^ 2 * ∑ a ∈ S₂, k 2 (a - x) := (Finset.mul_sum ..).symm
      _ ≤ (A * m * scale) ^ 2 * (shellCount d * r ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left hLocal (sq_nonneg _)
      _ = D₂ * m * scale * (m * (scale * r ^ (2 : ℕ))) := by dsimp [D₂]; ring
      _ = _ := by rw [hScale]
  have hSum := Finset.sum_filter_add_sum_filter_not S near (fun a =>
    (countingPotential G a) ^ 2 * k 2 (a - x))
  change _ ≤ (D₁ + D₂) * m * scale * (m ^ energyPower d + m * r ^ (4 - (d : ℝ)))
  rw [← hSum]
  refine (add_le_add h₂ h₁).trans ?_
  have h₃ : 0 ≤ D₁ * m * scale * (m * r ^ (4 - (d : ℝ))) := by positivity
  have h₄ : 0 ≤ D₂ * m * scale * m ^ energyPower d := by positivity
  linarith only [h₃, h₄]

private theorem countAt_real_sum (W : Set (Site d)) (G : Finset (Site d)) (x : Site d)
    (ω : SpreadWgt d R) :
    (countAt R G W x ω : ℝ) =
      ∑ e ∈ ports R G W, (connectionEvent W x e.2).indicator (fun _ => (1 : ℝ)) ω := by
  simp only [countAt_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : ω ∈ connectionEvent W x e.2 <;> simp [indicator, h]

private theorem integral_contactCount (W : Set (Site d)) (G : Finset (Site d)) (x : Site d) :
    (∫ ω, (countAt R G W x ω : ℝ) ∂spreadLaw d R) = contactMass R W G x := by
  simp_rw [countAt_real_sum]
  rw [integral_finsetSum _ fun e _ =>
    (integrable_const _).indicator (measurable_connectionEvent W x e.2)]
  exact Finset.sum_congr rfl fun e _ => by
    rw [integral_indicator_const _ (measurable_connectionEvent W x e.2), smul_eq_mul, mul_one]

private theorem integral_contactCount_sq (W : Set (Site d)) (G : Finset (Site d)) (x : Site d) :
    (∫ ω, (countAt R G W x ω : ℝ) ^ 2 ∂spreadLaw d R) = contactSecondMass R W G x := by
  let E := ports R G W
  let A (e : Site d × Site d) := connectionEvent (R := R) W x e.2
  let I (e f : Site d × Site d) := (A e ∩ A f).indicator (fun _ => (1 : ℝ))
  have h (ω : SpreadWgt d R) : (countAt R G W x ω : ℝ) ^ 2 = ∑ e ∈ E, ∑ f ∈ E, I e f ω := by
    rw [pow_two, countAt_real_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    change (A e).indicator (fun _ => (1 : ℝ)) ω * (A f).indicator (fun _ => (1 : ℝ)) ω = I e f ω
    by_cases he : ω ∈ A e <;> by_cases hf : ω ∈ A f <;> simp [I, indicator, he, hf]
  have hMeas (e f : Site d × Site d) : MeasurableSet (A e ∩ A f) :=
    (measurable_connectionEvent ..).inter (measurable_connectionEvent ..)
  have hI (e f : Site d × Site d) : Integrable (I e f) (spreadLaw d R) :=
    (integrable_const _).indicator (hMeas e f)
  simp_rw [h]
  rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun f _ => hI e f]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_finsetSum _ fun f _ => hI e f]
  exact Finset.sum_congr rfl fun f _ => by
    rw [integral_indicator_const _ (hMeas e f), smul_eq_mul, mul_one]

private theorem integrable_contactFunction (W : Set (Site d)) (G : Finset (Site d)) (x : Site d)
    (f : ℕ → ℝ) : Integrable (fun ω => f (countAt R G W x ω)) (spreadLaw d R) := by
  let M := Finset.Iic (ports R G W).card
  let B := ∑ n ∈ M, |f n|
  have hm := (measurable_of_countable f).comp (measurable_countAt (R := R) G W x)
  refine (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have hn : countAt R G W x ω ∈ M := Finset.mem_Iic.mpr (Finset.card_filter_le ..)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun n _ => abs_nonneg (f n)) hn

private theorem mark_ge_quadratic {b : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1) (n : ℕ) :
    (b / 2) * ((n : ℝ) - b * (n : ℝ) ^ 2) ≤ 1 - (1 - b) ^ n := by
  by_cases hLarge : 1 ≤ b * (n : ℝ)
  · calc
      _ = ((b / 2) * (n : ℝ)) * (1 - b * (n : ℝ)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hLarge)
      _ ≤ _ := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hb₁) (sub_le_self _ hb))
  · by_cases hn : n = 0
    · simp [hn]
    · have hLower : b / 2 ≤ markPerContact b n := by
        simpa only [one_mul, one_add_one_eq_two] using
          markPerContact_lower (a := 1) one_pos hb (by simpa using hb₁)
          (Nat.pos_of_ne_zero hn) (le_of_lt (lt_of_not_ge hLarge))
      calc
        _ ≤ (b / 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
        _ = (n : ℝ) * (b / 2) := mul_comm ..
        _ ≤ (n : ℝ) * markPerContact b n := mul_le_mul_of_nonneg_left hLower (Nat.cast_nonneg n)
        _ = _ := card_mul_markPerContact b n

/-- The quadratic term controls the loss from large contact counts (2228–2230). -/
private theorem markedContact_integral_ge (W : Set (Site d)) (G : Finset (Site d)) (x : Site d)
    {b : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    (b / 2) * (contactMass R W G x - b * contactSecondMass R W G x) ≤
      ∫ ω, markedContactWeight R G (exteriorCriticalCluster ω W x) b ∂spreadLaw d R := by
  let N (ω : SpreadWgt d R) : ℝ := countAt R G W x ω
  have hFirst : Integrable N (spreadLaw d R) := integrable_contactFunction W G x (fun n => n)
  have hSecond : Integrable (fun ω => (N ω) ^ 2) (spreadLaw d R) :=
    integrable_contactFunction W G x (fun n => (n : ℝ) ^ 2)
  have hMark (ω : SpreadWgt d R) : markedContactWeight R G (exteriorCriticalCluster ω W x) b =
      1 - (1 - b) ^ countAt R G W x ω := by
    have hK : exteriorCriticalCluster ω W x ⊆ W := fun _ hy => hy.2.1
    simp only [markedContactWeight, countAt, clusterCount_eq (R := R) (G := G) hK]
  simp_rw [hMark]
  have hInt : (∫ ω, (b / 2) * (N ω - b * (N ω) ^ 2) ∂spreadLaw d R) ≤
      ∫ ω, 1 - (1 - b) ^ countAt R G W x ω ∂spreadLaw d R :=
    integral_mono ((hFirst.sub (hSecond.const_mul b)).const_mul (b / 2))
      (integrable_contactFunction W G x (fun n => 1 - (1 - b) ^ n))
      (fun ω => mark_ge_quadratic hb hb₁ (countAt R G W x ω))
  rw [integral_const_mul, integral_sub hFirst (hSecond.const_mul b), integral_const_mul] at hInt
  simpa only [N, integral_contactCount, integral_contactCount_sq] using hInt

/-- The one-set marked cluster bound, with constants uniform in the size comparators. -/
theorem oneSoftSet_proved : paperLemOneSoftSet := by
  intro d R mf L hL
  obtain ⟨η₀, hη₀, c₀, hc₀, hFirst⟩ := firstContactMoment mf hL
  obtain ⟨D, hD, hProfile⟩ := sitePotential_bound (d := d) mf.dim_gt_six hL
  obtain ⟨K, hK, hDiagram⟩ := contactSecondMass_diagram mf
  refine ⟨η₀, hη₀, c₀ / 4, by positivity, ?_⟩
  intro c_m C_m hc_m hCm η _ hη
  let ε := c₀ / (2 * (K * D))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N, hN⟩ := scaled_loss_small mf.dim_gt_six (hc_m.trans_le hCm) hε
  refine ⟨max 1 N, le_max_left .., ?_⟩
  intro x hx r m hm₁ hm₂ U G hU hG b
  let n := rad x
  have hn : 1 ≤ n := (le_max_left ..).trans hx
  have hNn : N ≤ n := (le_max_right ..).trans hx
  have hr : 1 ≤ r := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hrpos := zero_lt_one.trans_le hr
  have hm : 0 < m := (mul_pos hc_m (pow_pos hrpos 4)).trans_le hm₁
  have hb : 0 < b := zpow_pos hrpos _
  have hb₁ : b ≤ 1 := zpow_le_one_of_nonpos₀ hr (by norm_num)
  let W := (U : Set (Site d))ᶜ
  let scale := r ^ (2 - (d : ℝ))
  let B := m ^ energyPower d + m * r ^ (4 - (d : ℝ))
  have hs : 0 < scale := Real.rpow_pos_of_pos hrpos _
  have hMass : c₀ * m * scale ≤ contactMass R W G x := hFirst hη hm hr hU hG
  have hGBox : (G : Set (Site d)) ⊆ box 0 ⌊r / 10⌋₊ := fun _ hu => hU (hG.1 hu)
  have hCard : (G.card : ℝ) ≤ L * m :=
    (Nat.cast_le.mpr (Finset.card_le_card hG.1)).trans hG.2.2.1
  have hSecond : contactSecondMass R W G x ≤ K * (D * m * scale * B) :=
    hDiagram W G x _ (hProfile hn hm hGBox hCard hG.2.2.2.2)
  have hSmall : b * B ≤ ε := hN n hNn hn m hm hm₂
  have hLoss : b * contactSecondMass R W G x ≤ (c₀ / 2) * m * scale := by
    calc
      _ ≤ b * (K * (D * m * scale * B)) := mul_le_mul_of_nonneg_left hSecond hb.le
      _ = (K * D * m * scale) * (b * B) := by ring
      _ ≤ (K * D * m * scale) * ε := mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = _ := by dsimp [ε]; field_simp
  have hMain : (c₀ / 2) * m * scale ≤ contactMass R W G x - b * contactSecondMass R W G x := by
    linarith only [hMass, hLoss]
  calc
    _ = (b / 2) * ((c₀ / 2) * m * scale) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hMain (by positivity)).trans
      (markedContact_integral_ge W G x hb.le hb₁)

end MSF.Highdim
