import MSF.Highdim.ProofExploration
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! Counts and diameters of tested clusters, Lemma 24 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site box rad)
open WP2.FaceMass (finiteBox mem_finiteBox card_finiteBox)
open scoped BigOperators Classical

open private connectedIn innerBoundary from MSF.Highdim.StatementsA
open private explorationCutoffBounds heavyInteriorCount interiorWinningEdges measurable_reflTransGen
  measurable_weakPrimAt measurable_weakWeight preContactMoment testedClusterDiameter
  V_b_subset_domain weakExitLaw_isProbabilityMeasure from MSF.Highdim.StatementsB
open private conv_eq_sum_at_source mem_weakPrimVisited_iff parent_mem_preContact prefix_off_domain
  rad_le_of_spreadAdj rad_triangle weakPrimEdge_minimizes from MSF.Highdim.ProofDyadicDensity
open private cubeBonds measurable_spreadOpened path_crosses spreadLaw_probability
  spreadOpened_symm spreadPc_pos spreadWeight_eq_label from MSF.Highdim.ProofForestLower
open private incidentEdge spreadPc_lt_one_of_meanField weakExit_map_eval weakMarginal weakMarginal_probability
  weakWeight_incident from MSF.Highdim.ProofPropPoint
open private measurable_weakLabels resampleLabels resampleLabels_ae_injective weakLabels weakLabels_map
  weakLabels_weight weakThreshold weakThreshold_edge from MSF.Highdim.ProofPropUpper
open private arrival at_not_mem_priorSites at_succ_iff at_time_unique connection connection_congr heavy_mem_arrival
  entersAt entersAt_prior_subset entersAt_visit history_congr measurable_arrival measurable_connection
  measurable_contact measurable_visited measurable_winner oneR_apply_sub priorSites rad_sub_rev visited_mono
  visit_has_entrance weakExit_real_inter weakWeight_eq_of_eqOn from MSF.Highdim.ProofExploration

attribute [local instance] spreadLaw_probability weakExitLaw_isProbabilityMeasure weakMarginal_probability

local instance clusterTestsOptionMeasurable {α : Type*} : MeasurableSpace (Option α) := ⊤

variable {d R : ℕ} {D : Finset (Site d)}

private def nearbyBonds (R : ℕ) (P : Finset (Site d)) : Finset (Sym2 (Site d)) :=
  (P.product (finiteBox 0 R)).image fun (u, a) => s(u, u + a)

private theorem bond_mem_nearby {P : Finset (Site d)} {e : SpreadBond d R}
    {x : Site d} (hx : x ∈ e.val) (hP : x ∈ P) : e.val ∈ nearbyBonds R P := by
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
  have ha : spreadAdj R x y := by
    simpa only [hy, SimpleGraph.mem_edgeSet, spreadGraph] using e.property
  have hBox : y - x ∈ finiteBox 0 R := by
    apply (mem_finiteBox ..).mpr
    change rad (y - x - 0) ≤ R
    rw [sub_zero, rad_sub_rev]
    exact rad_le_of_spreadAdj ha
  apply Finset.mem_image.mpr
  exact ⟨(x, y - x), Finset.mem_product.mpr ⟨hP, hBox⟩, by
    change s(x, x + (y - x)) = e.val
    rw [show x + (y - x) = y by abel, ← hy]⟩

local instance clusterTestsIncidentFintype : Fintype (IncidentBond R D) :=
  Fintype.ofInjective (fun e => (⟨e.val.val, by
    obtain ⟨x, hx, hD⟩ := e.property
    exact bond_mem_nearby hx hD⟩ : ↥(nearbyBonds R D))) (by
    intro e f h
    exact Subtype.ext (Subtype.ext (congrArg (fun a : ↥(nearbyBonds R D) => a.val) h)))

private def touches (P : Finset (Site d)) (e : SpreadBond d R) : Prop :=
  ∃ x ∈ e.val, x ∈ P

private def inspectedBonds (R : ℕ) (D P : Finset (Site d)) : Finset (IncidentBond R D) :=
  Finset.univ.filter fun e => touches P e.val

private theorem mem_inspectedBonds (P : Finset (Site d)) (e : IncidentBond R D) :
    e ∈ inspectedBonds R D P ↔ touches P e.val := by
  simp [inspectedBonds]

private theorem inspectedBonds_card_le (P : Finset (Site d)) :
    (inspectedBonds R D P).card ≤ (2 * R + 1) ^ d * P.card := by
  calc
    _ ≤ (nearbyBonds R P).card := Finset.card_le_card_of_injOn (fun e => e.val.val)
      (by
        intro e he
        obtain ⟨x, hx, hP⟩ := (mem_inspectedBonds P e).mp he
        exact bond_mem_nearby hx hP)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
    _ ≤ _ := by
      refine Finset.card_image_le.trans_eq ?_
      rw [Finset.product_eq_sprod, Finset.card_product, card_finiteBox, mul_comm]

private theorem visited_card_le (ω : WeakExitWgt R D) (o : D) (n : ℕ) :
    (weakPrimVisited ω o n).card ≤ n + 1 := by
  induction n with
  | zero => simp [weakPrimVisited]
  | succ n ih =>
    change (match weakPrimEdge ω o n with
      | some e => insert e.2 (weakPrimVisited ω o n)
      | none => weakPrimVisited ω o n).card ≤ n + 1 + 1
    split
    · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
    · omega

private theorem weights_eq_of_touches {ω η : WeakExitWgt R D} {P : Finset (Site d)}
    (h : EqOn ω η {e | touches P e.val})
    {x y : Site d} (hx : x ∈ P) (ha : spreadAdj R x y) :
    spreadWeight (weakExitExtend ω) x y = spreadWeight (weakExitExtend η) x y := by
  simp only [spreadWeight, dite_eq_left ha, weakExitExtend]
  split
  · exact congrArg Subtype.val (h ⟨x, Sym2.mem_mk_left x y, hx⟩)
  · rfl

private def inspected (o : D) (n : ℕ) (e : IncidentBond R D) : Set (WeakExitWgt R D) :=
  {ω | touches (weakPrimVisited ω o n) e.val}

private theorem measurable_inspected (o : D) (n : ℕ) (e : IncidentBond R D) :
    MeasurableSet (inspected o n e) :=
  ((measurable_of_countable (fun P : Finset (Site d) => touches P e.val)).comp
    (measurable_visited o n)).setOf

/-- The event of reaching either endpoint by visit `n + 1` is determined
before the label on the bond can enter a comparison (lines 1667–1670). -/
private theorem inspected_stable {ω η : WeakExitWgt R D} (o : D) (n : ℕ) (e : IncidentBond R D)
    (h : EqOn ω η {f | f.val ∈ ({e.val} : Set (SpreadBond d R))ᶜ})
    (hω : ω ∈ inspected o n e) : η ∈ inspected o n e := by
  induction n with
  | zero => exact hω
  | succ n ih =>
    by_cases hPrev : ω ∈ inspected o n e
    · obtain ⟨x, hx, hSeen⟩ := ih hPrev
      exact ⟨x, hx, visited_mono η o (Nat.le_succ n) hSeen⟩
    have hAgree {f : IncidentBond R D} (hf : touches (weakPrimVisited ω o n) f.val) :
        ω f = η f := h (fun he => hPrev (show touches _ e.val from
          (Set.mem_singleton_iff.mp he) ▸ hf))
    obtain ⟨hSeen, hEdge⟩ := history_congr o n fun x hx y ha =>
      weights_eq_of_touches (fun _ hf => hAgree hf) hx ha
    have hNext : weakPrimVisited ω o (n + 1) = weakPrimVisited η o (n + 1) := by
      change (match weakPrimEdge ω o n with
        | some f => insert f.2 (weakPrimVisited ω o n)
        | none => weakPrimVisited ω o n) = (match weakPrimEdge η o n with
        | some f => insert f.2 (weakPrimVisited η o n)
        | none => weakPrimVisited η o n)
      rw [hSeen, hEdge]
    change touches (weakPrimVisited ω o (n + 1)) e.val at hω
    change touches (weakPrimVisited η o (n + 1)) e.val
    exact hNext ▸ hω

private def eventCount {ι Ω : Type*} (I : Finset ι) (E : ι → Set Ω) (ω : Ω) : ℕ :=
  (I.filter fun i => ω ∈ E i).card

private theorem integral_filter_card {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i ∈ I, MeasurableSet (E i)) :
    (∫ ω, (eventCount I E ω : ℝ) ∂μ) = ∑ i ∈ I, μ.real (E i) := by
  have hInt i (hi : i ∈ I) :
      Integrable ((E i).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator (hE i hi)
  calc
    _ = ∫ ω, ∑ i ∈ I, (E i).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by simp only [eventCount, Set.indicator, Finset.sum_boole]
    _ = _ := by
      rw [integral_finsetSum I hInt]
      exact Finset.sum_congr rfl fun i hi => integral_indicator_one (hE i hi)

private theorem integrable_filter_card {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i ∈ I, MeasurableSet (E i)) :
    Integrable (fun ω => (eventCount I E ω : ℝ)) μ := by
  have hInt i (hi : i ∈ I) : Integrable ((E i).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator (hE i hi)
  convert integrable_finsetSum I hInt using 1
  funext ω
  simp only [eventCount, Set.indicator, Finset.sum_boole]

private theorem vertex_mass_eq (o : D) (b : ℝ) :
    ∑ z ∈ D, f_b R o b z = preContactMoment R o b 1 := by
  unfold preContactMoment f_b
  simp only [pow_one]
  rw [← integral_filter_card D (fun z => {ω | z ∈ V_b ω o b})]
  · apply integral_congr_ae
    refine ae_of_all _ fun ω => congrArg (fun n : ℕ => (n : ℝ)) ?_
    rw [eventCount, X_b, ← Set.ncard_coe_finset]
    congr 1
    ext z
    simp only [Finset.mem_coe, Finset.mem_filter]
    exact and_iff_right_of_imp fun hz => V_b_subset_domain ω o b hz
  · intro z _
    exact (Measurable.exists fun n => ((measurable_weakPrimAt o n).eq_const (some z)).and
      (.forall fun i => measurable_const.imp (.forall fun x =>
        ((measurable_weakPrimAt o i).eq_const (some x)).imp (measurable_contact b x).not))).setOf

private theorem sum_nearby_le (o : D) (b : ℝ) :
    ∑ z ∈ D, conv (oneR R) (f_b R o b) z ≤
      ((2 * R + 1) ^ d : ℕ) * preContactMoment R o b 1 := by
  simp_rw [conv_eq_sum_at_source _ _ (fun _ h => prefix_off_domain o b h),
    oneR_apply_sub, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm, ← vertex_mass_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  exact_mod_cast (Finset.card_le_card (t := finiteBox u R) (by
    intro z hz
    apply (mem_finiteBox ..).mpr
    change rad (z - u) ≤ R
    rw [rad_sub_rev]
    exact rad_le_of_spreadAdj (Finset.mem_filter.mp hz).2)).trans_eq (card_finiteBox u R)

private theorem arrival_le_nearby (o : D) (b : ℝ) (z : Site d) :
    a_b R o b z ≤ conv (oneR R) (f_b R o b) z := by
  rw [conv_eq_sum_at_source _ _ (fun _ h => prefix_off_domain o b h)]
  simp_rw [oneR_apply_sub, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine (measureReal_mono (s₂ := ⋃ u ∈ D.filter (spreadAdj R · z), {ω | u ∈ V_b ω o b}) ?_
    (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  rintro ω ⟨_, _, n, u, hu, he, hHeavy⟩
  exact mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, (weakPrimEdge_minimizes he).1.2.2.2⟩,
    parent_mem_preContact he hHeavy⟩

/-- The dyadic sum over arrival bins, using the first moment of Proposition 22
at lines 1657–1659 and the parent bound above the last bin at lines 1660–1664. -/
private theorem high_arrivals (mf : MeanField d R) {h : ℝ} (hh : 0 < h)
    (hTop : (spreadPc d R : ℝ) + 2 * h < 1)
    (moment : ∃ M : ℝ, 0 < M ∧ ∀ (D : Finset (Site d)) (o : D) (b : ℝ),
      0 < b → b ≤ h → preContactMoment R o b 1 ≤ M / b ^ (2 : ℕ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D : Finset (Site d)) (o : D) (u : ℝ),
      0 < u → u ≤ h → ∑ z ∈ D, a_b R o u z ≤ K / u := by
  obtain ⟨M, hM, hMoment⟩ := moment
  obtain ⟨B, hB, hBin⟩ := exploration_bin_bound mf
  let Δ : ℝ := ((2 * R + 1) ^ d : ℕ)
  let K := 2 * Δ * M / h + 2 * B * Δ * M
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  refine ⟨K, by dsimp [K]; positivity, fun D o u hu huH => ?_⟩
  let F (b : ℝ) := ∑ z ∈ D, a_b R o b z
  have hBase : F h ≤ Δ * (M / h ^ (2 : ℕ)) :=
    (Finset.sum_le_sum fun z _ => arrival_le_nearby o h z).trans
      ((sum_nearby_le o h).trans (mul_le_mul_of_nonneg_left (hMoment D o h hh le_rfl) hΔ.le))
  have hMono : Antitone F := by
    intro a b hab
    refine Finset.sum_le_sum fun z _ => measureReal_mono ?_ (measure_ne_top _ _)
    rintro ω ⟨hz, hne, n, u, hu, he, hb⟩
    exact ⟨hz, hne, n, u, hu, he, (add_le_add_right hab _).trans_lt hb⟩
  have hStep (b : ℝ) (hb : 0 < b) (hbH : b ≤ h) : F b ≤ F (2 * b) + (B * Δ * M) / b := by
    have hDiff : F b - F (2 * b) ≤ B * b * (Δ * (M / b ^ (2 : ℕ))) := by
      dsimp only [F]
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ z ∈ D, B * b * conv (oneR R) (f_b R o b) z :=
          Finset.sum_le_sum fun z _ => hBin D o b hb (by linarith only [hbH, hTop]) z
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            ((sum_nearby_le o b).trans (mul_le_mul_of_nonneg_left (hMoment D o b hb hbH) hΔ.le))
            (by positivity)
    have hEq : B * b * (Δ * (M / b ^ (2 : ℕ))) = B * Δ * M / b := by
      field_simp
    linarith only [hDiff, hEq]
  have hLarge (b : ℝ) (hb : h ≤ b) (hb₂ : b ≤ 2 * h) : F b ≤ K / b := by
    have hbPos : 0 < b := hh.trans_le hb
    calc
      _ ≤ Δ * (M / h ^ (2 : ℕ)) := (hMono hb).trans hBase
      _ = (2 * Δ * M / h) / (2 * h) := by field_simp
      _ ≤ (2 * Δ * M / h) / b := div_le_div_of_nonneg_left (by positivity) hbPos hb₂
      _ ≤ K / b := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hbPos.le
  have hIter (n : ℕ) (b : ℝ) (hb : 0 < b) (hb₂ : b ≤ 2 * h)
      (hn : h ≤ (2 : ℝ) ^ n * b) : F b ≤ K / b := by
    induction n generalizing b with
    | zero => exact hLarge b (by simpa using hn) hb₂
    | succ n ih =>
      by_cases hbh : h ≤ b
      · exact hLarge b hbh hb₂
      have hbH := (lt_of_not_ge hbh).le
      have hNext := ih (2 * b) (by positivity) (by linarith only [hbH])
        (by simpa only [pow_succ, mul_assoc] using hn)
      calc
        _ ≤ K / (2 * b) + B * Δ * M / b := (hStep b hb hbH).trans (add_le_add_left hNext _)
        _ ≤ K / b := by
          apply (le_div_iff₀ hb).mpr
          have hAlgebra : (K / (2 * b) + B * Δ * M / b) * b = K / 2 + B * Δ * M := by
            field_simp
          rw [hAlgebra]
          have hPositive : 0 ≤ 2 * Δ * M / h := by positivity
          dsimp only [K]
          linarith only [hPositive]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (h / u) (show (1 : ℝ) < 2 by norm_num)
  exact hIter n u hu (by linarith only [huH, hh]) ((div_le_iff₀ hu).mp hn.le)

private def prefixHeavy (o : D) (m : ℕ) (q : ℝ) (z : Site d) : Set (WeakExitWgt R D) :=
  {ω | ∃ j, j + 1 < m ∧ ∃ u, weakPrimEdge ω o j = some (u, z) ∧
    q < spreadWeight (weakExitExtend ω) u z}

private theorem measurable_prefixHeavy (o : D) (m : ℕ) (q : ℝ) (z : Site d) :
    MeasurableSet (prefixHeavy (R := R) o m q z) :=
  (Measurable.exists fun j => measurable_const.and (.exists fun u =>
    ((measurable_winner o j).eq_const (some (u, z))).and
      (measurable_const.lt (measurable_weakWeight u z)))).setOf

private def heavyWinners (ω : WeakExitWgt R D) (o : D) (m : ℕ) (q : ℝ) :
    Finset (Site d × Site d) :=
  (D.product D).filter fun e =>
    e ∈ interiorWinningEdges ω o m ∧ q < spreadWeight (weakExitExtend ω) e.1 e.2

private theorem mem_heavyWinners {ω : WeakExitWgt R D} {o : D} {m : ℕ} {q : ℝ}
    {e : Site d × Site d} :
    e ∈ heavyWinners ω o m q ↔
      e ∈ interiorWinningEdges ω o m ∧ q < spreadWeight (weakExitExtend ω) e.1 e.2 := by
  simp only [heavyWinners, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
  exact and_iff_right_of_imp fun he => ⟨he.1.1, he.1.2.1⟩

private theorem heavyWinners_card (ω : WeakExitWgt R D) (o : D) (m : ℕ) (q : ℝ) :
    (heavyWinners ω o m q).card = heavyInteriorCount ω o m q := by
  rw [← Set.ncard_coe_finset, heavyInteriorCount]
  congr 1
  exact Set.ext fun _ => mem_heavyWinners

private theorem winning_snd_injective {ω : WeakExitWgt R D} {o : D}
    {j k : ℕ} {e f : Site d × Site d} (he : weakPrimEdge ω o j = some e)
    (hf : weakPrimEdge ω o k = some f) (h : e.2 = f.2) : e = f := by
  have hej : weakPrimAt ω o (j + 1) = some e.2 := by simp [weakPrimAt, he]
  have hfk : weakPrimAt ω o (k + 1) = some e.2 := by simp [weakPrimAt, hf, h]
  have hTime := at_time_unique hej hfk
  have hjk : j = k := by omega
  exact Option.some.inj (he.symm.trans (hjk ▸ hf))

private theorem winning_bond_injective {ω : WeakExitWgt R D} {o : D}
    {j k : ℕ} {e f : Site d × Site d} (he : weakPrimEdge ω o j = some e)
    (hf : weakPrimEdge ω o k = some f) (h : s(e.1, e.2) = s(f.1, f.2)) : e = f := by
  rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Prod.ext ha hb
  have hWin := (weakPrimEdge_minimizes he).1
  have hWin' := (weakPrimEdge_minimizes hf).1
  by_cases hjk : j ≤ k
  · exact (hWin'.2.2.1 (ha ▸ visited_mono ω o hjk hWin.2.1)).elim
  · exact (hWin.2.2.1 (hb.symm ▸ visited_mono ω o (le_of_not_ge hjk) hWin'.2.1)).elim

private theorem prefixHeavy_card (ω : WeakExitWgt R D) (o : D) (m : ℕ) (q : ℝ) :
    (D.filter fun z => ω ∈ prefixHeavy o m q z).card = heavyInteriorCount ω o m q := by
  have hImage : (heavyWinners ω o m q).image Prod.snd = D.filter (fun z => ω ∈ prefixHeavy o m q z) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨u, z⟩, he, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨⟨_, hz, j, hj, he'⟩, hq⟩ := mem_heavyWinners.mp he
      exact Finset.mem_filter.mpr ⟨hz, j, hj, u, he', hq⟩
    · intro hz
      obtain ⟨hz, j, hj, u, he, hq⟩ := Finset.mem_filter.mp hz
      have hWin := (weakPrimEdge_minimizes he).1
      exact Finset.mem_image.mpr ⟨(u, z), mem_heavyWinners.mpr
        ⟨⟨hWin.1 hWin.2.1, hz, j, hj, he⟩, hq⟩, rfl⟩
  rw [← hImage, Finset.card_image_of_injOn, heavyWinners_card]
  intro e he f hf h
  obtain ⟨_, _, j, _, hj⟩ := (mem_heavyWinners.mp he).1
  obtain ⟨_, _, k, _, hk⟩ := (mem_heavyWinners.mp hf).1
  exact winning_snd_injective hj hk h

private theorem weakMarginal_interior {e : IncidentBond R D}
    (he : e.val ∈ cubeBonds R (D : Set (Site d))) : weakMarginal e = volume := by
  unfold weakMarginal
  exact ite_eq_right fun ⟨x, hx, hOut⟩ => hOut (he x hx)

private theorem band_inter (o : D) (n : ℕ) (e : IncidentBond R D)
    (he : e.val ∈ cubeBonds R (D : Set (Site d))) {a b : unitInterval} (hab : a ≤ b) :
    (weakExitLaw R D).real (inspected o n e ∩ (fun ω => ω e) ⁻¹' Ioc a b) =
      (weakExitLaw R D).real (inspected o n e) * ((b : ℝ) - a) := by
  rw [weakExit_real_inter (E := ({e.val} : Set (SpreadBond d R))ᶜ) (F := {e.val})
    disjoint_compl_left (measurable_inspected o n e) (measurable_pi_apply e measurableSet_Ioc)
    (fun _ _ h => inspected_stable o n e h) (fun ω η h hω => by
      change η e ∈ Ioc a b
      rw [← h (mem_singleton e.val)]
      exact hω)]
  rw [← map_measureReal_apply (measurable_pi_apply e) measurableSet_Ioc, weakExit_map_eval,
    weakMarginal_interior he,
    show (volume : Measure unitInterval).real (Ioc a b) = (b : ℝ) - a by
      rw [Measure.real, unitInterval.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]]

private theorem heavy_count_integrable (o : D) (m : ℕ) (q : ℝ) :
    Integrable (fun ω => (heavyInteriorCount ω o m q : ℝ)) (weakExitLaw R D) := by
  simpa only [eventCount, prefixHeavy_card] using
    integrable_filter_card D (prefixHeavy (R := R) o m q) (fun z _ => measurable_prefixHeavy o m q z)

/-- The finite prefix only pays for fresh interior labels in the tested band
and for arrivals above that band (lines 1666–1675). -/
private theorem prefix_count_le (o : D) (m : ℕ) (hm : 1 ≤ m) {v u : ℝ}
    (hv : 0 ≤ v) (hvPc : v ≤ (spreadPc d R : ℝ) / 2) (hu : 0 < u)
    (hTop : (spreadPc d R : ℝ) + u ≤ 1) :
    (∫ ω, (1 + (heavyInteriorCount ω o m ((spreadPc d R : ℝ) - v) : ℝ)) ∂weakExitLaw R D) ≤
      1 + ((2 * R + 1) ^ d : ℕ) * (m : ℝ) * (v + u) + ∑ z ∈ D, a_b R o u z := by
  let pc : ℝ := spreadPc d R
  let a : unitInterval := ⟨pc - v, by linarith only [hvPc, (spreadPc d R).property.1],
    (sub_le_self _ hv).trans (spreadPc d R).property.2⟩
  let b : unitInterval := ⟨pc + u, add_nonneg (spreadPc d R).property.1 hu.le, hTop⟩
  have hab : a ≤ b := by change pc - v ≤ pc + u; linarith only [hv, hu]
  let I := (Finset.univ : Finset (IncidentBond R D)).filter fun e =>
    e.val ∈ cubeBonds R (D : Set (Site d))
  let E (e : IncidentBond R D) := inspected o (m - 1) e ∩ (fun ω => ω e) ⁻¹' Ioc a b
  let μ := weakExitLaw R D
  let L (ω : WeakExitWgt R D) : ℝ := eventCount I E ω
  let H (ω : WeakExitWgt R D) : ℝ := eventCount D (arrival o u) ω
  have hE e (_ : e ∈ I) : MeasurableSet (E e) :=
    (measurable_inspected o (m - 1) e).inter (measurable_pi_apply e measurableSet_Ioc)
  have hL : (∫ ω, L ω ∂μ) ≤ ((2 * R + 1) ^ d : ℕ) * (m : ℝ) * (v + u) := by
    have hSum : (∫ ω, L ω ∂μ) = ∑ e ∈ I, μ.real (E e) :=
      integral_filter_card I E hE
    rw [hSum]
    have hWidth : (b : ℝ) - a = v + u := by change pc + u - (pc - v) = _; ring
    have hTotal : (∑ e : IncidentBond R D, μ.real (inspected o (m - 1) e)) ≤
        ((2 * R + 1) ^ d : ℕ) * (m : ℝ) := by
      rw [← integral_filter_card _ _ (fun e _ => measurable_inspected o (m - 1) e)]
      calc
        _ ≤ ∫ _ : WeakExitWgt R D, ((2 * R + 1) ^ d : ℕ) * (m : ℝ) ∂μ := by
          refine integral_mono (integrable_filter_card _ _ (fun e _ => measurable_inspected o (m - 1) e))
            (integrable_const _) fun ω => ?_
          change ((inspectedBonds R D (weakPrimVisited ω o (m - 1))).card : ℝ) ≤ _
          exact_mod_cast (inspectedBonds_card_le (weakPrimVisited ω o (m - 1))).trans
            (Nat.mul_le_mul_left _ ((visited_card_le ω o (m - 1)).trans (by omega)))
        _ = _ := by simp
    calc
      _ = ∑ e ∈ I, μ.real (inspected o (m - 1) e) * (v + u) :=
        Finset.sum_congr rfl fun e he => (band_inter o (m - 1) e (Finset.mem_filter.mp he).2 hab).trans
          (by rw [hWidth])
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => measureReal_nonneg)).trans
            hTotal) (by positivity)
  have hPoint (ω : WeakExitWgt R D) : (heavyInteriorCount ω o m (pc - v) : ℝ) ≤ L ω + H ω := by
    let S := heavyWinners ω o m (pc - v)
    let low (e : Site d × Site d) := spreadWeight (weakExitExtend ω) e.1 e.2 ≤ pc + u
    have hLow : (S.filter low).card ≤ eventCount I E ω := by
      unfold eventCount
      let f (e : ↥(S.filter low)) : IncidentBond R D :=
        let h := (mem_heavyWinners.mp (Finset.mem_filter.mp e.property).1).1
        incidentEdge h.1 (weakPrimEdge_minimizes h.2.2.choose_spec.2).1.2.2.2
      rw [← Finset.card_attach]
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro e _
        obtain ⟨⟨huD, hzD, j, hj, he⟩, hHeavy⟩ := mem_heavyWinners.mp (Finset.mem_filter.mp e.property).1
        have hWin := (weakPrimEdge_minimizes he).1
        have hBand : (f e : IncidentBond R D) = incidentEdge huD hWin.2.2.2 := rfl
        have hLow' := (Finset.mem_filter.mp e.property).2
        simp only [Finset.mem_coe, Finset.mem_filter, I, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact huD
          · exact hzD
        · refine ⟨⟨e.val.1, Sym2.mem_mk_left .., visited_mono ω o (by omega) hWin.2.1⟩, ?_⟩
          change (pc - v < (ω (f e) : ℝ)) ∧ (ω (f e) : ℝ) ≤ pc + u
          rw [hBand, ← weakWeight_incident ω huD hWin.2.2.2]
          exact ⟨hHeavy, hLow'⟩
      · intro e _ f' _ hf
        obtain ⟨_, _, j, _, hj⟩ := (mem_heavyWinners.mp (Finset.mem_filter.mp e.property).1).1
        obtain ⟨_, _, k, _, hk⟩ := (mem_heavyWinners.mp (Finset.mem_filter.mp f'.property).1).1
        exact Subtype.ext (winning_bond_injective hj hk (congrArg (fun e : IncidentBond R D => e.val.val) hf))
    have hHigh : (S.filter fun e => ¬low e).card ≤ eventCount D (arrival o u) ω := by
      unfold eventCount
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro e he
        obtain ⟨⟨_, hz, j, _, hj⟩, _⟩ := mem_heavyWinners.mp (Finset.mem_filter.mp he).1
        refine Finset.mem_filter.mpr ⟨hz, ?_⟩
        exact heavy_mem_arrival hz hj (lt_of_not_ge (Finset.mem_filter.mp he).2)
      · intro e he f hf h
        obtain ⟨_, _, j, _, hj⟩ := (mem_heavyWinners.mp (Finset.mem_filter.mp he).1).1
        obtain ⟨_, _, k, _, hk⟩ := (mem_heavyWinners.mp (Finset.mem_filter.mp hf).1).1
        exact winning_snd_injective hj hk h
    have hCard := (Finset.card_filter_add_card_filter_not (s := S) low).symm.trans_le
      (Nat.add_le_add hLow hHigh)
    rw [show S.card = heavyInteriorCount ω o m (pc - v) from heavyWinners_card ..] at hCard
    change (heavyInteriorCount ω o m (pc - v) : ℝ) ≤
      (eventCount I E ω : ℝ) + (eventCount D (arrival o u) ω : ℝ)
    exact_mod_cast hCard
  have hLInt : Integrable L μ := integrable_filter_card I E hE
  have hHInt : Integrable H μ := integrable_filter_card D (arrival o u) (fun z _ => measurable_arrival o u z)
  rw [integral_add (integrable_const _) (heavy_count_integrable o m _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hHeavy : (∫ ω, (heavyInteriorCount ω o m (pc - v) : ℝ) ∂μ) ≤
      ∫ ω, L ω + H ω ∂μ :=
    integral_mono (heavy_count_integrable o m (pc - v)) (hLInt.add hHInt) hPoint
  rw [integral_add hLInt hHInt, show (∫ ω, H ω ∂μ) = ∑ z ∈ D, a_b R o u z from
    integral_filter_card D (arrival o u) (fun z _ => measurable_arrival o u z)] at hHeavy
  simpa only [add_assoc] using add_le_add_right (hHeavy.trans (add_le_add_left hL _)) 1

private theorem expected_count (mf : MeanField d R) (moments : paperPropExactMoment) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Finset (Site d)) (o : D) (m : ℕ), 1 ≤ m →
      ∀ v : ℝ, 0 ≤ v → v ≤ (spreadPc d R : ℝ) / 2 →
        (∫ ω, (1 + (heavyInteriorCount ω o m ((spreadPc d R : ℝ) - v) : ℝ))
          ∂weakExitLaw R D) ≤ C * (Real.sqrt m + v * (m : ℝ)) := by
  let pc : ℝ := spreadPc d R
  have hpc := spreadPc_pos mf
  have hpc₁ := spreadPc_lt_one_of_meanField mf
  let b_max := min (pc / 3) ((1 - pc) / 4)
  have hCut : explorationCutoffBounds d R b_max := by
    refine ⟨lt_min (by positivity) (by linarith only [hpc₁]), ?_, ?_⟩
    · have := min_le_left (pc / 3) ((1 - pc) / 4)
      linarith only [this, hpc]
    · have := min_le_right (pc / 3) ((1 - pc) / 4)
      linarith only [this, hpc₁]
  obtain ⟨h, hh, hhMax, _, _, _, _, hVolume⟩ := moments d R mf b_max hCut
  have hTop : pc + 2 * h < 1 := (add_le_add_right (mul_le_mul_of_nonneg_left hhMax (by norm_num)) pc).trans_lt hCut.2.2
  obtain ⟨M, hM, hMoment⟩ := hVolume 1 le_rfl
  obtain ⟨K, hK, hArrivals⟩ := high_arrivals mf hh hTop ⟨M, hM, fun D o b hb hbH => by
    simpa [Real.rpow_neg hb.le, Real.rpow_two, div_eq_mul_inv] using hMoment D o b hb hbH⟩
  let Δ : ℝ := ((2 * R + 1) ^ d : ℕ)
  let C := 1 + Δ + K * (h⁻¹ + 1)
  have hΔ : 0 ≤ Δ := Nat.cast_nonneg _
  refine ⟨C, by dsimp [C]; positivity, fun D o m hm v hv hvPc => ?_⟩
  let t := Real.sqrt m
  have ht : 1 ≤ t := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m by exact_mod_cast hm)
  have htPos : 0 < t := zero_lt_one.trans_le ht
  have hSquare : t ^ (2 : ℕ) = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  let u := (h⁻¹ + t)⁻¹
  have hu : 0 < u := by dsimp [u]; positivity
  have huH : u ≤ h := by
    dsimp only [u]
    rw [inv_le_comm₀ (by positivity) hh]
    exact le_add_of_nonneg_right htPos.le
  have huT : u ≤ t⁻¹ :=
    (inv_le_inv₀ (by positivity) htPos).mpr (le_add_of_nonneg_left (by positivity))
  have hLength : (m : ℝ) * u ≤ t := by
    calc
      _ ≤ (m : ℝ) * t⁻¹ := mul_le_mul_of_nonneg_left huT (Nat.cast_nonneg _)
      _ = t := by rw [← hSquare]; field_simp
  have hInv : K / u ≤ K * (h⁻¹ + 1) * t := by
    rw [show K / u = K * (h⁻¹ + t) by simp [u, div_eq_mul_inv], mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    nlinarith only [mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr ht)]
  calc
    _ ≤ 1 + Δ * (m : ℝ) * (v + u) + ∑ z ∈ D, a_b R o u z :=
      prefix_count_le o m hm hv hvPc hu (by linarith only [hTop, huH, hh])
    _ ≤ t + Δ * (v * (m : ℝ) + t) + K * (h⁻¹ + 1) * t := by
      have hBand : Δ * (m : ℝ) * (v + u) ≤ Δ * (v * (m : ℝ) + t) := by
        rw [mul_assoc, mul_add, mul_comm (m : ℝ) v]
        exact mul_le_mul_of_nonneg_left (add_le_add_right hLength _) hΔ
      exact add_le_add (add_le_add ht hBand) ((hArrivals D o u hu huH).trans hInv)
    _ ≤ C * (t + v * (m : ℝ)) := by
      have hScale : t ≤ t + v * (m : ℝ) := le_add_of_nonneg_right (by positivity)
      dsimp only [C]
      rw [add_mul, add_mul, one_mul, add_comm t (v * (m : ℝ))] at *
      exact add_le_add (add_le_add hScale le_rfl) (mul_le_mul_of_nonneg_left hScale (by positivity))

private def testedStep (ω : WeakExitWgt R D) (o : D) (m : ℕ) (q : ℝ) (x y : Site d) : Prop :=
  ((x, y) ∈ interiorWinningEdges ω o m ∨ (y, x) ∈ interiorWinningEdges ω o m) ∧
    spreadOpened (weakExitExtend ω) q x y

private theorem step_endpoints {ω : WeakExitWgt R D} {o : D} {m : ℕ} {q : ℝ} {x y : Site d}
    (h : testedStep ω o m q x y) :
    (x ∈ D ∧ ∃ n < m, weakPrimAt ω o n = some x) ∧
      (y ∈ D ∧ ∃ n < m, weakPrimAt ω o n = some y) := by
  have endpoints {u v : Site d} (he : (u, v) ∈ interiorWinningEdges ω o m) :
      (u ∈ D ∧ ∃ n < m, weakPrimAt ω o n = some u) ∧
        (v ∈ D ∧ ∃ n < m, weakPrimAt ω o n = some v) := by
    obtain ⟨hu, hv, j, hj, he⟩ := he
    obtain ⟨i, hi, hAt⟩ := (mem_weakPrimVisited_iff ω o u j).mp (weakPrimEdge_minimizes he).1.2.1
    exact ⟨⟨hu, i, by omega, hAt⟩, ⟨hv, j + 1, hj, at_succ_iff.mpr ⟨u, he⟩⟩⟩
  exact h.1.elim endpoints fun h' => (endpoints h').symm

private theorem path_endpoints {ω : WeakExitWgt R D} {o : D} {m : ℕ} {q : ℝ} {x y : Site d}
    (path : Relation.ReflTransGen (testedStep ω o m q) x y) :
    x = y ∨ (x ∈ D ∧ ∃ n < m, weakPrimAt ω o n = some x) ∧
      (y ∈ D ∧ ∃ n < m, weakPrimAt ω o n = some y) := by
  induction path with
  | refl => exact Or.inl rfl
  | tail _ he ih =>
    obtain ⟨hu, hv⟩ := step_endpoints he
    exact Or.inr ⟨ih.elim (fun h => h ▸ hu) And.left, hv⟩

/-- A heavy winning edge rules out any open path from earlier visits to
the new entrance, since such a path would cross the current frontier. -/
private theorem open_entrances_agree {ω : WeakExitWgt R D} {o : D} {q : ℝ}
    {x y : Site d} {i j : ℕ} (hi : entersAt ω o q (D : Set (Site d)) x i)
    (hj : entersAt ω o q (D : Set (Site d)) y j)
    (path : Relation.ReflTransGen (spreadOpened (weakExitExtend ω) q) x y) :
    x = y ∧ i = j := by
  have noLater {a b : Site d} {n k : ℕ} (hn : entersAt ω o q (D : Set (Site d)) a n)
      (hk : entersAt ω o q (D : Set (Site d)) b k)
      (hp : Relation.ReflTransGen (spreadOpened (weakExitExtend ω) q) a b) : k ≤ n := by
    by_contra! hlt
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨u, hu, hHeavy⟩ := hk
      have hWin := weakPrimEdge_minimizes hu
      have ha : a ∈ weakPrimVisited ω o k :=
        (mem_weakPrimVisited_iff ω o a k).mpr ⟨n, by omega, entersAt_visit hn⟩
      obtain ⟨v, hv, w, hw, he, _⟩ := path_crosses hp ha hWin.1.2.2.1
      exact (hHeavy.resolve_left (fun hout => hout (hWin.1.1 hWin.1.2.1))).not_ge
        ((hWin.2 v w hv hw he.1).trans he.2)
  let : Std.Symm (spreadOpened (weakExitExtend ω) q) := ⟨fun _ _ => spreadOpened_symm⟩
  have hij : i = j := le_antisymm (noLater hj hi (symm path)) (noLater hi hj path)
  exact ⟨Option.some.inj ((entersAt_visit hi).symm.trans (hij ▸ entersAt_visit hj)), hij⟩

private def prefixEntranceRecord (o : D) (m : ℕ) (q : ℝ) (z : Site d) (P : Finset (Site d)) :
    Set (WeakExitWgt R D) :=
  {ω | ∃ n < m, priorSites ω o n = P ∧ entersAt ω o q (D : Set (Site d)) z n}

private theorem measurable_prefixEntranceRecord (o : D) (m : ℕ) (q : ℝ)
    (z : Site d) (P : Finset (Site d)) :
    MeasurableSet (prefixEntranceRecord (R := R) o m q z P) := by
  refine (Measurable.exists fun n => measurable_const.and ?_).setOf
  cases n with
  | zero =>
    change Measurable (fun _ : WeakExitWgt R D => (∅ : Finset (Site d)) = P ∧ z = o.val)
    exact measurable_const
  | succ n =>
    exact ((measurable_visited o n).eq_const P).and (.exists fun u =>
      ((measurable_winner o n).eq_const (some (u, z))).and
        (measurable_const.or (measurable_const.lt (measurable_weakWeight u z))))

private theorem prefixEntranceRecord_stable {ω η : WeakExitWgt R D} {o : D}
    {m : ℕ} {q : ℝ} {z : Site d} {P : Finset (Site d)} (hP : P ⊆ D)
    (hEq : EqOn ω η {e | e.val ∈ (cubeBonds R ((D : Set (Site d)) \ (P : Set (Site d))))ᶜ})
    (h : ω ∈ prefixEntranceRecord o m q z P) : η ∈ prefixEntranceRecord o m q z P := by
  obtain ⟨n, hn, hSeen, hEnter⟩ := h
  refine ⟨n, hn, ?_⟩
  cases n with
  | zero => exact ⟨hSeen, hEnter⟩
  | succ n =>
    have hWeight u (hu : u ∈ weakPrimVisited ω o n) v (ha : spreadAdj R u v) :
        spreadWeight (weakExitExtend ω) u v = spreadWeight (weakExitExtend η) u v := by
      have huP : u ∈ P := hSeen ▸ hu
      exact weakWeight_eq_of_eqOn hEq (hP huP) ha
        (fun h => (h u (Sym2.mem_mk_left u v)).2 huP)
    obtain ⟨hVisits, hEdge⟩ := history_congr o n hWeight
    obtain ⟨u, hu, hHeavy⟩ := hEnter
    have hWin := (weakPrimEdge_minimizes hu).1
    exact ⟨hVisits.symm.trans hSeen, u, hEdge.symm.trans hu,
      hHeavy.imp_right ((hWeight u hWin.2.1 z hWin.2.2.2) ▸ ·)⟩

private def restrictedArm (A : Set (Site d)) (q : ℝ) (z : Site d) (r : ℝ) :
    Set (WeakExitWgt R D) :=
  {ω | ∃ y, r ≤ (rad (y - z) : ℝ) ∧ ω ∈ connection A q z y}

private theorem measurable_restrictedArm (A : Set (Site d)) (q : ℝ) (z : Site d) (r : ℝ) :
    MeasurableSet (restrictedArm (R := R) (D := D) A q z r) :=
  (Measurable.exists fun y => measurable_const.and
    (measurableSet_setOfPred.mp (measurable_connection A q z y))).setOf

private theorem one_arm_of_inputs (inputs : paperLemPercolationInputs) (mf : MeanField d R) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ (D : Finset (Site d))
      (A : Set (Site d)), A ⊆ (D : Set (Site d)) → ∀ (z : Site d) (v s : ℝ),
      0 ≤ v → v ≤ (spreadPc d R : ℝ) / 2 → 2 ≤ s →
      (weakExitLaw R D).real (restrictedArm A ((spreadPc d R : ℝ) - v) z (s / 2)) ≤
        C * s ^ (-2 : ℤ) * Real.exp (-c * s * Real.sqrt v) := by
  obtain ⟨c, hc, B, hB, hArm, _, _⟩ := inputs d R mf
  let t := 8 * (R : ℝ) + 8
  let C := 16 * B + t ^ (2 : ℕ) * Real.exp ((c / 4) * t)
  refine ⟨c / 4, by positivity, C, by dsimp [C]; positivity, fun D A hA z v s hv hvPc hs => ?_⟩
  let q := (spreadPc d R : ℝ) - v
  have hsPos : 0 < s := by linarith only [hs]
  have hPow (x : ℝ) : x ^ (-2 : ℤ) = (x ^ (2 : ℕ))⁻¹ := by rw [zpow_neg]; rfl
  by_cases hLarge : t ≤ s
  · have hr : 2 * (R : ℝ) + 2 ≤ s / 4 := by linarith only [hLarge]
    rw [← weakLabels_map D, map_measureReal_apply (measurable_weakLabels D) (measurable_restrictedArm A q z _)]
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((hArm v (s / 4) z hv hvPc hr).trans ?_)
    · rintro ω ⟨y, hy, hzA, _, hPath⟩
      have hOpen : Relation.ReflTransGen (spreadOpened ω q) z y := by
        refine Relation.ReflTransGen.mono (fun u w h => ?_) z y hPath
        obtain ⟨hu, hw, ha, hle⟩ := h
        refine ⟨ha, ?_⟩
        have hWeight : spreadWeight (weakExitExtend (weakLabels D ω)) u w = spreadWeight ω u w := by
          rw [weakLabels_weight ω (hA hu) ha, spreadWeight_eq_label _ ha, spreadWeight_eq_label _ ha]
          simp only [resampleLabels, weakThreshold_edge (D : Set (Site d)) (hA hu) ha,
            ite_eq_left (hA hw), Icc.convexComb_zero_one]
        exact hWeight ▸ hle
      have hz : z ∈ box z ⌊s / 4⌋₊ := by simp [box, rad]
      have hyOut : y ∉ box z ⌊s / 4⌋₊ := by
        intro hyIn
        have hNat : rad (y - z) ≤ ⌊s / 4⌋₊ := hyIn
        have hFloor : (rad (y - z) : ℝ) ≤ s / 4 :=
          (Nat.cast_le.mpr hNat).trans (Nat.floor_le (by positivity))
        linarith only [hFloor, hy, hs]
      obtain ⟨a, ha, b, hb, he, hp⟩ := path_crosses hOpen hz hyOut
      exact ⟨a, ⟨ha, b, hb, he.1⟩, hp⟩
    · have hFactor : B * (s / 4) ^ (-2 : ℤ) = 16 * B * s ^ (-2 : ℤ) := by
        rw [hPow, hPow]; field_simp; norm_num
      rw [hFactor, show -c * (s / 4) * Real.sqrt v = -(c / 4) * s * Real.sqrt v by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity : 0 ≤ t ^ (2 : ℕ) * Real.exp ((c / 4) * t)))
        (by positivity)) (Real.exp_pos _).le
  · have hsT : s ≤ t := (lt_of_not_ge hLarge).le
    have hv₁ : Real.sqrt v ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith only [hvPc, (spreadPc d R).property.2])
    have hExp : (c / 4) * s * Real.sqrt v ≤ (c / 4) * t := by
      calc
        _ ≤ (c / 4) * s * 1 := mul_le_mul_of_nonneg_left hv₁ (by positivity)
        _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsT (by positivity : 0 ≤ c / 4)
    have hMul : s ^ (2 : ℕ) * Real.exp ((c / 4) * s * Real.sqrt v) ≤ C :=
      (mul_le_mul (pow_le_pow_left₀ hsPos.le hsT 2) (Real.exp_le_exp.mpr hExp)
        (Real.exp_pos _).le (by positivity)).trans (le_add_of_nonneg_left (by positivity))
    refine measureReal_le_one.trans ?_
    rw [hPow, show -(c / 4) * s * Real.sqrt v = -((c / 4) * s * Real.sqrt v) by ring,
      Real.exp_neg, mul_assoc, ← mul_inv]
    exact (le_div_iff₀ (by positivity : 0 < s ^ (2 : ℕ) *
      Real.exp ((c / 4) * s * Real.sqrt v))).mpr (by simpa only [one_mul] using hMul)

private theorem diameter_has_test {ω : WeakExitWgt R D} {o : D} {m : ℕ} {q s : ℝ}
    (hs : 0 < s) (h : testedClusterDiameter ω o m q s) :
    ∃ z ∈ D, ∃ P : ↥D.powerset, ω ∈ prefixEntranceRecord o m q z P.val ∧
      ω ∈ restrictedArm ((D : Set (Site d)) \ (P.val : Set (Site d))) q z (s / 2) := by
  obtain ⟨x, y, hDist, hp⟩ := h
  have hPath : Relation.ReflTransGen (testedStep ω o m q) x y := hp
  obtain ⟨⟨hx, i, hi, hAtX⟩, ⟨hy, j, hj, hAtY⟩⟩ := (path_endpoints hPath).resolve_left (by
    rintro rfl
    rw [sub_self, WP2.ModelChecks.rad_eq_norm, norm_zero] at hDist
    linarith only [hDist, hs])
  obtain ⟨n, hn, z, hEnter, hX⟩ := visit_has_entrance ω o q (D : Set (Site d)) i x hx hAtX
  obtain ⟨k, hk, w, hEnter', hY⟩ := visit_has_entrance ω o q (D : Set (Site d)) j y hy hAtY
  have hf (a b : Site d) (P : Finset (Site d))
      (h : connectedIn ((D : Set (Site d)) \ (P : Set (Site d)))
        (spreadOpened (weakExitExtend ω) q) a b) :
      Relation.ReflTransGen (spreadOpened (weakExitExtend ω) q) a b :=
    Relation.ReflTransGen.mono (fun _ _ he => he.2.2) a b h.2.2
  let : Std.Symm (spreadOpened (weakExitExtend ω) q) := ⟨fun _ _ => spreadOpened_symm⟩
  have hZW := ((hf z x _ hX).trans (Relation.ReflTransGen.mono (fun _ _ h => h.2) x y hPath)).trans
    (symm (hf w y _ hY))
  obtain ⟨hZW', hTime⟩ := open_entrances_agree hEnter hEnter' hZW
  subst w
  subst k
  let P : ↥D.powerset := ⟨priorSites ω o n, Finset.mem_powerset.mpr (entersAt_prior_subset hEnter)⟩
  refine ⟨z, hX.1.1, P, ⟨n, hn.trans_lt hi, rfl, hEnter⟩, ?_⟩
  by_cases hFar : s / 2 ≤ (rad (x - z) : ℝ)
  · exact ⟨x, hFar, hX⟩
  have hTriangle := rad_triangle x z y
  rw [rad_sub_rev z y] at hTriangle
  exact ⟨y, by linarith only [hDist, hTriangle, lt_of_not_ge hFar], hY⟩

private theorem diameter_probability_le (o : D) (m : ℕ) (q s : ℝ) (hs : 0 < s) {a : ℝ}
    (ha : 0 ≤ a)
    (hArm : ∀ (A : Set (Site d)), A ⊆ (D : Set (Site d)) → ∀ z : Site d,
      (weakExitLaw R D).real (restrictedArm A q z (s / 2)) ≤ a) :
    (weakExitLaw R D).real {ω | testedClusterDiameter ω o m q s} ≤
      a * (∫ ω, (1 + (heavyInteriorCount ω o m q : ℝ)) ∂weakExitLaw R D) := by
  let μ := weakExitLaw R D
  let E (z : Site d) (P : ↥D.powerset) := prefixEntranceRecord (R := R) o m q z P.val
  let A (P : ↥D.powerset) := (D : Set (Site d)) \ (P.val : Set (Site d))
  let T (z : Site d) (P : ↥D.powerset) := restrictedArm (R := R) (D := D) (A P) q z (s / 2)
  let start (z : Site d) : Set (WeakExitWgt R D) := {ω | z = o.val} ∪ prefixHeavy o m q z
  have hTest z : μ.real (⋃ P, E z P ∩ T z P) ≤ a * μ.real (start z) := by
    have hE P : MeasurableSet (E z P) := measurable_prefixEntranceRecord ..
    have hDis : Pairwise fun P P' => Disjoint (E z P) (E z P') := by
      intro P P' hne
      refine Set.disjoint_left.mpr ?_
      rintro ω ⟨i, _, hi, hEnter⟩ ⟨j, _, hj, hEnter'⟩
      rw [← at_time_unique (entersAt_visit hEnter) (entersAt_visit hEnter')] at hj
      exact hne (Subtype.ext (hi.symm.trans hj))
    have hSub : (⋃ P, E z P) ⊆ start z := by
      intro ω hω
      obtain ⟨P, n, hn, _, he⟩ := mem_iUnion.mp hω
      cases n with
      | zero => exact Or.inl he
      | succ n =>
        obtain ⟨u, hu, hHeavy⟩ := he
        have hWin := (weakPrimEdge_minimizes hu).1
        exact Or.inr ⟨n, hn, u, hu, hHeavy.resolve_left (fun h => h (hWin.1 hWin.2.1))⟩
    have hEach P : μ.real (E z P ∩ T z P) ≤ a * μ.real (E z P) := by
      rw [weakExit_real_inter (E := (cubeBonds R (A P))ᶜ) (F := cubeBonds R (A P)) disjoint_compl_left
        (hE P) (measurable_restrictedArm ..)
        (fun _ _ h => prefixEntranceRecord_stable (Finset.mem_powerset.mp P.property) h)
        (fun ω η h hω => by
          obtain ⟨y, hy, hp⟩ := hω
          refine ⟨y, hy, connection_congr (fun u hu v hv ha => ?_) hp⟩
          refine weakWeight_eq_of_eqOn h hu.1 ha ?_
          intro x hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact hu
          · exact hv), mul_comm]
      exact mul_le_mul_of_nonneg_right (hArm (A P) sdiff_subset z) measureReal_nonneg
    calc
      _ ≤ ∑ P, μ.real (E z P ∩ T z P) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ P, a * μ.real (E z P) := Finset.sum_le_sum fun P _ => hEach P
      _ = a * μ.real (⋃ P, E z P) := by
        rw [measureReal_iUnion_fintype hDis hE (fun _ => measure_ne_top μ _), Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono hSub (measure_ne_top μ _)) ha
  have hCover : {ω | testedClusterDiameter ω o m q s} ⊆ ⋃ z ∈ D, ⋃ P, E z P ∩ T z P := by
    intro ω hω
    obtain ⟨z, hz, P, hE, hT⟩ := diameter_has_test hs hω
    exact mem_iUnion₂.mpr ⟨z, hz, mem_iUnion.mpr ⟨P, hE, hT⟩⟩
  have hSeed : ∑ z ∈ D, μ.real {ω | z = o.val} = 1 := by
    have hProb (z : Site d) : μ.real {ω | z = o.val} = if z = o.val then 1 else 0 := by
      by_cases h : z = o.val <;> simp [h]
    simp [hProb, o.property]
  calc
    _ ≤ μ.real (⋃ z ∈ D, ⋃ P, E z P ∩ T z P) := measureReal_mono hCover (measure_ne_top μ _)
    _ ≤ ∑ z ∈ D, μ.real (⋃ P, E z P ∩ T z P) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ z ∈ D, a * (μ.real {ω | z = o.val} + μ.real (prefixHeavy o m q z)) :=
      Finset.sum_le_sum fun z _ => (hTest z).trans (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) ha)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hSeed, ← integral_filter_card D _ (fun z _ =>
        measurable_prefixHeavy o m q z)]
      simp only [eventCount, prefixHeavy_card, integral_add (integrable_const _) (heavy_count_integrable o m q),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      rfl

/-- The count and one-arm tail in lines 1644–1647. The arrival sum uses
the first moment from Proposition 22 at lines 1657–1659. -/
theorem clusterTests_count_of_inputs (inputs : paperLemPercolationInputs)
    (moments : paperPropExactMoment) (d R : ℕ) (mf : MeanField d R) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ D : Finset (Site d), ∀ (o : D), ∀ m : ℕ, 1 ≤ m →
        ∀ v : ℝ, 0 ≤ v → v ≤ (spreadPc d R : ℝ) / 2 →
          let q := (spreadPc d R : ℝ) - v
          let scale := Real.sqrt m + v * (m : ℝ)
          (∫ ω, (1 + (heavyInteriorCount ω o m q : ℝ)) ∂weakExitLaw R D) ≤ C * scale ∧
          (∀ s : ℝ, 2 ≤ s → (weakExitLaw R D).real {ω | testedClusterDiameter ω o m q s}
            ≤ C * scale * s ^ (-2 : ℤ) * Real.exp (-c * s * Real.sqrt v)) := by
  obtain ⟨B, hB, hCount⟩ := expected_count mf moments
  obtain ⟨c, hc, A, hA, hArm⟩ := one_arm_of_inputs inputs mf
  refine ⟨c, hc, B + A * B, by positivity, fun D o m hm v hv hvPc => ?_⟩
  have hScale : 0 ≤ Real.sqrt m + v * (m : ℝ) := by positivity
  refine ⟨(hCount D o m hm v hv hvPc).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hScale), fun s hs => ?_⟩
  let a := A * s ^ (-2 : ℤ) * Real.exp (-c * s * Real.sqrt v)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  calc
    _ ≤ a * _ := diameter_probability_le o m _ s (by linarith only [hs]) ha
      (fun U hU z => hArm D U hU z v s hv hvPc hs)
    _ ≤ a * (B * (Real.sqrt m + v * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left (hCount D o m hm v hv hvPc) ha
    _ = A * B * (Real.sqrt m + v * (m : ℝ)) * s ^ (-2 : ℤ) *
        Real.exp (-c * s * Real.sqrt v) := by dsimp only [a]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) hScale) (by positivity)) (by positivity)

section TiltLikelihood

open ProbabilityTheory
open scoped ENNReal

private theorem pi_density {ι : Type*} [Fintype ι] (μ : ι → Measure unitInterval)
    [∀ i, IsProbabilityMeasure (μ i)] (f : ι → unitInterval → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, IsProbabilityMeasure ((μ i).withDensity (f i))] :
    (Measure.pi fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun ω => ∏ i, f i (ω i)) := by
  refine Measure.pi_eq fun B hB => ?_
  have hBox := MeasurableSet.univ_pi hB
  rw [withDensity_apply _ hBox, ← lintegral_indicator hBox, ← Measure.infinitePi_eq_pi]
  have hPoint (x : ι → unitInterval) :
      (univ.pi B).indicator (fun ω => ∏ i, f i (ω i)) x =
        ∏ i, (B i).indicator (f i) (x i) := by
    by_cases hx : x ∈ univ.pi B
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (mem_univ i)) _).symm
    · have hOutside : ∃ i, x i ∉ B i := by simpa using hx
      obtain ⟨i, hi⟩ := hOutside
      rw [Set.indicator_of_notMem hx]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [hPoint]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
    (iIndepFun_infinitePi (P := μ) (X := fun i => (B i).indicator (f i))
      (fun i => (hf i).indicator (hB i)))
    (fun i => ((hf i).indicator (hB i)).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← lintegral_map ((hf i).indicator (hB i)) (measurable_pi_apply i),
    Measure.infinitePi_map_eval, lintegral_indicator (hB i), ← withDensity_apply _ (hB i)]

private theorem density_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω]
    (μ κ : Measure Ω) [IsProbabilityMeasure κ] (E : Set Ω) (hE : MeasurableSet E)
    (f : Ω → ℝ≥0∞) (hf : Measurable f) {z : ℝ} (hz : 0 ≤ z)
    (hSecond : (∫⁻ x in E, f x ^ (2 : ℕ) ∂μ) = ENNReal.ofReal z * κ E)
    [IsFiniteMeasure μ] :
    (μ.withDensity f).real E ≤ Real.sqrt (z * κ.real E) * Real.sqrt (μ.real E) := by
  have hConj : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have hCS : (μ.withDensity f) E ≤
      (ENNReal.ofReal z * κ E) ^ ((2 : ℝ)⁻¹) * (μ E) ^ ((2 : ℝ)⁻¹) := by
    rw [withDensity_apply _ hE, ← hSecond]
    simpa only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, setLIntegral_one, one_div] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict E) hConj hf.aemeasurable
        (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  have hReal := ENNReal.toReal_mono (by finiteness) hCS
  simpa only [Measure.real, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hz, Real.sqrt_eq_rpow, one_div] using hReal

private theorem measurable_record_projection {ι : Type*} (S : Finset ι)
    {E : Set (ι → unitInterval)} (hE : MeasurableSet E)
    (hStable : ∀ ⦃ω η⦄, EqOn ω η (S : Set ι) → ω ∈ E → η ∈ E) :
    ∃ E' : Set (S → unitInterval), MeasurableSet E' ∧ E = S.restrict ⁻¹' E' := by
  let fill (ξ : S → unitInterval) (i : ι) := if hi : i ∈ S then ξ ⟨i, hi⟩ else 0
  have hFill : Measurable fill := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ S
    · simpa only [fill, dite_eq_left hi] using (measurable_pi_apply (⟨i, hi⟩ : S) :
        Measurable (fun ξ : S → unitInterval => ξ ⟨i, hi⟩))
    · simpa only [fill, dite_eq_right hi] using
        (measurable_const : Measurable (fun _ : S → unitInterval => (0 : unitInterval)))
  refine ⟨fill ⁻¹' E, hFill hE, ?_⟩
  ext ω
  have hAgree : EqOn ω (fill (S.restrict ω)) (S : Set ι) := by
    intro i hi
    have hi' : i ∈ S := hi
    simp only [fill, dite_eq_left hi']
    rfl
  exact ⟨hStable hAgree, hStable hAgree.symm⟩

private def squaredRatio {ι : Type*} (r : ι → unitInterval → ℝ≥0∞) (z : ι → ℝ)
    (i : ι) (x : unitInterval) : ℝ≥0∞ :=
  (ENNReal.ofReal (z i))⁻¹ * r i x ^ (2 : ℕ)

private theorem squared_law_probability {ι : Type*} (ν : ι → Measure unitInterval)
    (r : ι → unitInterval → ℝ≥0∞) (hr : ∀ i, Measurable (r i))
    (z : ι → ℝ) (hz : ∀ i, 0 < z i)
    (hMoment : ∀ i, (∫⁻ x, r i x ^ (2 : ℕ) ∂ν i) = ENNReal.ofReal (z i)) (i : ι) :
    IsProbabilityMeasure ((ν i).withDensity (squaredRatio r z i)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [squaredRatio, lintegral_const_mul _ ((hr i).pow_const (2 : ℕ)), hMoment]
  exact ENNReal.inv_mul_cancel (by simp [hz i]) ENNReal.ofReal_ne_top

/-- On a fixed record cylinder, only the queried coordinates contribute to
the likelihood. Its unnormalized second moment is the cylinder mass under
the product of the normalized squared marginal densities (lines 1701–1710). -/
private theorem cylinder_likelihood {ι : Type*} (ν₀ ν : ι → Measure unitInterval)
    [∀ i, IsProbabilityMeasure (ν₀ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (r : ι → unitInterval → ℝ≥0∞) (hr : ∀ i, Measurable (r i))
    (hRatio : ∀ i, (ν i).withDensity (r i) = ν₀ i)
    (z : ι → ℝ) (hz : ∀ i, 0 < z i)
    (hMoment : ∀ i, (∫⁻ x, r i x ^ (2 : ℕ) ∂ν i) = ENNReal.ofReal (z i))
    (S : Finset ι) {E : Set (ι → unitInterval)} (hE : MeasurableSet E)
    (hStable : ∀ ⦃ω η⦄, EqOn ω η (S : Set ι) → ω ∈ E → η ∈ E) :
    let κ i := (ν i).withDensity (squaredRatio r z i)
    (Measure.infinitePi ν₀).real E ≤
      Real.sqrt ((∏ i : S, z i.val) * (Measure.infinitePi κ).real E) *
        Real.sqrt ((Measure.infinitePi ν).real E) := by
  let κ i := (ν i).withDensity (squaredRatio r z i)
  let : ∀ i, IsProbabilityMeasure (κ i) := squared_law_probability ν r hr z hz hMoment
  let (i : S) : IsProbabilityMeasure ((ν i.val).withDensity (r i.val)) := by
    rw [hRatio]; infer_instance
  obtain ⟨T, hT, hCyl⟩ := measurable_record_projection S hE hStable
  have hProj (m : ι → Measure unitInterval) [∀ i, IsProbabilityMeasure (m i)] :
      (Measure.infinitePi m).real E = (Measure.pi fun i : S => m i.val).real T := by
    rw [hCyl, ← map_measureReal_apply (Finset.measurable_restrict S) hT, Measure.infinitePi_map_restrict]
  let f (ω : S → unitInterval) := ∏ i : S, r i.val (ω i)
  let g (ω : S → unitInterval) := ∏ i : S, squaredRatio r z i.val (ω i)
  let μ := Measure.pi fun i : S => ν i.val
  have hf : Measurable f := Finset.measurable_prod _ fun i _ => (hr i.val).comp (measurable_pi_apply i)
  have hgMarg i : Measurable (squaredRatio r z i) :=
    measurable_const.mul ((hr i).pow_const (2 : ℕ))
  have hg : Measurable g := Finset.measurable_prod _ fun i _ => (hgMarg i.val).comp (measurable_pi_apply i)
  have hOriginal : μ.withDensity f = Measure.pi (fun i : S => ν₀ i.val) := by
    rw [← pi_density (fun i : S => ν i.val) (fun i : S => r i.val) (fun i => hr i.val)]
    simp_rw [hRatio]
  have hSquared : μ.withDensity g = Measure.pi (fun i : S => κ i.val) :=
    (pi_density (fun i : S => ν i.val) (fun i : S => squaredRatio r z i.val)
      (fun i => hgMarg i.val)).symm
  have hFactor (ω : S → unitInterval) : f ω ^ (2 : ℕ) = ENNReal.ofReal (∏ i : S, z i.val) * g ω := by
    dsimp only [f, g]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (hz i.val).le), ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [squaredRatio, ← mul_assoc, ENNReal.mul_inv_cancel (by simp [hz i.val]) ENNReal.ofReal_ne_top,
      one_mul]
  have hIntegral : (∫⁻ ω in T, f ω ^ (2 : ℕ) ∂μ) =
      ENNReal.ofReal (∏ i : S, z i.val) * (Measure.pi fun i : S => κ i.val) T := by
    rw [← hSquared, withDensity_apply _ hT, lintegral_congr hFactor, lintegral_const_mul _ hg]
  change (Measure.infinitePi ν₀).real E ≤
    Real.sqrt ((∏ i : S, z i.val) * (Measure.infinitePi κ).real E) *
      Real.sqrt ((Measure.infinitePi ν).real E)
  rw [hProj ν₀, hProj κ, hProj ν, ← hOriginal]
  exact density_cauchy_schwarz μ _ T hT f hf (Finset.prod_nonneg fun i _ => (hz i.val).le) hIntegral

/-- The inspection records partition the event. A second Cauchy–Schwarz
across the records uses at most one unit of mass of the squared law. -/
private theorem record_likelihood {ι J : Type*} [Fintype J] (ν₀ ν : ι → Measure unitInterval)
    [∀ i, IsProbabilityMeasure (ν₀ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (r : ι → unitInterval → ℝ≥0∞) (hr : ∀ i, Measurable (r i))
    (hRatio : ∀ i, (ν i).withDensity (r i) = ν₀ i)
    (z : ι → ℝ) (hz : ∀ i, 0 < z i)
    (hMoment : ∀ i, (∫⁻ x, r i x ^ (2 : ℕ) ∂ν i) = ENNReal.ofReal (z i))
    {Z : ℝ} (hZ : 1 ≤ Z) (hCap : ∀ i, z i ≤ Z)
    (N : ℕ) (S : J → Finset ι) (hCard : ∀ j, (S j).card ≤ N)
    (E : J → Set (ι → unitInterval)) (hE : ∀ j, MeasurableSet (E j))
    (hStable : ∀ j ⦃ω η⦄, EqOn ω η (S j : Set ι) → ω ∈ E j → η ∈ E j)
    (hDis : Pairwise fun i j => Disjoint (E i) (E j)) :
    (Measure.infinitePi ν₀).real (⋃ j, E j) ≤
      Real.sqrt (Z ^ N) * Real.sqrt ((Measure.infinitePi ν).real (⋃ j, E j)) := by
  let κ i := (ν i).withDensity (squaredRatio r z i)
  let : ∀ i, IsProbabilityMeasure (κ i) := squared_law_probability ν r hr z hz hMoment
  let K j := (Measure.infinitePi κ).real (E j)
  let T j := (Measure.infinitePi ν).real (E j)
  have hEach j : (Measure.infinitePi ν₀).real (E j) ≤
      Real.sqrt (Z ^ N) * (Real.sqrt (K j) * Real.sqrt (T j)) := by
    have hProd : (∏ i : S j, z i.val) ≤ Z ^ N := by
      calc
        _ ≤ ∏ _i : S j, Z := Finset.prod_le_prod₀ (fun i _ => (hz i.val).le) (fun i _ => hCap i.val)
        _ = Z ^ (S j).card := by simp
        _ ≤ _ := pow_le_pow_right₀ hZ (hCard j)
    calc
      _ ≤ Real.sqrt ((∏ i : S j, z i.val) * K j) * Real.sqrt (T j) :=
        cylinder_likelihood ν₀ ν r hr hRatio z hz hMoment (S j) (hE j) (hStable j)
      _ ≤ Real.sqrt (Z ^ N * K j) * Real.sqrt (T j) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hProd measureReal_nonneg))
          (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_mul (by positivity), mul_assoc]
  calc
    _ ≤ ∑ j, (Measure.infinitePi ν₀).real (E j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ j, Real.sqrt (Z ^ N) * (Real.sqrt (K j) * Real.sqrt (T j)) :=
      Finset.sum_le_sum fun j _ => hEach j
    _ ≤ Real.sqrt (Z ^ N) * (Real.sqrt (∑ j, K j) * Real.sqrt (∑ j, T j)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Real.sum_sqrt_mul_sqrt_le _ (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg))
        (Real.sqrt_nonneg _)
    _ ≤ _ := by
      dsimp only [K, T]
      rw [← measureReal_iUnion_fintype hDis hE (fun _ => measure_ne_top _ _),
        ← measureReal_iUnion_fintype hDis hE (fun _ => measure_ne_top _ _)]
      have hOne : Real.sqrt ((Measure.infinitePi κ).real (⋃ j, E j)) ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
          (measureReal_le_one (μ := Measure.infinitePi κ) (s := ⋃ j, E j))
      exact mul_le_mul_of_nonneg_left (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)

end TiltLikelihood

section TiltTransport

open scoped ENNReal

private def levelMap (p q : unitInterval) (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (x : unitInterval) : unitInterval := by
  by_cases h : x ≤ p
  · exact ⟨(q : ℝ) * ((x : ℝ) / p), mul_nonneg q.property.1 (div_nonneg x.property.1 hp.le),
      (mul_le_of_le_one_right q.property.1 ((div_le_one hp).mpr h)).trans q.property.2⟩
  · have ht : 0 ≤ ((x : ℝ) - p) / (1 - p) :=
      div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hp₁.le)
    have ht₁ : ((x : ℝ) - p) / (1 - p) ≤ 1 :=
      (div_le_one (sub_pos.mpr hp₁)).mpr (sub_le_sub_right x.property.2 _)
    have hq : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.property.2
    exact ⟨(q : ℝ) + (1 - q) * (((x : ℝ) - p) / (1 - p)),
      add_nonneg q.property.1 (mul_nonneg hq ht), by linarith only [mul_le_of_le_one_right hq ht₁]⟩

private theorem levelMap_low {p q x : unitInterval} {hp : 0 < (p : ℝ)} {hp₁ : (p : ℝ) < 1}
    (h : x ≤ p) : (levelMap p q hp hp₁ x : ℝ) = (q : ℝ) * ((x : ℝ) / p) := by
  simp [levelMap, h]

private theorem levelMap_high {p q x : unitInterval} {hp : 0 < (p : ℝ)} {hp₁ : (p : ℝ) < 1}
    (h : p < x) : (levelMap p q hp hp₁ x : ℝ) = (q : ℝ) + (1 - q) * (((x : ℝ) - p) / (1 - p)) := by
  simp [levelMap, h.not_ge]

private theorem levelMap_at {p q : unitInterval} (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    levelMap p q hp hp₁ p = q := by
  apply Subtype.ext
  rw [levelMap_low le_rfl, div_self hp.ne', mul_one]

private theorem levelMap_strictMono {p q : unitInterval} (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hq : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) : StrictMono (levelMap p q hp hp₁) := by
  intro x y hxy
  change (levelMap p q hp hp₁ x : ℝ) < (levelMap p q hp hp₁ y : ℝ)
  by_cases hy : y ≤ p
  · rw [levelMap_low (hxy.le.trans hy), levelMap_low hy]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hxy hp) hq
  have hy' := lt_of_not_ge hy
  by_cases hx : x ≤ p
  · rw [levelMap_low hx, levelMap_high hy']
    exact (mul_le_of_le_one_right hq.le ((div_le_one hp).mpr hx)).trans_lt
      (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hq₁) (div_pos (sub_pos.mpr hy') (sub_pos.mpr hp₁))))
  rw [levelMap_high (lt_of_not_ge hx), levelMap_high hy']
  have hxy' : (x : ℝ) < (y : ℝ) := hxy
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (sub_lt_sub_right hxy' (p : ℝ)) (sub_pos.mpr hp₁)) (sub_pos.mpr hq₁)) _

private theorem levelMap_le_self {p q : unitInterval} (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hqp : q ≤ p) (x : unitInterval) : levelMap p q hp hp₁ x ≤ x := by
  change (levelMap p q hp hp₁ x : ℝ) ≤ (x : ℝ)
  by_cases hx : x ≤ p
  · rw [levelMap_low hx]
    calc
      _ ≤ (p : ℝ) * ((x : ℝ) / p) := mul_le_mul_of_nonneg_right hqp (div_nonneg x.property.1 hp.le)
      _ = _ := by field_simp
  rw [levelMap_high (lt_of_not_ge hx)]
  let a := ((x : ℝ) - p) / (1 - p)
  have ha : a ≤ 1 := (div_le_one (sub_pos.mpr hp₁)).mpr (sub_le_sub_right x.property.2 _)
  calc
    _ ≤ (p : ℝ) + (1 - p) * a := by
      have h : (q : ℝ) ≤ p := hqp
      change (q : ℝ) + (1 - q) * a ≤ _
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha)]
    _ = _ := by dsimp [a]; field_simp [sub_ne_zero.mpr hp₁.ne']; ring

private theorem levelMap_surjective {p q : unitInterval} (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hq : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) : Function.Surjective (levelMap p q hp hp₁) := by
  intro y
  let x := levelMap q p hq hq₁ y
  refine ⟨x, Subtype.ext ?_⟩
  have hOrder : x ≤ p ↔ y ≤ q := by
    rw [← levelMap_at (q := p) hq hq₁]
    exact (levelMap_strictMono hq hq₁ hp hp₁).le_iff_le
  by_cases hy : y ≤ q
  · rw [levelMap_low (hOrder.mpr hy), show (x : ℝ) = (p : ℝ) * ((y : ℝ) / q) from levelMap_low hy]
    field_simp
  · rw [levelMap_high (lt_of_not_ge fun h => hy (hOrder.mp h)),
      show (x : ℝ) = (p : ℝ) + (1 - p) * (((y : ℝ) - q) / (1 - q)) from levelMap_high (lt_of_not_ge hy)]
    field_simp [sub_ne_zero.mpr hp₁.ne', sub_ne_zero.mpr hq₁.ne']
    ring

private def intervalDensity (p : unitInterval) (low high : ℝ≥0∞) (x : unitInterval) : ℝ≥0∞ :=
  if x ≤ p then low else high

private theorem measurable_intervalDensity (p : unitInterval) (a b : ℝ≥0∞) :
    Measurable (intervalDensity p a b) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private theorem intervalDensity_Iic (p x : unitInterval) (a b : ℝ≥0∞) :
    ((volume : Measure unitInterval).withDensity (intervalDensity p a b)) (Iic x) =
      a * ENNReal.ofReal (min p x : unitInterval) + b * ENNReal.ofReal ((x : ℝ) - p) := by
  have hLow : Iic p ∩ Iic x = Iic (min p x) := by ext u; simp
  have hHigh : (Iic p)ᶜ ∩ Iic x = Ioc p x := by ext u; simp
  rw [withDensity_apply _ measurableSet_Iic]
  change ∫⁻ u in Iic x, (Iic p).piecewise (fun _ => a) (fun _ => b) u ∂volume = _
  rw [lintegral_piecewise measurableSet_Iic, setLIntegral_const, setLIntegral_const,
    Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic.compl,
    hLow, hHigh, unitInterval.volume_Iic, unitInterval.volume_Ioc]

private def tiltedMarginal (p q : unitInterval) : Measure unitInterval :=
  (volume : Measure unitInterval).withDensity
    (intervalDensity p (ENNReal.ofReal ((q : ℝ) / p)) (ENNReal.ofReal ((1 - q) / (1 - p))))

private theorem tiltedMarginal_Iic {p q : unitInterval} (hp : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (x : unitInterval) :
    tiltedMarginal p q (Iic x) = ENNReal.ofReal (levelMap p q hp hp₁ x) := by
  rw [tiltedMarginal, intervalDensity_Iic]
  have hLo := div_nonneg q.property.1 hp.le
  have hHi := div_nonneg (sub_nonneg.mpr q.property.2) (sub_nonneg.mpr hp₁.le)
  by_cases hx : x ≤ p
  · rw [min_eq_right hx, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hx), mul_zero, add_zero,
      levelMap_low hx, ← ENNReal.ofReal_mul hLo]
    congr 1
    ring
  have hx' := lt_of_not_ge hx
  rw [min_eq_left hx'.le, levelMap_high hx', ← ENNReal.ofReal_mul hLo, ← ENNReal.ofReal_mul hHi,
    ← ENNReal.ofReal_add (mul_nonneg hLo p.property.1) (mul_nonneg hHi (sub_nonneg.mpr hx'.le))]
  congr 1
  field_simp

private theorem tiltedMarginal_probability {p q : unitInterval} (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    IsProbabilityMeasure (tiltedMarginal p q) := by
  refine ⟨?_⟩
  have hOne : Iic (1 : unitInterval) = univ := eq_univ_of_forall fun x => x.property.2
  rw [← hOne, tiltedMarginal_Iic hp hp₁, levelMap_high (show p < 1 from hp₁)]
  change ENNReal.ofReal ((q : ℝ) + (1 - q) * ((1 - p) / (1 - p))) = 1
  rw [div_self (sub_ne_zero.mpr hp₁.ne'), mul_one,
    show (q : ℝ) + (1 - q) = 1 by ring, ENNReal.ofReal_one]

private theorem tiltedMarginal_map {p q : unitInterval} (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hq : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) :
    (tiltedMarginal p q).map (levelMap p q hp hp₁) = volume := by
  let : IsProbabilityMeasure (tiltedMarginal p q) := tiltedMarginal_probability hp hp₁
  have hMono := levelMap_strictMono hp hp₁ hq hq₁
  let : IsProbabilityMeasure ((tiltedMarginal p q).map (levelMap p q hp hp₁)) :=
    ⟨by rw [Measure.map_apply hMono.monotone.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun y => ?_
  obtain ⟨x, rfl⟩ := levelMap_surjective hp hp₁ hq hq₁ y
  have hPre : levelMap p q hp hp₁ ⁻¹' Iic (levelMap p q hp hp₁ x) = Iic x :=
    Set.ext fun _ => hMono.le_iff_le
  rw [Measure.map_apply hMono.monotone.measurable measurableSet_Iic, hPre,
    tiltedMarginal_Iic hp hp₁, unitInterval.volume_Iic]

private def interiorRatio (p q : unitInterval) : unitInterval → ℝ≥0∞ :=
  intervalDensity p (ENNReal.ofReal ((p : ℝ) / q)) (ENNReal.ofReal ((1 - p) / (1 - q)))

private theorem measurable_interiorRatio (p q : unitInterval) : Measurable (interiorRatio p q) :=
  measurable_intervalDensity ..

private def tiltSecondMoment (p q : ℝ) : ℝ := 1 + (p - q) ^ (2 : ℕ) / (q * (1 - q))

private theorem interiorRatio_cancel {p q : unitInterval} (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hq : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) (x : unitInterval) :
    intervalDensity p (ENNReal.ofReal ((q : ℝ) / p)) (ENNReal.ofReal ((1 - q) / (1 - p))) x *
      interiorRatio p q x = 1 := by
  by_cases h : x ≤ p
  · simp only [interiorRatio, intervalDensity, ite_eq_left h, ← ENNReal.ofReal_mul (div_nonneg hq.le hp.le)]
    rw [show (q : ℝ) / p * ((p : ℝ) / q) = 1 by field_simp, ENNReal.ofReal_one]
  simp only [interiorRatio, intervalDensity, ite_eq_right h, ← ENNReal.ofReal_mul
    (div_nonneg (sub_nonneg.mpr hq₁.le) (sub_nonneg.mpr hp₁.le))]
  rw [show (1 - (q : ℝ)) / (1 - p) * ((1 - p) / (1 - q)) = 1 by
    field_simp [sub_ne_zero.mpr hp₁.ne', sub_ne_zero.mpr hq₁.ne'], ENNReal.ofReal_one]

private theorem interiorRatio_density {p q : unitInterval} (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hq : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) :
    (tiltedMarginal p q).withDensity (interiorRatio p q) = volume := by
  rw [tiltedMarginal, ← withDensity_mul _ (measurable_intervalDensity ..) (measurable_interiorRatio p q)]
  rw [show _ * interiorRatio p q = 1 from funext (interiorRatio_cancel hp hp₁ hq hq₁), withDensity_one]

private theorem interiorRatio_second {p q : unitInterval} (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hq : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) :
    (∫⁻ x, interiorRatio p q x ^ (2 : ℕ) ∂tiltedMarginal p q) =
      ENNReal.ofReal (tiltSecondMoment p q) := by
  rw [tiltedMarginal, lintegral_withDensity_eq_lintegral_mul _ (measurable_intervalDensity ..)
    ((measurable_interiorRatio p q).pow_const (2 : ℕ))]
  have hCancel x : intervalDensity p (ENNReal.ofReal ((q : ℝ) / p))
      (ENNReal.ofReal ((1 - q) / (1 - p))) x * interiorRatio p q x ^ (2 : ℕ) = interiorRatio p q x := by
    rw [pow_two, ← mul_assoc, interiorRatio_cancel hp hp₁ hq hq₁, one_mul]
  simp only [Pi.mul_apply]
  rw [lintegral_congr hCancel, ← Measure.restrict_univ (μ := (volume : Measure unitInterval)),
    ← withDensity_apply _ MeasurableSet.univ]
  have hOne : Iic (1 : unitInterval) = univ := eq_univ_of_forall fun x => x.property.2
  rw [← hOne, interiorRatio, intervalDensity_Iic, min_eq_left (show p ≤ (1 : unitInterval) from p.property.2)]
  have hLo := div_nonneg hp.le hq.le
  have hHi := div_nonneg (sub_nonneg.mpr hp₁.le) (sub_nonneg.mpr hq₁.le)
  change ENNReal.ofReal ((p : ℝ) / q) * ENNReal.ofReal (p : ℝ) +
    ENNReal.ofReal ((1 - p) / (1 - q)) * ENNReal.ofReal (1 - p) = _
  rw [← ENNReal.ofReal_mul hLo, ← ENNReal.ofReal_mul hHi,
    ← ENNReal.ofReal_add (mul_nonneg hLo p.property.1) (mul_nonneg hHi (sub_nonneg.mpr hp₁.le))]
  congr 1
  dsimp [tiltSecondMoment]
  field_simp [sub_ne_zero.mpr hq₁.ne']
  ring

end TiltTransport

section TiltPrim

open scoped ENNReal

private theorem measurable_diameter (o : D) (m : ℕ) (p s : ℝ) :
    MeasurableSet {ω : WeakExitWgt R D | testedClusterDiameter ω o m p s} := by
  have hEdge (x y : Site d) :
      Measurable (fun ω : WeakExitWgt R D => (x, y) ∈ interiorWinningEdges ω o m) :=
    measurable_const.and (measurable_const.and
      (Measurable.exists fun j => measurable_const.and ((measurable_winner o j).eq_const (some (x, y)))))
  have hStep (u v : Site d) : Measurable (fun ω : WeakExitWgt R D => testedStep ω o m p u v) :=
    ((hEdge u v).or (hEdge v u)).and (measurable_const.and ((measurable_weakWeight u v).le' measurable_const))
  exact (Measurable.exists fun x => .exists fun y => measurable_const.and
    (measurable_reflTransGen hStep x y)).setOf

private theorem visited_in_neighborhood (ω : WeakExitWgt R D) (o : D) (n : ℕ) :
    weakPrimVisited ω o n ⊆ D.biUnion (fun x => finiteBox x R) := by
  induction n with
  | zero =>
    intro x hx
    have h : x = o.val := Finset.mem_singleton.mp hx
    subst x
    exact Finset.mem_biUnion.mpr ⟨o.val, o.property, (mem_finiteBox ..).mpr (by
      change rad (o.val - o.val) ≤ R
      have hZero : rad (0 : Site d) = 0 := by
        exact_mod_cast (show (rad (0 : Site d) : ℝ) = 0 by rw [WP2.ModelChecks.rad_eq_norm, norm_zero])
      rw [sub_self, hZero]
      exact Nat.zero_le R)⟩
  | succ n ih =>
    intro x hx
    change x ∈ (match weakPrimEdge ω o n with
      | some e => insert e.2 (weakPrimVisited ω o n)
      | none => weakPrimVisited ω o n) at hx
    cases he : weakPrimEdge ω o n with
    | none =>
      rw [he] at hx
      exact ih hx
    | some e =>
      rw [he] at hx
      rcases Finset.mem_insert.mp hx with rfl | hOld
      · have hWin := (weakPrimEdge_minimizes he).1
        exact Finset.mem_biUnion.mpr ⟨e.1, hWin.1 hWin.2.1, (mem_finiteBox ..).mpr (by
          change rad (e.2 - e.1) ≤ R
          rw [rad_sub_rev]
          exact rad_le_of_spreadAdj hWin.2.2.2)⟩
      · exact ih hOld

private theorem diameter_record_stable (o : D) (m : ℕ) (p s : ℝ) {P : Finset (Site d)}
    {ω η : WeakExitWgt R D} (hAgree : EqOn ω η (inspectedBonds R D P : Set (IncidentBond R D)))
    (hP : weakPrimVisited ω o (m - 1) = P) (hTest : testedClusterDiameter ω o m p s) :
    weakPrimVisited η o (m - 1) = P ∧ testedClusterDiameter η o m p s := by
  have hWeights {u v : Site d} (hu : u ∈ P) (ha : spreadAdj R u v) :
      spreadWeight (weakExitExtend ω) u v = spreadWeight (weakExitExtend η) u v :=
    weights_eq_of_touches (fun e he => hAgree ((mem_inspectedBonds P e).mpr he)) hu ha
  have hHist (j : ℕ) (hj : j ≤ m - 1) :=
    history_congr o j fun u hu v ha => hWeights (hP ▸ visited_mono ω o hj hu) ha
  have hEdge (u v : Site d) (h : (u, v) ∈ interiorWinningEdges ω o m) :
      (u, v) ∈ interiorWinningEdges η o m := by
    obtain ⟨hu, hv, j, hj, he⟩ := h
    exact ⟨hu, hv, j, hj, (hHist j (by omega)).2.symm.trans he⟩
  refine ⟨(hHist _ le_rfl).1.symm.trans hP, ?_⟩
  obtain ⟨x, y, hDist, hPath⟩ := hTest
  refine ⟨x, y, hDist, Relation.ReflTransGen.mono (r := testedStep ω o m p)
    (p := testedStep η o m p) (fun u v h => ?_) x y hPath⟩
  obtain ⟨_, n, hn, hAt⟩ := (step_endpoints h).1
  have hu : u ∈ P := hP ▸ (mem_weakPrimVisited_iff ω o u (m - 1)).mpr ⟨n, by omega, hAt⟩
  exact ⟨h.1.imp (hEdge u v) (hEdge v u), h.2.1, (hWeights hu h.2.1) ▸ h.2.2⟩

private theorem tested_record_likelihood (o : D) (m : ℕ) (hm : 1 ≤ m) (p s : ℝ)
    (ν : IncidentBond R D → Measure unitInterval) [∀ e, IsProbabilityMeasure (ν e)]
    (r : IncidentBond R D → unitInterval → ℝ≥0∞) (hr : ∀ e, Measurable (r e))
    (hRatio : ∀ e, (ν e).withDensity (r e) = weakMarginal e)
    (z : IncidentBond R D → ℝ) (hz : ∀ e, 0 < z e)
    (hMoment : ∀ e, (∫⁻ x, r e x ^ (2 : ℕ) ∂ν e) = ENNReal.ofReal (z e))
    {Z : ℝ} (hZ : 1 ≤ Z) (hCap : ∀ e, z e ≤ Z) :
    (weakExitLaw R D).real {ω | testedClusterDiameter ω o m p s} ≤
      Real.sqrt (Z ^ (((2 * R + 1) ^ d : ℕ) * m)) *
        Real.sqrt ((Measure.infinitePi ν).real {ω | testedClusterDiameter ω o m p s}) := by
  let B := (D.biUnion fun x => finiteBox x R).powerset.filter fun P => P.card ≤ m
  let E (P : ↥B) : Set (WeakExitWgt R D) :=
    {ω | weakPrimVisited ω o (m - 1) = P.val ∧ testedClusterDiameter ω o m p s}
  have hE P : MeasurableSet (E P) :=
    (((measurable_visited o (m - 1)).eq_const P.val).setOf).inter (measurable_diameter o m p s)
  have hRecords : (⋃ P, E P) = {ω | testedClusterDiameter ω o m p s} := by
    ext ω
    constructor
    · intro h
      obtain ⟨P, _, hP⟩ := mem_iUnion.mp h
      exact hP
    · intro h
      let P := weakPrimVisited ω o (m - 1)
      have hCard : P.card ≤ m := (visited_card_le ω o (m - 1)).trans (by omega)
      let record : ↥B := ⟨P, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (visited_in_neighborhood ω o (m - 1)), hCard⟩⟩
      exact mem_iUnion.mpr ⟨record, rfl, h⟩
  have hDis : Pairwise fun P P' => Disjoint (E P) (E P') := by
    intro P P' hne
    exact Set.disjoint_left.mpr fun ω h h' => hne (Subtype.ext (h.1.symm.trans h'.1))
  have hLimit (P : ↥B) : (inspectedBonds R D P.val).card ≤ ((2 * R + 1) ^ d : ℕ) * m :=
    (inspectedBonds_card_le P.val).trans (Nat.mul_le_mul_left _ (Finset.mem_filter.mp P.property).2)
  have hBound := record_likelihood weakMarginal ν r hr hRatio z hz hMoment hZ hCap _
    (fun P : ↥B => inspectedBonds R D P.val) hLimit E hE
    (fun P ω η hEq h => diameter_record_stable o m p s hEq h.1 h.2) hDis
  rw [hRecords] at hBound
  exact hBound

private theorem endpoints_in_cube {x y : Site d} (hx : x ∈ D) (hy : y ∈ D)
    (ha : spreadAdj R x y) : (⟨s(x, y), ha⟩ : SpreadBond d R) ∈ cubeBonds R (D : Set (Site d)) := by
  intro u hu
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact hx
  · exact hy

private theorem measurable_weakExit_injective :
    MeasurableSet {ω : WeakExitWgt R D | Function.Injective ω} :=
  (Measurable.forall fun e => .forall fun f =>
    ((measurable_pi_apply e).eq (measurable_pi_apply f)).imp measurable_const).setOf

private theorem weakExit_ae_injective (mf : MeanField d R) (D : Finset (Site d)) :
    ∀ᵐ ω ∂weakExitLaw R D, Function.Injective ω := by
  rw [← weakLabels_map D, ae_map_iff (measurable_weakLabels D).aemeasurable measurable_weakExit_injective]
  have hTop (e : SpreadBond d R) : (weakThreshold (D : Set (Site d)) e : ℝ) < 1 := by
    unfold weakThreshold
    split
    · exact spreadPc_lt_one_of_meanField mf
    · norm_num
  filter_upwards [resampleLabels_ae_injective (weakThreshold (D : Set (Site d))) hTop] with ω h
  exact fun _ _ he => Subtype.ext (h he)

private theorem interior_next_transfer {ω η : WeakExitWgt R D} {o : D} {n : ℕ} {e : Site d × Site d}
    (f : unitInterval → unitInterval) (hf : Monotone f) (hInj : Function.Injective η)
    (hOrder : ∀ i, f (ω i) ≤ η i)
    (hInside : ∀ i : IncidentBond R D, i.val ∈ cubeBonds R (D : Set (Site d)) → η i = f (ω i))
    (he : weakPrimEdge ω o n = some e) (heD : e.2 ∈ D)
    (hSeen : weakPrimVisited ω o n = weakPrimVisited η o n) :
    weakPrimEdge η o n = some e := by
  let P := weakPrimVisited ω o n
  let eligible (g : Site d × Site d) := P ⊆ D ∧ g.1 ∈ P ∧ g.2 ∉ P ∧ spreadAdj R g.1 g.2
  let minimizes (g : Site d × Site d) := eligible g ∧ ∀ g', eligible g' →
    spreadWeight (weakExitExtend η) g.1 g.2 ≤ spreadWeight (weakExitExtend η) g'.1 g'.2
  have hWin := weakPrimEdge_minimizes he
  have heEligible : eligible e := hWin.1
  have hBond (g : Site d × Site d) (hg : eligible g) : g.1 ∈ D := hg.1 hg.2.1
  let i (g : Site d × Site d) (hg : eligible g) := incidentEdge (hBond g hg) hg.2.2.2
  have hWeight (ξ : WeakExitWgt R D) (g : Site d × Site d) (hg : eligible g) :
      spreadWeight (weakExitExtend ξ) g.1 g.2 = (ξ (i g hg) : ℝ) :=
    weakWeight_incident ξ (hBond g hg) hg.2.2.2
  have hMin : minimizes e := by
    refine ⟨heEligible, fun g hg => ?_⟩
    rw [hWeight η e heEligible, hWeight η g hg,
      hInside (i e heEligible) (endpoints_in_cube (hBond e heEligible) heD heEligible.2.2.2)]
    have hOld : ω (i e heEligible) ≤ ω (i g hg) := by
      change (ω (i e heEligible) : ℝ) ≤ (ω (i g hg) : ℝ)
      rw [← hWeight ω e heEligible, ← hWeight ω g hg]
      exact hWin.2 g.1 g.2 hg.2.1 hg.2.2.1 hg.2.2.2
    exact (hf hOld).trans (hOrder _)
  have hExists : ∃ g, minimizes g := ⟨e, hMin⟩
  let g := hExists.choose
  have hg : minimizes g := hExists.choose_spec
  have hEqual := le_antisymm (hMin.2 g hg.1) (hg.2 e hMin.1)
  rw [hWeight η e hMin.1, hWeight η g hg.1] at hEqual
  have hSame := congrArg (fun i : IncidentBond R D => i.val.val) (hInj (Subtype.ext hEqual))
  have heq : e = g := by
    rcases Sym2.eq_iff.mp hSame with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Prod.ext h₁ h₂
    · exact (hg.1.2.2.1 (h₁ ▸ hMin.1.2.1)).elim
  unfold weakPrimEdge
  rw [← hSeen]
  change (if h : ∃ g, minimizes g then some h.choose else none) = some e
  rw [dite_eq_left hExists]
  exact congrArg some heq.symm

private theorem interior_winner_transfer {ω η : WeakExitWgt R D} {o : D}
    (f : unitInterval → unitInterval) (hf : Monotone f) (hInj : Function.Injective η)
    (hOrder : ∀ i, f (ω i) ≤ η i)
    (hInside : ∀ i : IncidentBond R D, i.val ∈ cubeBonds R (D : Set (Site d)) → η i = f (ω i))
    {n : ℕ} {e : Site d × Site d} (he : weakPrimEdge ω o n = some e) (heD : e.2 ∈ D) :
    weakPrimVisited ω o n = weakPrimVisited η o n ∧ weakPrimEdge η o n = some e := by
  have hSeen : weakPrimVisited ω o n = weakPrimVisited η o n := by
    induction n generalizing e with
    | zero => rfl
    | succ n ih =>
      cases hePrev : weakPrimEdge ω o n with
      | none =>
        have hSame : weakPrimVisited ω o (n + 1) = weakPrimVisited ω o n := by
          change (match weakPrimEdge ω o n with
            | some g => insert g.2 (weakPrimVisited ω o n)
            | none => weakPrimVisited ω o n) = _
          rw [hePrev]
        have hNext : weakPrimEdge ω o (n + 1) = weakPrimEdge ω o n := by
          unfold weakPrimEdge
          rw [hSame]
        rw [hNext, hePrev] at he
        cases he
      | some g =>
        have hNew : g.2 ∈ weakPrimVisited ω o (n + 1) :=
          (mem_weakPrimVisited_iff ω o g.2 (n + 1)).mpr ⟨n + 1, le_rfl, by simp [weakPrimAt, hePrev]⟩
        have hgD : g.2 ∈ D := (weakPrimEdge_minimizes he).1.1 hNew
        have hPrevSeen := ih hePrev hgD
        have hg := interior_next_transfer f hf hInj hOrder hInside hePrev hgD hPrevSeen
        change (match weakPrimEdge ω o n with
          | some e => insert e.2 (weakPrimVisited ω o n)
          | none => weakPrimVisited ω o n) = (match weakPrimEdge η o n with
          | some e => insert e.2 (weakPrimVisited η o n)
          | none => weakPrimVisited η o n)
        rw [hePrev, hg, hPrevSeen]
  exact ⟨hSeen, interior_next_transfer f hf hInj hOrder hInside he heD hSeen⟩

/-- Lines 1693–1699 use the same increasing map on comparisons and then
raise the exit labels back to their original values. Every interior winner
up to exit survives this operation. -/
private theorem diameter_transfer {ω η : WeakExitWgt R D} (o : D) (m : ℕ) {s : ℝ}
    (f : unitInterval → unitInterval) (hf : Monotone f) (hInj : Function.Injective η)
    (hOrder : ∀ i, f (ω i) ≤ η i)
    (hInside : ∀ i : IncidentBond R D, i.val ∈ cubeBonds R (D : Set (Site d)) → η i = f (ω i))
    {p q : unitInterval} (hpq : f p = q) (h : testedClusterDiameter ω o m p s) :
    testedClusterDiameter η o m q s := by
  have hWinning (u v : Site d) (he : (u, v) ∈ interiorWinningEdges ω o m) :
      (u, v) ∈ interiorWinningEdges η o m := by
    obtain ⟨hu, hv, n, hn, he⟩ := he
    exact ⟨hu, hv, n, hn, (interior_winner_transfer f hf hInj hOrder hInside he hv).2⟩
  obtain ⟨x, y, hDist, hPath⟩ := h
  refine ⟨x, y, hDist, Relation.ReflTransGen.mono (r := testedStep ω o m p)
    (p := testedStep η o m q) (fun u v he => ?_) x y hPath⟩
  have hu := (step_endpoints he).1.1
  have hv := (step_endpoints he).2.1
  obtain ⟨hWin, ha, hOpen⟩ := he
  refine ⟨hWin.imp (hWinning u v) (hWinning v u), ha, ?_⟩
  rw [weakWeight_incident _ hu ha] at hOpen ⊢
  rw [hInside _ (endpoints_in_cube hu hv ha), ← hpq]
  exact hf hOpen

end TiltPrim

section Tilt

open scoped ENNReal

private theorem tilt_probability_le (mf : MeanField d R) (o : D) (m : ℕ) (hm : 1 ≤ m)
    {p q : unitInterval} (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hq : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) (hqp : q ≤ p) (s : ℝ) :
    (weakExitLaw R D).real {ω | testedClusterDiameter ω o m p s} ≤
      Real.sqrt (tiltSecondMoment p q ^ (((2 * R + 1) ^ d : ℕ) * m)) *
        Real.sqrt ((weakExitLaw R D).real {ω | testedClusterDiameter ω o m q s}) := by
  let interior (e : IncidentBond R D) := e.val ∈ cubeBonds R (D : Set (Site d))
  let ν e := if interior e then tiltedMarginal p q else weakMarginal e
  let r e := if interior e then interiorRatio p q else 1
  let Z := tiltSecondMoment p q
  let z e := if interior e then Z else 1
  have hZ : 1 ≤ Z := le_add_of_nonneg_right
    (div_nonneg (sq_nonneg _) (mul_nonneg hq.le (sub_nonneg.mpr hq₁.le)))
  let : ∀ e, IsProbabilityMeasure (ν e) := by
    intro e
    by_cases he : interior e
    · simpa only [ν, ite_eq_left he] using tiltedMarginal_probability (q := q) hp hp₁
    · simpa only [ν, ite_eq_right he] using weakMarginal_probability e
  have hRatio e : (ν e).withDensity (r e) = weakMarginal e := by
    by_cases he : interior e
    · simp only [ν, r, ite_eq_left he, interiorRatio_density hp hp₁ hq hq₁]
      exact (weakMarginal_interior he).symm
    · simp only [ν, r, ite_eq_right he, withDensity_one]
  have hr e : Measurable (r e) := by
    by_cases he : interior e
    · simpa only [r, ite_eq_left he] using measurable_interiorRatio p q
    · simp only [r, ite_eq_right he]
      exact measurable_const
  have hz e : 0 < z e := by
    by_cases he : interior e
    · simpa only [z, ite_eq_left he] using zero_lt_one.trans_le hZ
    · simp [z, he]
  have hMoment e : (∫⁻ x, r e x ^ (2 : ℕ) ∂ν e) = ENNReal.ofReal (z e) := by
    by_cases he : interior e
    · simpa only [ν, r, z, ite_eq_left he] using interiorRatio_second hp hp₁ hq hq₁
    · simp [ν, r, z, he]
  have hCap e : z e ≤ Z := by
    by_cases he : interior e <;> simp [z, he, hZ]
  have hCompare := tested_record_likelihood o m hm (p : ℝ) s ν r hr hRatio z hz hMoment hZ hCap
  let f := levelMap p q hp hp₁
  have hf := (levelMap_strictMono hp hp₁ hq hq₁).monotone
  let g (e : IncidentBond R D) : unitInterval → unitInterval := if interior e then f else id
  let transform (ω : WeakExitWgt R D) (e : IncidentBond R D) := g e (ω e)
  have hMeas g' : Measurable (g g') := by
    by_cases he : interior g'
    · simpa only [g, ite_eq_left he] using hf.measurable
    · simpa only [g, ite_eq_right he] using (measurable_id : Measurable (id : unitInterval → unitInterval))
  have hTrans : Measurable transform := measurable_pi_iff.mpr fun e =>
    (hMeas e).comp (measurable_pi_apply e)
  have hMap : (Measure.infinitePi ν).map transform = weakExitLaw R D := by
    rw [Measure.infinitePi_map_pi ν hMeas]
    change Measure.infinitePi (fun e => (ν e).map (g e)) = Measure.infinitePi weakMarginal
    congr 1
    funext e
    by_cases he : interior e
    · simp only [ν, g, ite_eq_left he, f, tiltedMarginal_map hp hp₁ hq hq₁]
      exact (weakMarginal_interior he).symm
    · simp only [ν, g, ite_eq_right he, Measure.map_id]
  have hTilt : (Measure.infinitePi ν).real {ω | testedClusterDiameter ω o m p s} ≤
      (weakExitLaw R D).real {ω | testedClusterDiameter ω o m q s} := by
    have hInj : ∀ᵐ ω ∂Measure.infinitePi ν, Function.Injective (transform ω) := by
      rw [← ae_map_iff hTrans.aemeasurable measurable_weakExit_injective, hMap]
      exact weakExit_ae_injective mf D
    rw [← hMap, map_measureReal_apply hTrans (measurable_diameter o m (q : ℝ) s)]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hInj] with ω hω
    have hLower e : f (ω e) ≤ transform ω e := by
      by_cases he : interior e
      · simp [transform, g, he]
      · simpa only [transform, g, ite_eq_right he, id_eq] using levelMap_le_self hp hp₁ hqp (ω e)
    have hInside e (he : interior e) : transform ω e = f (ω e) := by simp [transform, g, he]
    exact diameter_transfer o m f hf hω hLower hInside (levelMap_at hp hp₁)
  exact hCompare.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTilt) (Real.sqrt_nonneg _))

/-- The tilt estimate in lines 1649–1652. The mean-field assumptions are
used here for the almost-sure absence of ties under the weak-exit law. -/
theorem clusterTests_tilt (d R : ℕ) (mf : MeanField d R) :
    ∀ lo hi : ℝ, 0 < lo → lo ≤ hi → hi < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ D : Finset (Site d), ∀ (o : D), ∀ m : ℕ, 1 ≤ m →
        ∀ q p s : ℝ, lo ≤ q → q < p → p ≤ hi → 2 ≤ s →
          (weakExitLaw R D).real {ω | testedClusterDiameter ω o m p s} ≤
            Real.exp (C * (m : ℝ) * (p - q) ^ (2 : ℕ)) *
              Real.sqrt ((weakExitLaw R D).real {ω | testedClusterDiameter ω o m q s}) := by
  intro lo hi hlo _ hhi
  let Δ := (2 * R + 1) ^ d
  let C := (Δ : ℝ) / (lo * (1 - hi))
  have hDen : 0 < lo * (1 - hi) := mul_pos hlo (sub_pos.mpr hhi)
  refine ⟨C, div_pos (by dsimp [Δ]; positivity) hDen, fun D o m hm q p s hqLo hqp hpHi _ => ?_⟩
  have hq₀ := hlo.trans_le hqLo
  have hp₀ := hq₀.trans hqp
  have hp₁ := hpHi.trans_lt hhi
  have hq₁ := hqp.trans hp₁
  let p' : unitInterval := ⟨p, hp₀.le, hp₁.le⟩
  let q' : unitInterval := ⟨q, hq₀.le, hq₁.le⟩
  let Z := tiltSecondMoment p q
  have hCompare := tilt_probability_le mf o m hm (p := p') (q := q') hp₀ hp₁ hq₀ hq₁ hqp.le s
  have hZ : 1 ≤ Z := le_add_of_nonneg_right
    (div_nonneg (sq_nonneg _) (mul_nonneg hq₀.le (sub_nonneg.mpr hq₁.le)))
  have hUniform : lo * (1 - hi) ≤ q * (1 - q) :=
    mul_le_mul hqLo (sub_le_sub_left (hqp.le.trans hpHi) 1) (sub_nonneg.mpr hhi.le) hq₀.le
  have hExp : Z ≤ Real.exp ((p - q) ^ (2 : ℕ) / (lo * (1 - hi))) := by
    exact (add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) hDen hUniform) 1).trans
      (by simpa only [add_comm] using Real.add_one_le_exp ((p - q) ^ (2 : ℕ) / (lo * (1 - hi))))
  have hFactor : Real.sqrt (Z ^ (Δ * m)) ≤ Real.exp (C * (m : ℝ) * (p - q) ^ (2 : ℕ)) := by
    calc
      _ ≤ Z ^ (Δ * m) := Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ hZ))
      _ ≤ Real.exp ((p - q) ^ (2 : ℕ) / (lo * (1 - hi))) ^ (Δ * m) :=
        pow_le_pow_left₀ (zero_le_one.trans hZ) hExp _
      _ = _ := by rw [← Real.exp_nat_mul, Nat.cast_mul]; congr 1; dsimp only [C]; ring
  exact hCompare.trans (mul_le_mul_of_nonneg_right hFactor (Real.sqrt_nonneg _))

end Tilt

/-- Result 24 uses Result 7 and the first moment from Proposition 22
at lines 1657–1659. Proposition 22 includes the local tests at its cutoff. -/
theorem clusterTests_of_inputs :
    paperLemPercolationInputs → paperPropExactMoment → paperLemClusterTests := by
  intro inputs moments d R mf
  exact ⟨clusterTests_count_of_inputs inputs moments d R mf, clusterTests_tilt d R mf⟩

end MSF.Highdim

end
