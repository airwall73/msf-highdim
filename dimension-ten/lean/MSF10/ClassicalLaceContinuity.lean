import MSF10.ClassicalLaceComparison

/-! Fixed-order passage to criticality for the positive pivotal terms. -/

noncomputable section

namespace MSF10.ClassicalLace

open Filter Function MeasureTheory Set SimpleGraph
open MSF.Highdim (spreadGraph spreadLaw SpreadBond SpreadWgt)
open WP2 (Site)
open scoped Classical ENNReal Topology

open private BlancRenaudieHutchcroft.bond from MSF10.InputDefinitions
open private viaVertices noCuttingProbability pivotalStep from MSF10.ClassicalLacePivotal
open private NoCut Cluster Open openGraph mem_cluster_iff_reachable from MSF10.ClassicalLaceWitnesses
open private Via Pivot avoids within off tail head noCut_iff via_iff open_measurable off_measurable
  pivot_measurable measure_open_connection cluster_subset positiveTerm from MSF10.ClassicalLaceIdentity
open private line incomingTriangle_mass triangle ladderTail from MSF10.ClassicalLaceDiagrams
open private beforeBond boundary boundary_succ middle_prob_le stepSummand stepSummand_le
  sum_B1_beforeBond tsum_stepSummand line_swap positiveTerm_le from MSF10.ClassicalLaceComparison
open private criticalProbability from MSF10.ClassicalLaceSeries
open private criticalLadderBlock criticalLadderMass from MSF10.Statements
open private econv from MSF10.OdeBlock
open private approachCritical_mem approachCritical_tendsto from MSF10.Summability
open private spreadLaw_probability measurable_reachable spreadLaw_coordinate_ae
  from MSF.Highdim.ProofForestLower

attribute [local instance] spreadLaw_probability

private abbrev Sites := Site dd
private abbrev Ends := Sites × Sites
private abbrev Labels := SpreadWgt dd 1
private abbrev Bonds := BlancRenaudieHutchcroft.Oriented (spreadGraph dd 1)
private abbrev μ := spreadLaw dd 1
private abbrev Reach := @Relation.ReflTransGen Sites

private theorem open_mono {p q : unitInterval} (hpq : p ≤ q) {ω : Labels} {a b : Sites}
    (h : Open p ω a b) : Open q ω a b := ⟨h.1, h.2.trans hpq⟩

private theorem ae_critical_labels : ∀ᵐ ω ∂μ, ∀ e : SpreadBond dd 1, ω e ≠ criticalProbability :=
  spreadLaw_coordinate_ae (fun u => u ≠ criticalProbability) (by rw [ae_iff]; simp)

section Stability

variable {ι : Type*} {l : Filter ι} {p : ι → unitInterval}
variable (hp : ∀ i, p i ≤ criticalProbability)
  (hlim : Tendsto (fun i => (p i : ℝ)) l (𝓝 pc))
variable {ω : Labels} (hω : ∀ e : SpreadBond dd 1, ω e ≠ criticalProbability)

include hlim hω

private theorem eventually_open {a b : Sites} (h : Open criticalProbability ω a b) :
    ∀ᶠ i in l, Open (p i) ω a b := by
  obtain ⟨hab, hle⟩ := h
  let e : SpreadBond dd 1 := ⟨s(a,b), hab⟩
  have hlt : (ω e : ℝ) < pc := lt_of_le_of_ne hle fun h => hω e (Subtype.ext h)
  filter_upwards [hlim.eventually (Ioi_mem_nhds hlt)] with i hi
  exact ⟨hab, hi.le⟩

include hp

private theorem eventually_reach_iff (Q : Sites → Sites → Prop) (a b : Sites) :
    ∀ᶠ i in l, Reach (fun x y => Open (p i) ω x y ∧ Q x y) a b ↔
      Reach (fun x y => Open criticalProbability ω x y ∧ Q x y) a b := by
  have hsub (i : ι) : Reach (fun x y => Open (p i) ω x y ∧ Q x y) a b →
      Reach (fun x y => Open criticalProbability ω x y ∧ Q x y) a b :=
    fun h => h.mono (fun _ _ he => ⟨open_mono (hp i) he.1, he.2⟩) a b
  by_cases h : Reach (fun x y => Open criticalProbability ω x y ∧ Q x y) a b
  · have hs : ∀ᶠ i in l, Reach (fun x y => Open (p i) ω x y ∧ Q x y) a b := by
      clear hsub
      induction h with
      | refl => exact Eventually.of_forall fun _ => .refl
      | tail _ he ih =>
        filter_upwards [ih, eventually_open hlim hω he.1] with i hi ho
        exact hi.tail ⟨ho, he.2⟩
    exact hs.mono fun i hi => ⟨hsub i, fun _ => hi⟩
  · exact Eventually.of_forall fun i => ⟨hsub i, fun he => (h he).elim⟩

private theorem eventually_via_iff (A : Set Sites) (a b : Sites) :
    ∀ᶠ i in l, Via (p i) ω A a b ↔ Via criticalProbability ω A a b := by
  have hc := eventually_reach_iff hp hlim hω (fun _ _ => True) a b
  simp only [and_true] at hc
  have ha := eventually_reach_iff hp hlim hω (fun x y => x ∈ Aᶜ ∧ y ∈ Aᶜ) a b
  filter_upwards [hc, ha] with i hc ha
  simp only [via_iff, avoids]
  exact and_congr hc (not_congr (and_congr_right fun _ => and_congr_right fun _ => ha))

private theorem eventually_pivot_iff (e : Bonds) (a b : Sites) :
    ∀ᶠ i in l, Pivot (p i) ω a b e ↔ Pivot criticalProbability ω a b e := by
  have ho : ∀ᶠ i in l, Open (p i) ω (tail e) (head e) ↔ Open criticalProbability ω (tail e) (head e) := by
    by_cases h : Open criticalProbability ω (tail e) (head e)
    · exact (eventually_open hlim hω h).mono fun i hi => ⟨open_mono (hp i), fun _ => hi⟩
    · exact Eventually.of_forall fun i => ⟨open_mono (hp i), fun he => (h he).elim⟩
  let Q : Sites → Sites → Prop := fun x y => s(x,y) ≠ (BlancRenaudieHutchcroft.bond e).val
  have h₁ := eventually_reach_iff hp hlim hω Q a (tail e)
  have h₂ := eventually_reach_iff hp hlim hω Q (head e) b
  have h₃ := eventually_reach_iff hp hlim hω Q a b
  filter_upwards [ho, h₁, h₂, h₃] with i ho h₁ h₂ h₃
  change (Open (p i) ω (tail e) (head e) ∧ _ ∧ _ ∧ _) ↔ _
  exact and_congr ho (and_congr h₁ (and_congr h₂ (not_congr h₃)))

private theorem eventually_noCut_iff (A : Set Sites) (a b : Sites) :
    ∀ᶠ i in l, NoCut (p i) ω A a b ↔ NoCut criticalProbability ω A a b := by
  by_cases hab : (openGraph criticalProbability ω).Reachable a b
  · obtain ⟨w⟩ := hab
    let F : Finset Bonds := (w.support.toFinset.product w.support.toFinset).subtype
      (fun uv => (spreadGraph dd 1).Adj uv.1 uv.2)
    have hCandidates (q : unitInterval) (v : (openGraph q ω).Walk a b) (hv : v.edges = w.edges)
        (e : Bonds) (he : Pivot q ω a b e) : e ∈ F := by
      have hdel : ¬ ((openGraph q ω).deleteEdges {(BlancRenaudieHutchcroft.bond e).val}).Reachable a b :=
        fun h => he.2.2.2 ((mem_cluster_iff_reachable q ω e a b).mpr h)
      have hm := v.mem_edges_of_not_reachable_deleteEdges hdel
      rw [hv] at hm
      exact Finset.mem_subtype.mpr (Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr (Walk.mem_support_of_mem_edges hm (by simp [BlancRenaudieHutchcroft.bond])),
         List.mem_toFinset.mpr (Walk.mem_support_of_mem_edges hm (by simp [BlancRenaudieHutchcroft.bond]))⟩)
    have hwalk : ∀ᶠ i in l, ∃ v : (openGraph (p i) ω).Walk a b, v.edges = w.edges := by
      have hEdges : ∀ᶠ i in l, ∀ e ∈ w.edges.toFinset, e ∈ (openGraph (p i) ω).edgeSet := by
        refine (eventually_all_finset w.edges.toFinset).mpr fun e he => ?_
        induction e using Sym2.inductionOn with
        | _ x y =>
          exact eventually_open hlim hω (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
      filter_upwards [hEdges] with i hi
      exact ⟨w.transfer _ (fun e he => hi e (List.mem_toFinset.mpr he)), w.edges_transfer _⟩
    have hF : ∀ᶠ i in l, ∀ e ∈ F, (Pivot (p i) ω a b e ∧ Via (p i) ω A a (tail e)) ↔
        (Pivot criticalProbability ω a b e ∧ Via criticalProbability ω A a (tail e)) := by
      refine (eventually_all_finset F).mpr fun e _ => ?_
      filter_upwards [eventually_pivot_iff hp hlim hω e a b, eventually_via_iff hp hlim hω A a (tail e)]
        with i h₁ h₂ using and_congr h₁ h₂
    filter_upwards [eventually_via_iff hp hlim hω A a b, hwalk, hF] with i hv hi hf
    obtain ⟨v, hve⟩ := hi
    simp only [noCut_iff]
    rw [hv]
    refine and_congr_right fun _ => not_congr ?_
    exact ⟨fun ⟨e, he⟩ => ⟨e, (hf e (hCandidates _ v hve e he.1)).mp he⟩,
      fun ⟨e, he⟩ => ⟨e, (hf e (hCandidates _ w rfl e he.1)).mpr he⟩⟩
  · refine Eventually.of_forall fun i => ⟨fun h => ?_, fun h => ?_⟩
    · exact (hab ((reachable_iff_reflTransGen _ _).mpr
        (((via_iff _ _ _ _ _).mp h.1).1.mono (fun _ _ he => open_mono (hp i) he) a b))).elim
    · exact (hab ((reachable_iff_reflTransGen _ _).mpr (((via_iff _ _ _ _ _).mp h.1).1))).elim

end Stability

private theorem avoids_congr_sites {R : Sites → Sites → Prop} {A B : Set Sites} {a b : Sites}
    (hA : ∀ z, Reach R a z → (z ∈ A ↔ z ∈ B)) : avoids R A a b ↔ avoids R B a b := by
  have move {A B : Set Sites} (h : ∀ z, Reach R a z → z ∉ A → z ∉ B)
      (ha : avoids R A a b) : avoids R B a b := by
    refine ⟨h a .refl ha.1, h b (ha.2.2.mono (fun _ _ he => he.1) a b) ha.2.1, ?_⟩
    have hpath := ha.2.2
    clear ha
    induction hpath with
    | refl => exact .refl
    | @tail x y hpath hxy ih =>
      have hr := hpath.mono (fun _ _ he => he.1) a x
      exact ih.tail ⟨hxy.1, h x hr hxy.2.1, h y (hr.tail hxy.1) hxy.2.2⟩
  exact ⟨move (fun z hz hA' hB' => hA' ((hA z hz).mpr hB')),
    move (fun z hz hB' hA' => hB' ((hA z hz).mp hA'))⟩

private theorem noCut_congr_sites {p : unitInterval} {ω : Labels} {A B : Set Sites} {a b : Sites}
    (hA : ∀ z, Reach (Open p ω) a z → (z ∈ A ↔ z ∈ B)) : NoCut p ω A a b ↔ NoCut p ω B a b := by
  have hv (z : Sites) : Via p ω A a z ↔ Via p ω B a z := by
    rw [via_iff, via_iff, avoids_congr_sites hA]
  simp only [noCut_iff, hv]

private theorem eventually_noCut_varying {ι : Type*} {l : Filter ι} {p : ι → unitInterval}
    (hp : ∀ i, p i ≤ criticalProbability) (hlim : Tendsto (fun i => (p i : ℝ)) l (𝓝 pc))
    {ω : Labels} (hω : ∀ e : SpreadBond dd 1, ω e ≠ criticalProbability)
    {A : ι → Set Sites} {S : Set Sites} (a b : Sites)
    (hA : ∀ᶠ i in l, ∀ z, Reach (Open criticalProbability ω) a z → (z ∈ A i ↔ z ∈ S)) :
    ∀ᶠ i in l, NoCut (p i) ω (A i) a b ↔ NoCut criticalProbability ω S a b := by
  filter_upwards [hA, eventually_noCut_iff hp hlim hω S a b] with i hi hs
  exact (noCut_congr_sites (fun z hz => hi z (hz.mono (fun _ _ he => open_mono (hp i) he) a z))).trans hs

private theorem noCut_measurable_param {Ω : Type} [MeasurableSpace Ω] {L : Ω → Labels}
    (hL : Measurable L) {S : Ω → Set Sites} (hS : ∀ z, Measurable (fun o => z ∈ S o))
    (p : unitInterval) (a b : Sites) : Measurable (fun o => NoCut p (L o) (S o) a b) := by
  have hop (x y : Sites) : Measurable (fun o => Open p (L o) x y) := (open_measurable p x y).comp hL
  have hv (z : Sites) : Measurable (fun o => Via p (L o) (S o) a z) := by
    simp only [via_iff, avoids]
    exact (measurable_reachable hop a z).and
      ((hS a).not.and ((hS z).not.and (measurable_reachable
        (fun x y => (hop x y).and ((hS x).not.and (hS y).not)) a z))).not
  simp only [noCut_iff]
  exact (hv b).and (Measurable.exists fun e => ((pivot_measurable p e a b).comp hL).and (hv (tail e))).not

private theorem positiveTerm_measurable (p : unitInterval) (n : ℕ) (a x : Sites) :
    ∀ {Ω : Type} [MeasurableSpace Ω] {S : Ω → Set Sites},
      (∀ z, Measurable (fun o => z ∈ S o)) → Measurable (fun o => positiveTerm p n (S o) a x) := by
  induction n generalizing a x with
  | zero =>
    intro Ω _ S hS
    let E : Set (Ω × Labels) := {o | NoCut p o.2 (S o.1) a x}
    have hE : MeasurableSet E :=
      (noCut_measurable_param measurable_snd (fun z => (hS z).comp measurable_fst) p a x).setOf
    exact measurable_measure_prodMk_left (ν := μ) hE
  | succ n ih =>
    intro Ω _ S hS
    simp only [positiveTerm, Function.iterate_succ_apply', pivotalStep]
    apply Measurable.tsum
    intro e
    apply measurable_const.mul
    have hE := (noCut_measurable_param (L := (Prod.snd : Ω × Labels → Labels)) measurable_snd
      (S := fun o => S o.1) (fun z => (hS z).comp measurable_fst) p a (tail e)).setOf
    have hInner := ih (head e) x (Ω := Ω × Labels) (S := fun o => Cluster p o.2 e a)
      (fun z => (measurable_reachable (off_measurable p e) a z).comp measurable_snd)
    exact (Measurable.ite hE hInner measurable_const).lintegral_prod_right'

private def siteMass (a : Sites) (S : Set Sites) : ℝ≥0∞ :=
  ∑' z : Sites, if z ∈ S then line (z - a) else 0

private theorem measure_sum_indicators (E : Sites → Set Labels) (hE : ∀ z, MeasurableSet (E z))
    (F : Sites → ℝ≥0∞) :
    (∫⁻ ω, ∑' z : Sites, (E z).indicator (fun _ => F z) ω ∂μ) = ∑' z, F z * μ (E z) := by
  have hm (z : Sites) : AEMeasurable ((E z).indicator (fun _ => F z)) μ :=
    (measurable_const.indicator (hE z)).aemeasurable
  rw [lintegral_tsum hm]
  exact tsum_congr fun z => lintegral_indicator_const (hE z) _

private theorem ae_finite_trace (a : Sites) (S : Set Sites) (hS : siteMass a S < ∞) :
    ∀ᵐ ω ∂μ, (S ∩ {z | Reach (Open criticalProbability ω) a z}).Finite := by
  let E (z : Sites) := {ω : Labels | z ∈ S ∧ Reach (Open criticalProbability ω) a z}
  have hE (z : Sites) : MeasurableSet (E z) :=
    (measurable_const.and (measurable_reachable (open_measurable criticalProbability) a z)).setOf
  let N (ω : Labels) := ∑' z : Sites, (E z).indicator (fun _ => (1 : ℝ≥0∞)) ω
  have hInt : (∫⁻ ω, N ω ∂μ) < ∞ := by
    rw [show (∫⁻ ω, N ω ∂μ) = ∑' z : Sites, 1 * μ (E z) from measure_sum_indicators E hE _]
    refine (ENNReal.tsum_le_tsum fun z => ?_).trans_lt hS
    by_cases hz : z ∈ S
    · simp only [one_mul, E, hz, true_and, ite_true]
      exact (measure_open_connection criticalProbability a z).le
    · simp [E, hz]
  have hN : Measurable N := Measurable.tsum fun z => measurable_const.indicator (hE z)
  filter_upwards [ae_lt_top hN hInt.ne] with ω hω
  let U := S ∩ {z | Reach (Open criticalProbability ω) a z}
  have hNU : N ω = (U.encard : ℝ≥0∞) := by
    rw [← ENNReal.tsum_set_one]
    exact (tsum_subtype U (fun _ => 1)).symm
  by_contra hU
  rw [hNU, Set.encard_eq_top hU, ENat.toENNReal_top] at hω
  exact (lt_irrefl ∞) hω

private theorem bubble_sum_le (a b : Sites) : (∑' z, line (z - a) * line (z - b)) ≤ BCHSS.plainTriangle pc := by
  have he : (∑' z, line (z - a) * line (z - b)) = econv line line (b - a) := by
    rw [← (Equiv.addRight a).tsum_eq (fun z => line (z - a) * line (z - b)), econv]
    refine tsum_congr fun z => ?_
    change line (z + a - a) * line (z + a - b) = line (b - a - z) * line z
    rw [add_sub_cancel_right, mul_comm, line_swap (z + a) b]
    congr 2
    abel
  rw [he, plainTriangle_eq_iSup_econv]
  exact (econv_two_le_three pc (b - a)).trans (le_iSup _ (b - a))

private theorem ae_cluster_siteMass (hPlain : BCHSS.plainTriangle pc < ∞)
    (a b : Sites) (e : Bonds) : ∀ᵐ ω ∂μ, siteMass b (Cluster criticalProbability ω e a) < ∞ := by
  let E (z : Sites) := {ω : Labels | z ∈ Cluster criticalProbability ω e a}
  have hE (z : Sites) : MeasurableSet (E z) :=
    (measurable_reachable (off_measurable criticalProbability e) a z).setOf
  have hM : Measurable (fun ω => siteMass b (Cluster criticalProbability ω e a)) :=
    Measurable.tsum fun z => measurable_const.indicator (hE z)
  apply ae_lt_top hM
  rw [show (∫⁻ ω, siteMass b (Cluster criticalProbability ω e a) ∂μ) =
    ∑' z : Sites, line (z - b) * μ (E z) from measure_sum_indicators E hE _]
  refine ((ENNReal.tsum_le_tsum fun z => mul_le_mul' le_rfl ?_).trans
    ((tsum_congr (fun z => mul_comm (line (z - b)) (line (z - a)))).le.trans
      (bubble_sum_le a b))).trans_lt hPlain |>.ne
  exact (measure_mono (fun ω h => cluster_subset criticalProbability ω e a h)).trans_eq
    (measure_open_connection criticalProbability a z)

private abbrev ReverseBounds := ∀ a : Ends, ∀ r : ℕ,
  criticalLadderMass true (List.replicate r none) a ≤ ENNReal.ofReal
    ((2 * classicalOpenTriangle pc (tau pc) * sSup (range (cpow (tau pc) 3))) ^ r)

private theorem terminalTriangle_mass (x : Sites) :
    (∑' c : Ends, triangle c.1 c.2 x) ≤ BCHSS.plainTriangle pc := by
  let e : Ends ≃ Ends := Equiv.prodCongr (Equiv.addRight x) (Equiv.addRight x)
  rw [← e.tsum_eq (fun c => triangle c.1 c.2 x)]
  refine (tsum_congr fun c => ?_).le.trans incomingTriangle_mass
  change triangle (c.1 + x) (c.2 + x) x = triangle 0 c.1 c.2
  simp only [triangle, sub_zero, add_sub_add_right_eq_sub]
  rw [line_swap x (c.1 + x), line_swap x (c.2 + x)]
  simp only [add_sub_cancel_right]
  ac_rfl

private theorem beforeBond_reverse (n : ℕ) (c : Ends) (x : Sites) :
    beforeBond (n + 1) c x = ∑' d : Ends, beforeBond n d x * criticalLadderBlock true none d c := by
  change (∑' b : Ends, BCHSS.B2 pc c.1 c.2 b.1 b.2 * ladderTail n b x) = _
  simp only [criticalLadderBlock_true_none_pair, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [← sum_B1_beforeBond n b x, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun d => by ac_rfl

private theorem beforeBond_sum_with_mass (x : Sites) (n m : ℕ) :
    (∑' c : Ends, beforeBond n c x * criticalLadderMass true (List.replicate m none) c) =
      ∑' d : Ends, triangle d.1 d.2 x * criticalLadderMass true (List.replicate (n + m) none) d := by
  induction n generalizing m with
  | zero => simp [beforeBond]
  | succ n ih =>
    simp only [beforeBond_reverse, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    simp only [mul_assoc, ENNReal.tsum_mul_left]
    have hmass (d : Ends) :
        (∑' c : Ends, criticalLadderBlock true none d c * criticalLadderMass true (List.replicate m none) c) =
          criticalLadderMass true (List.replicate (m + 1) none) d := by
      rw [List.replicate_succ, criticalLadderMass_cons]
    simp only [hmass, Nat.succ_add, ← Nat.add_succ]
    exact ih (m + 1)

private theorem beforeBond_sum_lt_top (hPlain : BCHSS.plainTriangle pc < ∞) (hReverse : ReverseBounds)
    (n : ℕ) (x : Sites) : (∑' c : Ends, beforeBond n c x) < ∞ := by
  have h := beforeBond_sum_with_mass x n 0
  simp only [List.replicate_zero, criticalLadderMass_nil, mul_one, Nat.add_zero] at h
  rw [h]
  refine (ENNReal.tsum_le_tsum fun d => mul_le_mul' le_rfl (hReverse d n)).trans_lt ?_
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top (terminalTriangle_mass x |>.trans_lt hPlain) ENNReal.ofReal_lt_top

private theorem le_beforeBond_sum (A : Set Sites) (a x : Sites) (n : ℕ) :
    boundary A a (fun c => beforeBond n c x) ≤ ∑' c : Ends, beforeBond n c x := by
  apply ENNReal.tsum_le_tsum
  intro c
  split_ifs
  · apply mul_le_of_le_one_left'
    exact (ENNReal.ofReal_le_ofReal (measureReal_le_one : tau pc (c.2 - a) ≤ 1)).trans_eq ENNReal.ofReal_one
  · exact zero_le

private theorem tsum_dominated {I ι : Type*} [Countable I] {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → I → ℝ≥0∞} {g D : I → ℝ≥0∞} (hD : (∑' j, D j) < ∞)
    (hle : ∀ i j, f i j ≤ D j) (ht : ∀ j, Tendsto (fun i => f i j) l (𝓝 (g j))) :
    Tendsto (fun i => ∑' j, f i j) l (𝓝 (∑' j, g j)) := by
  let : MeasurableSpace I := ⊤
  let : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := Measure.count) (F := f) (f := g) D
    (Eventually.of_forall fun _ => measurable_of_countable _)
    (Eventually.of_forall fun i => ae_of_all _ (hle i)) (by rw [lintegral_count]; exact hD.ne)
    (ae_of_all _ ht)
  simpa only [lintegral_count] using h

private def StableTrace {ι : Type*} (l : Filter ι) (A : ι → Set Sites) (S : Set Sites) (a : Sites) : Prop :=
  ∀ᵐ ω ∂μ, ∀ᶠ i in l, ∀ z, Reach (Open criticalProbability ω) a z → (z ∈ A i ↔ z ∈ S)

private theorem stableTrace_of_siteMass {ι : Type*} {l : Filter ι} {A : ι → Set Sites} {S : Set Sites}
    {a : Sites} (hS : siteMass a S < ∞) (hSub : ∀ i, A i ⊆ S) (hCover : ∀ z ∈ S, ∀ᶠ i in l, z ∈ A i) :
    StableTrace l A S a := by
  filter_upwards [ae_finite_trace a S hS] with ω hFin
  have hF : ∀ᶠ i in l, ∀ z ∈ hFin.toFinset, z ∈ A i :=
    (eventually_all_finset _).mpr fun z hz => hCover z (hFin.mem_toFinset.mp hz).1
  exact hF.mono fun i hi z hz => ⟨fun hz' => hSub i hz', fun hzS => hi z (hFin.mem_toFinset.mpr ⟨hzS, hz⟩)⟩

private theorem positiveTerm_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {p : ι → unitInterval} (hp : ∀ i, p i ≤ criticalProbability)
    (hlim : Tendsto (fun i => (p i : ℝ)) l (𝓝 pc))
    (hPlain : BCHSS.plainTriangle pc < ∞) (hReverse : ReverseBounds)
    (n : ℕ) (a x : Sites) (A : ι → Set Sites) (S : Set Sites) (hS : StableTrace l A S a) :
    Tendsto (fun i => positiveTerm (p i) n (A i) a x) l (𝓝 (positiveTerm criticalProbability n S a x)) := by
  induction n generalizing a x A S with
  | zero =>
    let E (i : ι) := {ω : Labels | NoCut (p i) ω (A i) a x}
    let Ec := {ω : Labels | NoCut criticalProbability ω S a x}
    have hm (i : ι) := (noCut_measurable_param measurable_id (S := fun _ => A i)
      (fun _ => measurable_const) (p i) a x).setOf
    change Tendsto (fun i => μ (E i)) l (𝓝 (μ Ec))
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ) (l := l)
      (F := fun i => (E i).indicator (fun _ => 1)) (f := Ec.indicator (fun _ => 1)) (fun _ => 1)
      (Eventually.of_forall fun i => measurable_const.indicator (hm i))
      (Eventually.of_forall fun i => ae_of_all _ (fun ω => by
        by_cases h : ω ∈ E i <;> simp [h]))
      (by simp) ?_
    · have hEi (i : ι) : (∫⁻ ω, (E i).indicator (fun _ => 1) ω ∂μ) = μ (E i) :=
        (lintegral_indicator_const (hm i) 1).trans (one_mul _)
      have hEc : MeasurableSet Ec :=
        (noCut_measurable_param measurable_id (S := fun _ => S) (fun _ => measurable_const)
          criticalProbability a x).setOf
      have hEc' : (∫⁻ ω, Ec.indicator (fun _ => 1) ω ∂μ) = μ Ec :=
        (lintegral_indicator_const hEc 1).trans (one_mul _)
      simpa only [hEi, hEc'] using h
    · filter_upwards [hS, ae_critical_labels] with ω hTrace hω
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_noCut_varying hp hlim hω a x hTrace] with i hi
      simp [E, Ec, Set.indicator, hi]
  | succ n ih =>
    let D (c : Ends) := beforeBond n c x
    let K (b : Ends) := boundary univ a (fun c => BCHSS.B2 pc c.1 c.2 b.1 b.2)
    have hBound : (∑' e : Bonds, stepSummand K D e) < ∞ := by
      rw [tsum_stepSummand]
      simp only [D, sum_B1_beforeBond, K, boundary_succ]
      exact (le_beforeBond_sum univ a x (n + 1)).trans_lt (beforeBond_sum_lt_top hPlain hReverse (n + 1) x)
    let W (q : unitInterval) (B : Set Sites) (e : Bonds) (ω : Labels) :=
      if NoCut q ω B a (tail e) then positiveTerm q n (Cluster q ω e a) (head e) x else 0
    let F (q : unitInterval) (B : Set Sites) (e : Bonds) := ENNReal.ofReal (q : ℝ) * ∫⁻ ω, W q B e ω ∂μ
    simp only [positiveTerm, Function.iterate_succ_apply', pivotalStep]
    change Tendsto (fun i => ∑' e : Bonds, F (p i) (A i) e) l
      (𝓝 (∑' e : Bonds, F criticalProbability S e))
    apply tsum_dominated hBound
    · intro i e
      apply stepSummand_le (show (p i : ℝ) ≤ pc from hp i) (A i) a x e
        (fun S b => positiveTerm_le (p i) (hp i) n S b x)
      intro z
      refine (middle_prob_le (p i) (hp i) (A i) a e z).trans (ENNReal.tsum_le_tsum fun w => ?_)
      refine mul_le_mul' (ENNReal.tsum_le_tsum fun c => ?_) le_rfl
      simp [Set.mem_univ]
      split_ifs <;> simp
    · intro e
      let M := ∑' c : Ends, D c
      have hM : M < ∞ := beforeBond_sum_lt_top hPlain hReverse n x
      have hW (q : unitInterval) (B : Set Sites) : Measurable (W q B e) := by
        apply Measurable.ite (noCut_measurable_param measurable_id (S := fun _ => B)
          (fun _ => measurable_const) q a (tail e)).setOf _ measurable_const
        exact positiveTerm_measurable q n (head e) x (fun z => measurable_reachable (off_measurable q e) a z)
      have hWle (q : unitInterval) (hq : (q : ℝ) ≤ pc) (B : Set Sites) (ω : Labels) : W q B e ω ≤ M := by
        unfold W
        split_ifs
        · exact (positiveTerm_le q hq n _ _ _).trans (le_beforeBond_sum _ _ _ _)
        · exact zero_le
      have hPt : ∀ᵐ ω ∂μ, Tendsto (fun i => W (p i) (A i) e ω) l (𝓝 (W criticalProbability S e ω)) := by
        filter_upwards [hS, ae_critical_labels, ae_cluster_siteMass hPlain a (head e) e] with ω hTrace hω hMass
        have hCut := eventually_noCut_varying hp hlim hω a (tail e) hTrace
        have hSub (i : ι) : Cluster (p i) ω e a ⊆ Cluster criticalProbability ω e a :=
          fun z hz => Relation.ReflTransGen.mono (fun _ _ he => ⟨open_mono (hp i) he.1, he.2⟩) a z hz
        have hCover (z : Sites) (hz : z ∈ Cluster criticalProbability ω e a) :
            ∀ᶠ i in l, z ∈ Cluster (p i) ω e a :=
          (eventually_reach_iff hp hlim hω (fun u v => s(u,v) ≠ (BlancRenaudieHutchcroft.bond e).val) a z).mono
            (fun _ hi => hi.mpr hz)
        have hTail := ih (head e) x (fun i => Cluster (p i) ω e a) (Cluster criticalProbability ω e a)
          (stableTrace_of_siteMass hMass hSub hCover)
        by_cases hc : NoCut criticalProbability ω S a (tail e)
        · simp only [W, ite_eq_left hc]
          exact hTail.congr' (hCut.mono fun i hi => by simp only [ite_eq_left (hi.mpr hc)])
        · simp only [W, ite_eq_right hc]
          exact tendsto_const_nhds.congr' (hCut.mono fun i hi => by simp only [ite_eq_right (fun he => hc (hi.mp he))])
      have hInt := tendsto_lintegral_filter_of_dominated_convergence (μ := μ) (fun _ => M)
        (Eventually.of_forall fun i => hW (p i) (A i))
        (Eventually.of_forall fun i => ae_of_all _ (hWle (p i) (hp i) (A i)))
        (by simpa using hM.ne) hPt
      have hIntBound : (∫⁻ ω, W criticalProbability S e ω ∂μ) < ∞ :=
        (lintegral_mono (hWle criticalProbability le_rfl S)).trans_lt
          (show (∫⁻ _ : Labels, M ∂μ) < ∞ by simpa using hM)
      exact ENNReal.Tendsto.mul ((ENNReal.continuous_ofReal.tendsto pc).comp hlim)
        (Or.inr hIntBound.ne) hInt (Or.inr ENNReal.ofReal_ne_top)

/-- [PROVED] Each fixed order of the classical expansion converges along any filter
approaching `pc` from below. Consecutive independent copies have almost surely finite
intersection at criticality by the finite bubble bound. That intersection suffices to
stabilize the through-set tests. The reverse ladder gives domination for every fixed order. -/
theorem pivotalCoefficient_tendsto_critical {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {p : ι → unitInterval} (hp : ∀ i, p i ≤ criticalProbability)
    (hlim : Tendsto (fun i => (p i : ℝ)) l (𝓝 pc)) (hPlain : BCHSS.plainTriangle pc < ∞)
    (hReverse : ReverseBounds) (n : ℕ) (x : Sites) :
    Tendsto (fun i => (pivotalCoefficient (p i) n x).toReal) l
      (𝓝 (pivotalCoefficient criticalProbability n x).toReal) := by
  have hA : StableTrace l (fun _ : ι => univ) univ 0 := by
    exact ae_of_all _ fun _ => Eventually.of_forall fun _ _ _ => Iff.rfl
  have hn : pivotalCoefficient criticalProbability n x ≠ ∞ := by
    cases n with
    | zero =>
      by_cases hx : x = 0
      · simp [hx, pivotalCoefficient]
      · simp [pivotalCoefficient, hx, noCuttingProbability]
    | succ n =>
      exact ((positiveTerm_le criticalProbability le_rfl (n + 1) univ 0 x).trans
        (le_beforeBond_sum univ 0 x (n + 1))).trans_lt (beforeBond_sum_lt_top hPlain hReverse _ x) |>.ne
  apply (ENNReal.continuousAt_toReal hn).tendsto.comp
  cases n with
  | zero =>
    by_cases hx : x = 0
    · simp [pivotalCoefficient, hx, tendsto_const_nhds]
    · simpa only [pivotalCoefficient, ite_eq_right hx, positiveTerm, Function.iterate_zero_apply] using
        positiveTerm_tendsto hp hlim hPlain hReverse 0 0 x _ _ hA
  | succ n => exact positiveTerm_tendsto hp hlim hPlain hReverse (n + 1) 0 x _ _ hA

/-- [PROVED] Fixed-order left continuity at the critical probability. -/
theorem pivotalCoefficient_leftContinuous (hPlain : BCHSS.plainTriangle pc < ∞)
    (hReverse : ReverseBounds) (n : ℕ) (x : Sites) :
    Tendsto (fun p : unitInterval => (pivotalCoefficient p n x).toReal)
      (𝓝[Iic criticalProbability] criticalProbability) (𝓝 (pivotalCoefficient criticalProbability n x).toReal) := by
  rw [tendsto_nhdsWithin_iff_subtype (mem_Iic.mpr le_rfl)]
  exact pivotalCoefficient_tendsto_critical
    (p := fun q : Iic criticalProbability => q.val) (fun q => q.property)
    ((continuous_subtype_val.comp continuous_subtype_val).tendsto _) hPlain hReverse n x

/-- [PROVED] The finite identity and critical comparison give the critical Fourier
expansion when the signed coefficient has a finite absolute second moment. The
subcritical sequence is the one used in `criticalExpansion_of_classicalTerms`. -/
theorem criticalExpansion_of_classicalSecondMoment (hpc : pTwo < pc)
    (hIR : ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k)
    (hPlain : BCHSS.plainTriangle pc < ∞) (hReverse : ReverseBounds)
    (hMajorant : (∑' nx : ℕ × Sites, diagramMajorant nx.1 nx.2) < ∞)
    (hSecond : Summable (fun x => normsq x * |coefficient criticalProbability x|)) :
    Hara.CriticalExpansion (coefficient criticalProbability) := by
  have hmem (i : ℕ) : (approachProbability hpc i : ℝ) ∈ Ico pTwo pc := approachCritical_mem hpc i
  refine criticalExpansion_of_classicalTerms hpc hIR hMajorant
    (fun p hp => pivotalCoefficient_le_diagramMajorant p hp) ?_ hSecond ?_ ?_
  · exact pivotalCoefficient_tendsto_critical (fun i => (hmem i).2.le)
      (approachCritical_tendsto pTwo) hPlain hReverse
  · exact fun i m => pivotalRemainder_mass_le (approachProbability hpc i) (hmem i) (m + 1) (by omega)
  · exact fun i m x => finite_pivotal_identity (approachProbability hpc i) (hmem i) (m + 1) x

end MSF10.ClassicalLace
