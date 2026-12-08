import MSF10.ClassicalLaceSeries
import MSF10.PivotalIdentity

/-! The finite classical pivotal expansion on the nearest-neighbour lattice. -/

noncomputable section

namespace MSF10.ClassicalLace

open Filter Function MeasureTheory Set
open ProbabilityTheory (Indep_iff)
open MSF.Highdim (spreadGraph spreadLaw SpreadBond SpreadWgt)
open WP2 (Site)
open scoped Classical ENNReal

open private BlancRenaudieHutchcroft.bond BlancRenaudieHutchcroft.clusterOff
  BlancRenaudieHutchcroft.noCuttingBond BlancRenaudieHutchcroft.opened
  BlancRenaudieHutchcroft.via from MSF10.InputDefinitions
open private viaVertices noCuttingProbability pivotalStep opened_eq from MSF10.ClassicalLacePivotal
open private spreadLaw_probability measurable_reachable labelInfo measurableSet_labelInfo
  spreadLaw_indep_labels labelInfo_union from MSF.Highdim.ProofForestLower
open private connection connectionEvent connection_eq_tau cluster_finite_ae
  econv econv_ofReal conv_comm conv_nonneg summable_conv summable_conv_term
  J_nonneg J_summable from MSF10.OdeBlock
open private exteriorBonds openBondEvent openBond_info openBond_real directedStepEquiv
  from MSF10.PivotalIdentity
open private tau_nonneg unitSteps mem_unitSteps card_unitSteps from MSF10.Subcritical
open private pTwo_pos from MSF10.Bins

attribute [local instance] spreadLaw_probability

/-! ## The first cutting bond -/

private abbrev Sites := Site dd
private abbrev Bonds := BlancRenaudieHutchcroft.Oriented (spreadGraph dd 1)
private abbrev Labels := SpreadWgt dd 1
private abbrev μ := spreadLaw dd 1
private abbrev Reach := @Relation.ReflTransGen Sites
private abbrev Open (p : unitInterval) (ω : Labels) :=
  BlancRenaudieHutchcroft.opened (fun _ => p) ω
private abbrev tail (e : Bonds) := e.val.1
private abbrev head (e : Bonds) := e.val.2
private abbrev edge (e : Bonds) := BlancRenaudieHutchcroft.bond e
private abbrev C (p : unitInterval) (ω : Labels) (e : Bonds) (x : Sites) :=
  BlancRenaudieHutchcroft.clusterOff (fun _ => p) ω e x

private def within (R : Sites → Sites → Prop) (S : Set Sites) (a b : Sites) : Prop :=
  R a b ∧ a ∈ S ∧ b ∈ S

private def off (R : Sites → Sites → Prop) (e : Bonds) (a b : Sites) : Prop :=
  R a b ∧ s(a, b) ≠ (edge e).val

private def crossesAt (R : Sites → Sites → Prop) (S : Set Sites) (u v : Sites) : Prop :=
  ∀ ⦃a b⦄, R a b → a ∈ S → b ∉ S → a = u ∧ b = v

private def avoids (R : Sites → Sites → Prop) (A : Set Sites) (a b : Sites) : Prop :=
  a ∉ A ∧ b ∉ A ∧ Reach (within R Aᶜ) a b

private abbrev Via (p : unitInterval) (ω : Labels) (A : Set Sites) (x y : Sites) :=
  BlancRenaudieHutchcroft.via (fun _ => p) ω (viaVertices A) x y

private abbrev NoCut (p : unitInterval) (ω : Labels) (A : Set Sites) (x y : Sites) :=
  BlancRenaudieHutchcroft.noCuttingBond (fun _ => p) ω (viaVertices A) x y

private def Pivot (p : unitInterval) (ω : Labels) (x y : Sites) (e : Bonds) : Prop :=
  Open p ω (tail e) (head e) ∧ tail e ∈ C p ω e x ∧
    y ∈ C p ω e (head e) ∧ y ∉ C p ω e x

private theorem via_iff (p : unitInterval) (ω : Labels) (A : Set Sites) (x y : Sites) :
    Via p ω A x y ↔ Reach (Open p ω) x y ∧ ¬ avoids (Open p ω) A x y := by
  simp only [BlancRenaudieHutchcroft.via, viaVertices, avoids, mem_empty_iff_false,
    not_false_eq_true, imp_true_iff, and_true]
  rfl

private theorem noCut_iff (p : unitInterval) (ω : Labels) (A : Set Sites) (x y : Sites) :
    NoCut p ω A x y ↔ Via p ω A x y ∧
      ¬ ∃ e : Bonds, Pivot p ω x y e ∧ Via p ω A x (tail e) := by
  simp only [BlancRenaudieHutchcroft.noCuttingBond, Pivot, and_assoc]

private theorem open_symm (p : unitInterval) (ω : Labels) ⦃a b : Sites⦄ :
    Open p ω a b → Open p ω b a := by
  intro h
  obtain ⟨hab, ho⟩ := h
  exact ⟨hab.symm, by simpa only [Sym2.eq_swap (a := b) (b := a)] using ho⟩

private theorem cluster_subset (p : unitInterval) (ω : Labels) (e : Bonds) (x : Sites) :
    C p ω e x ⊆ {y | Reach (Open p ω) x y} :=
  fun _ h => Relation.ReflTransGen.mono (fun _ _ h' => h'.1) x _ h

private theorem cluster_crosses (p : unitInterval) (ω : Labels) (e : Bonds) (x : Sites)
    (hv : head e ∉ C p ω e x) : crossesAt (Open p ω) (C p ω e x) (tail e) (head e) := by
  intro a b hab ha hb
  have he : s(a, b) = (edge e).val := by
    by_contra hne
    exact hb (Relation.ReflTransGen.tail ha ⟨hab, hne⟩)
  rcases Sym2.eq_iff.mp he with h | h
  · exact h
  · exact (hv (by simpa only [← h.1] using ha)).elim

private theorem reach_cross {R : Sites → Sites → Prop} {S : Set Sites} {u v x y : Sites}
    (hCross : crossesAt R S u v) (hx : x ∈ S) (hy : y ∉ S) (h : Reach R x y) :
    Reach R x u ∧ R u v ∧ Reach R v y := by
  induction h with
  | refl => exact (hy hx).elim
  | @tail a b hxa hab ih =>
    by_cases ha : a ∈ S
    · obtain ⟨rfl, rfl⟩ := hCross hab ha hy
      exact ⟨hxa, hab, .refl⟩
    · obtain ⟨hu, huv, hva⟩ := ih ha
      exact ⟨hu, huv, hva.tail hab⟩

private theorem reach_within {R Q : Sites → Sites → Prop} {S : Set Sites} {u v x y : Sites}
    (hSymm : ∀ ⦃a b⦄, R a b → R b a) (hCross : crossesAt R S u v) (hQR : Q ≤ R)
    (hx : x ∈ S) (hy : y ∈ S) (h : Reach Q x y) : Reach (within Q S) x y := by
  have hstay : ∀ z, Reach Q x z →
      (z ∈ S → Reach (within Q S) x z) ∧ (z ∉ S → Reach (within Q S) x u) := by
    intro z hz
    induction hz with
    | refl => exact ⟨fun _ => .refl, fun hn => (hn hx).elim⟩
    | @tail a b _ hab ih =>
      by_cases ha : a ∈ S
      · exact ⟨fun hb => (ih.1 ha).tail ⟨hab, ha, hb⟩, fun hb =>
          (hCross (hQR a b hab) ha hb).1 ▸ ih.1 ha⟩
      · exact ⟨fun hb => (hCross (hSymm (hQR a b hab)) hb ha).1 ▸ ih.2 ha, fun _ => ih.2 ha⟩
  exact (hstay y h).1 hy

private theorem reach_off_of_outside {p : unitInterval} {ω : Labels} {e : Bonds} {x a b : Sites}
    (hu : tail e ∈ C p ω e x) (hv : head e ∉ C p ω e x)
    (ha : a ∉ C p ω e x) (hb : b ∉ C p ω e x) (h : Reach (Open p ω) a b) :
    Reach (off (Open p ω) e) a b := by
  have hCross : crossesAt (Open p ω) (C p ω e x)ᶜ (head e) (tail e) := by
    intro z w hzw hz hw
    have hw' : w ∈ C p ω e x := by simpa only [mem_compl_iff, not_not] using hw
    obtain ⟨hw', hz'⟩ := cluster_crosses p ω e x hv (open_symm p ω hzw) hw' hz
    exact ⟨hz', hw'⟩
  have h' := reach_within (open_symm p ω) hCross (fun _ _ h' => h') ha hb h
  refine h'.mono (fun z w hz => ⟨hz.1, ?_⟩) a b
  rintro hEq
  rcases Sym2.eq_iff.mp hEq with hzw | hzw
  · exact hz.2.1 (hzw.1.symm ▸ hu)
  · exact hz.2.2 (hzw.2.symm ▸ hu)

private theorem Pivot.head_outside {p : unitInterval} {ω : Labels} {x y : Sites} {e : Bonds}
    (he : Pivot p ω x y e) : head e ∉ C p ω e x :=
  fun hv => he.2.2.2 (Relation.ReflTransGen.trans hv he.2.2.1)

private theorem Pivot.conn {p : unitInterval} {ω : Labels} {x y : Sites} {e : Bonds}
    (he : Pivot p ω x y e) : Reach (Open p ω) x y :=
  (cluster_subset p ω e x he.2.1).trans ((cluster_subset p ω e (head e) he.2.2.1).head he.1)

private theorem pivot_of_conn {p : unitInterval} {ω : Labels} {x y : Sites} {e : Bonds}
    (hu : tail e ∈ C p ω e x) (hv : head e ∉ C p ω e x) (hy : y ∉ C p ω e x)
    (h : Reach (Open p ω) x y) : Pivot p ω x y e := by
  obtain ⟨_, ho, hr⟩ := reach_cross (cluster_crosses p ω e x hv) .refl hy h
  exact ⟨ho, hu, reach_off_of_outside hu hv hv hy hr, hy⟩

private theorem via_of_pivot {p : unitInterval} {ω : Labels} {A : Set Sites} {x y : Sites} {e : Bonds}
    (he : Pivot p ω x y e) (hu : Via p ω A x (tail e)) : Via p ω A x y := by
  refine (via_iff p ω A x y).mpr ⟨he.conn, fun hy => ?_⟩
  have hc : crossesAt (within (Open p ω) Aᶜ) (C p ω e x) (tail e) (head e) :=
    fun _ _ hab ha hb => cluster_crosses p ω e x he.head_outside hab.1 ha hb
  obtain ⟨hx, hstep, _⟩ := reach_cross hc .refl he.2.2.2 hy.2.2
  exact ((via_iff p ω A x (tail e)).mp hu).2 ⟨hy.1, hstep.2.1, hx⟩

private theorem pivot_in_cluster {p : unitInterval} {ω : Labels} {e f : Bonds} {x y : Sites}
    (hy : y ∈ C p ω e x) (hf : Pivot p ω x y f) :
    tail f ∈ C p ω e x ∧ head f ∈ C p ω e x := by
  have hc : crossesAt (off (Open p ω) e) (C p ω f x) (tail f) (head f) :=
    fun _ _ hab ha hb => cluster_crosses p ω f x hf.head_outside hab.1 ha hb
  obtain ⟨hu, ho, _⟩ := reach_cross hc .refl hf.2.2.2 hy
  exact ⟨hu, hu.tail ho⟩

private theorem earlier_cluster_ssubset {p : unitInterval} {ω : Labels} {x : Sites} {e f : Bonds}
    (heTail : tail e ∈ C p ω e x) (heHead : head e ∉ C p ω e x)
    (hf : Pivot p ω x (tail e) f) : C p ω f x ⊂ C p ω e x := by
  have hSub : C p ω f x ⊆ C p ω e x := by
    intro z hz
    by_contra hn
    have hc : crossesAt (off (Open p ω) f) (C p ω e x) (tail e) (head e) :=
      fun _ _ hab ha hb => cluster_crosses p ω e x heHead hab.1 ha hb
    exact hf.2.2.2 (reach_cross hc .refl hn hz).1
  exact ssubset_iff_subset_ne.mpr ⟨hSub, by
    intro heq
    exact hf.2.2.2 (heq.symm ▸ heTail)⟩

private theorem pivots_ordered {p : unitInterval} {ω : Labels} {x y : Sites} {e f : Bonds}
    (he : Pivot p ω x y e) (hf : Pivot p ω x y f) (hef : e ≠ f) :
    Pivot p ω x (tail f) e ∨ Pivot p ω x (tail e) f := by
  by_cases hu : tail f ∈ C p ω e x
  · right
    have hv : head f ∈ C p ω e x := by
      by_contra hn
      obtain ⟨h₁, h₂⟩ := cluster_crosses p ω e x he.head_outside hf.1 hu hn
      exact hef (Subtype.ext (Prod.ext h₁.symm h₂.symm))
    apply pivot_of_conn hf.2.1 hf.head_outside _ (cluster_subset p ω e x he.2.1)
    intro hTail
    have hOff (a b : Sites) (hab : off (Open p ω) e a b) (ha : a ∉ C p ω e x) :
        off (Open p ω) f a b := by
      refine ⟨hab.1, fun hEq => ?_⟩
      rcases Sym2.eq_iff.mp hEq with h | h
      · exact ha (h.1.symm ▸ hu)
      · exact ha (h.1.symm ▸ hv)
    have hReach : Reach (off (Open p ω) f) (head e) y := by
      have hAux (z : Sites) (h : Reach (off (Open p ω) e) (head e) z) :
          Reach (off (Open p ω) f) (head e) z ∧ z ∉ C p ω e x := by
        induction h with
        | refl => exact ⟨.refl, he.head_outside⟩
        | @tail a b _ hab ih =>
          have hba : off (Open p ω) e b a :=
            ⟨open_symm p ω hab.1, fun heq => hab.2 (Sym2.eq_swap.trans heq)⟩
          exact ⟨ih.1.tail (hOff a b hab ih.2), fun hb => ih.2 (Relation.ReflTransGen.tail hb hba)⟩
      exact (hAux y he.2.2.1).1
    have heOff : off (Open p ω) f (tail e) (head e) := by
      refine ⟨he.1, fun hEq => ?_⟩
      rcases Sym2.eq_iff.mp hEq with h | h
      · exact he.head_outside (h.2.symm ▸ hv)
      · exact he.head_outside (h.2.symm ▸ hu)
    exact hf.2.2.2 ((Relation.ReflTransGen.tail hTail heOff).trans hReach)
  · exact Or.inl (pivot_of_conn he.2.1 he.head_outside hu (cluster_subset p ω f x hf.2.1))

private def CuttingEvent (p : unitInterval) (A : Set Sites) (x y : Sites) (e : Bonds) : Set Labels :=
  {ω | NoCut p ω A x (tail e) ∧ Pivot p ω x y e}

private theorem cutting_partition {p : unitInterval} {ω : Labels} (A : Set Sites) (x y : Sites)
    (hFin : {z | Reach (Open p ω) x z}.Finite) :
    Via p ω A x y ↔ NoCut p ω A x y ∨ ∃ e : Bonds, ω ∈ CuttingEvent p A x y e := by
  constructor
  · intro hVia
    by_cases hNo : NoCut p ω A x y
    · exact Or.inl hNo
    · right
      have hSome : ∃ e : Bonds, Pivot p ω x y e ∧ Via p ω A x (tail e) := by
        by_contra hn
        exact hNo ((noCut_iff p ω A x y).mpr ⟨hVia, hn⟩)
      let candidate (n : ℕ) := ∃ e : Bonds, Pivot p ω x y e ∧ Via p ω A x (tail e) ∧ (C p ω e x).ncard = n
      have hExists : ∃ n, candidate n := by
        obtain ⟨e, he, hu⟩ := hSome
        exact ⟨_, e, he, hu, rfl⟩
      obtain ⟨e, he, hu, hm⟩ := Nat.find_spec hExists
      refine ⟨e, (noCut_iff p ω A x (tail e)).mpr ⟨hu, ?_⟩, he⟩
      rintro ⟨f, hf, hv⟩
      have hs := earlier_cluster_ssubset he.2.1 he.head_outside hf
      have hlt : (C p ω f x).ncard < Nat.find hExists :=
        hm ▸ ncard_lt_ncard hs (hFin.subset (cluster_subset p ω e x))
      have hfy : Pivot p ω x y f := pivot_of_conn hf.2.1 hf.head_outside
        (fun hc => he.2.2.2 (hs.subset hc)) he.conn
      exact Nat.find_min hExists hlt ⟨f, hfy, hv, rfl⟩
  · rintro (hn | ⟨e, hcut⟩)
    · exact hn.1
    · exact via_of_pivot hcut.2 hcut.1.1

private theorem cutting_disjoint (p : unitInterval) (A : Set Sites) (x y : Sites) :
    Pairwise (Disjoint on CuttingEvent p A x y) := by
  intro e f hef
  apply Set.disjoint_left.mpr
  intro ω he hf
  rcases pivots_ordered he.2 hf.2 hef with h | h
  · exact ((noCut_iff p ω A x (tail f)).mp hf.1).2 ⟨e, h, he.1.1⟩
  · exact ((noCut_iff p ω A x (tail e)).mp he.1).2 ⟨f, h, hf.1.1⟩

/-! ## Conditioning on the deleted cluster -/

private theorem open_measurable (p : unitInterval) (a b : Sites) :
    Measurable (fun ω : Labels => Open p ω a b) := by
  unfold Open BlancRenaudieHutchcroft.opened
  refine .exists fun h => ?_
  let i : SpreadBond dd 1 := ⟨s(a, b), h⟩
  change Measurable fun ω : Labels => (ω i : ℝ) ≤ (p : ℝ)
  exact (measurable_subtype_coe.comp (measurable_pi_apply i)).le' measurable_const

private theorem off_measurable (p : unitInterval) (e : Bonds) (a b : Sites) :
    Measurable (fun ω : Labels => off (Open p ω) e a b) :=
  (open_measurable p a b).and measurable_const

private theorem avoids_measurable (p : unitInterval) (A : Set Sites) (a b : Sites) :
    Measurable (fun ω : Labels => avoids (Open p ω) A a b) :=
  measurable_const.and (measurable_const.and (measurable_reachable
    (fun z w => (open_measurable p z w).and (measurable_const.and measurable_const)) a b))

private theorem via_measurable (p : unitInterval) (A : Set Sites) (a b : Sites) :
    Measurable (fun ω : Labels => Via p ω A a b) := by
  simp_rw [via_iff]
  exact (measurable_reachable (open_measurable p) a b).and (avoids_measurable p A a b).not

private theorem pivot_measurable (p : unitInterval) (e : Bonds) (a b : Sites) :
    Measurable (fun ω : Labels => Pivot p ω a b e) :=
  (open_measurable p _ _).and ((measurable_reachable (off_measurable p e) a (tail e)).and
    ((measurable_reachable (off_measurable p e) (head e) b).and
      (measurable_reachable (off_measurable p e) a b).not))

private theorem noCut_measurable (p : unitInterval) (A : Set Sites) (a b : Sites) :
    Measurable (fun ω : Labels => NoCut p ω A a b) := by
  simp_rw [noCut_iff]
  exact (via_measurable p A a b).and
    (Measurable.exists fun e => (pivot_measurable p e a b).and (via_measurable p A a (tail e))).not

private theorem cutting_measurable (p : unitInterval) (A : Set Sites) (x y : Sites) (e : Bonds) :
    MeasurableSet (CuttingEvent p A x y e) :=
  ((noCut_measurable p A x (tail e)).and (pivot_measurable p e x y)).setOf

private theorem cluster_finite {p : unitInterval} (hτ : Summable (tau p)) :
    ∀ᵐ ω ∂μ, ∀ x : Sites, {z | Reach (Open p ω) x z}.Finite := by
  filter_upwards [cluster_finite_ae hτ] with ω hω x
  exact (hω x).subset fun z hz => hz.mono (fun a b => (opened_eq p ω a b).mp) x z

private def clusterSlice (p : unitInterval) (x : Sites) (e : Bonds) (S : Finset Sites) : Set Labels :=
  {ω | C p ω e x = (S : Set Sites)}

private theorem clusterSlice_measurable (p : unitInterval) (x : Sites) (e : Bonds) (S : Finset Sites) :
    MeasurableSet (clusterSlice p x e S) := by
  change MeasurableSet {ω | C p ω e x = (S : Set Sites)}
  simp_rw [Set.ext_iff]
  refine (Measurable.forall fun z => ?_).setOf
  change Measurable (fun ω : Labels => Reach (off (Open p ω) e) x z ↔ z ∈ (S : Set Sites))
  by_cases hz : z ∈ (S : Set Sites)
  · simpa only [hz, iff_true] using measurable_reachable (off_measurable p e) x z
  · simpa only [hz, iff_false] using (measurable_reachable (off_measurable p e) x z).not

private def exposedBonds (e : Bonds) (S : Set Sites) : Set (SpreadBond dd 1) :=
  (exteriorBonds S)ᶜ \ {edge e}

private theorem opened_congr {p : unitInterval} {ω η : Labels} {E : Set (SpreadBond dd 1)}
    {a b : Sites} (hEq : EqOn ω η E) (hE : ∀ h : (spreadGraph dd 1).Adj a b,
      (⟨s(a, b), h⟩ : SpreadBond dd 1) ∈ E) : Open p ω a b ↔ Open p η a b :=
  exists_congr fun h => by rw [hEq (hE h)]

private theorem exposedBonds_mem {e : Bonds} {S : Set Sites} {a b : Sites}
    (hab : (spreadGraph dd 1).Adj a b) (ha : a ∈ S) (hne : s(a, b) ≠ (edge e).val) :
    (⟨s(a, b), hab⟩ : SpreadBond dd 1) ∈ exposedBonds e S := by
  refine ⟨fun h => h a (Sym2.mem_mk_left a b) ha, fun h => ?_⟩
  exact hne (congrArg Subtype.val (mem_singleton_iff.mp h))

private theorem clusterSlice_stable {p : unitInterval} {x : Sites} {e : Bonds} {S : Finset Sites}
    {ω η : Labels} (hEq : EqOn ω η (exposedBonds e S)) (hω : ω ∈ clusterSlice p x e S) :
    η ∈ clusterSlice p x e S := by
  change C p ω e x = (S : Set Sites) at hω
  change C p η e x = (S : Set Sites)
  rw [← hω]
  have hStep {a b : Sites} (ha : a ∈ C p ω e x) :
      off (Open p ω) e a b ↔ off (Open p η) e a b := by
    refine and_congr_left fun hne => opened_congr hEq fun hab => exposedBonds_mem hab (hω ▸ ha) hne
  ext z
  constructor
  · intro hz
    change Reach (off (Open p η) e) x z at hz
    induction hz with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact Relation.ReflTransGen.tail ih ((hStep ih).mpr hab)
  · intro hz
    change Reach (off (Open p ω) e) x z at hz
    induction hz with
    | refl => exact Relation.ReflTransGen.refl
    | tail hxa hab ih => exact Relation.ReflTransGen.tail ih ((hStep hxa).mp hab)

private theorem noCut_congr_cluster {p : unitInterval} {ω η : Labels} {e : Bonds} {A S : Set Sites}
    {x y : Sites} (hω : C p ω e x = S) (hη : C p η e x = S)
    (hHead : head e ∉ S) (hy : y ∈ S) (hEq : EqOn ω η (exposedBonds e S)) :
    NoCut p ω A x y ↔ NoCut p η A x y := by
  have hx : x ∈ S := hω ▸ (Relation.ReflTransGen.refl : x ∈ C p ω e x)
  have hOpen (a b : Sites) (ha : a ∈ S) (hb : b ∈ S) : Open p ω a b ↔ Open p η a b := by
    refine opened_congr hEq fun hab => exposedBonds_mem hab ha fun he => ?_
    rcases Sym2.eq_iff.mp he with h | h
    · exact hHead (by simpa only [← h.2] using hb)
    · exact hHead (by simpa only [← h.1] using ha)
  have hCrossω : crossesAt (Open p ω) S (tail e) (head e) := by
    rw [← hω]
    exact cluster_crosses p ω e x (hω.symm ▸ hHead)
  have hCrossη : crossesAt (Open p η) S (tail e) (head e) := by
    rw [← hη]
    exact cluster_crosses p η e x (hη.symm ▸ hHead)
  have hReach {R Q : Sites → Sites → Prop} (hR : R ≤ Open p ω) (hQ : Q ≤ Open p η)
      (hRel : ∀ a b, a ∈ S → b ∈ S → (R a b ↔ Q a b)) {a b : Sites}
      (ha : a ∈ S) (hb : b ∈ S) : Reach R a b ↔ Reach Q a b := by
    exact ⟨fun h => (reach_within (open_symm p ω) hCrossω hR ha hb h).mono
      (fun z w hr => (hRel z w hr.2.1 hr.2.2).mp hr.1) a b,
      fun h => (reach_within (open_symm p η) hCrossη hQ ha hb h).mono
        (fun z w hr => (hRel z w hr.2.1 hr.2.2).mpr hr.1) a b⟩
  have hVia {z : Sites} (hz : z ∈ S) : Via p ω A x z ↔ Via p η A x z := by
    simp only [via_iff, avoids]
    exact and_congr (hReach (fun _ _ h => h) (fun _ _ h => h) hOpen hx hz)
      (not_congr (and_congr_right fun _ => and_congr_right fun _ => hReach
        (fun _ _ h => h.1) (fun _ _ h => h.1) (fun a b ha hb => and_congr_left (fun _ => hOpen a b ha hb)) hx hz))
  have hOff (f : Bonds) {a b : Sites} (ha : a ∈ S) (hb : b ∈ S) :
      b ∈ C p ω f a ↔ b ∈ C p η f a :=
    hReach (fun _ _ h => h.1) (fun _ _ h => h.1)
      (fun z w hz hw => and_congr_left (fun _ => hOpen z w hz hw)) ha hb
  have hPivot (f : Bonds) (hu : tail f ∈ S) (hv : head f ∈ S) :
      Pivot p ω x y f ↔ Pivot p η x y f :=
    and_congr (hOpen _ _ hu hv) (and_congr (hOff f hx hu)
      (and_congr (hOff f hv hy) (not_congr (hOff f hx hy))))
  rw [noCut_iff, noCut_iff]
  refine and_congr (hVia hy) (not_congr (exists_congr fun f => ?_))
  constructor
  · rintro ⟨h, hf⟩
    obtain ⟨hu, hv⟩ := pivot_in_cluster (hω.symm ▸ hy) h
    exact ⟨(hPivot f (hω ▸ hu) (hω ▸ hv)).mp h, (hVia (hω ▸ hu)).mp hf⟩
  · rintro ⟨h, hf⟩
    obtain ⟨hu, hv⟩ := pivot_in_cluster (hη.symm ▸ hy) h
    exact ⟨(hPivot f (hη ▸ hu) (hη ▸ hv)).mpr h, (hVia (hη ▸ hu)).mpr hf⟩

private def noCutSlice (p : unitInterval) (A : Set Sites) (x : Sites) (e : Bonds)
    (S : Finset Sites) : Set Labels := clusterSlice p x e S ∩ {ω | NoCut p ω A x (tail e)}

private theorem noCutSlice_measurable (p : unitInterval) (A : Set Sites) (x : Sites) (e : Bonds)
    (S : Finset Sites) : MeasurableSet (noCutSlice p A x e S) :=
  (clusterSlice_measurable p x e S).inter (noCut_measurable p A x (tail e)).setOf

private theorem noCutSlice_info (p : unitInterval) (A : Set Sites) (x : Sites) (e : Bonds)
    (S : Finset Sites) (hu : tail e ∈ (S : Set Sites)) (hv : head e ∉ (S : Set Sites)) :
    MeasurableSet[labelInfo (exposedBonds e S)] (noCutSlice p A x e S) := by
  refine measurableSet_labelInfo (noCutSlice_measurable p A x e S) fun ω η hEq ⟨hω, hNo⟩ => ?_
  have hη := clusterSlice_stable hEq hω
  exact ⟨hη, (noCut_congr_cluster hω hη hv hu hEq).mp hNo⟩

private def exteriorEvent (p : unitInterval) (S : Set Sites) (a b : Sites) : Set Labels :=
  {ω | avoids (Open p ω) S a b}

private theorem exteriorEvent_info (p : unitInterval) (S : Set Sites) (a b : Sites) :
    MeasurableSet[labelInfo (exteriorBonds S)] (exteriorEvent p S a b) := by
  refine measurableSet_labelInfo (avoids_measurable p S a b).setOf fun ω η hEq ⟨ha, hb, hr⟩ => ?_
  refine ⟨ha, hb, hr.mono (fun z w hz => ⟨?_, hz.2⟩) a b⟩
  refine (opened_congr hEq fun h t ht => ?_).mp hz.1
  rcases Sym2.mem_iff.mp ht with rfl | rfl
  · exact hz.2.1
  · exact hz.2.2

private theorem open_edge_iff (p : unitInterval) (ω : Labels) (e : Bonds) :
    Open p ω (tail e) (head e) ↔ ω ∈ openBondEvent p (edge e) :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨e.property, h⟩⟩

private theorem pivot_iff_exterior {p : unitInterval} {ω : Labels} {x y : Sites} {e : Bonds}
    {S : Set Sites} (hS : C p ω e x = S) (hu : tail e ∈ S) (hv : head e ∉ S) :
    Pivot p ω x y e ↔ ω ∈ openBondEvent p (edge e) ∧ ω ∈ exteriorEvent p S (head e) y := by
  have hCross : crossesAt (Open p ω) Sᶜ (head e) (tail e) := by
    intro a b hab ha hb
    have hb' : b ∈ S := by simpa only [mem_compl_iff, not_not] using hb
    obtain ⟨h₁, h₂⟩ := cluster_crosses p ω e x (hS.symm ▸ hv) (open_symm p ω hab)
      (hS.symm ▸ hb') (hS.symm ▸ ha)
    exact ⟨h₂, h₁⟩
  constructor
  · intro h
    have hy : y ∉ S := hS ▸ h.2.2.2
    exact ⟨(open_edge_iff p ω e).mp h.1, hv, hy, reach_within (open_symm p ω) hCross
      (fun _ _ h' => h') hv hy (cluster_subset p ω e (head e) h.2.2.1)⟩
  · rintro ⟨ho, _, hy, hr⟩
    refine ⟨(open_edge_iff p ω e).mpr ho, hS.symm ▸ hu, ?_, hS.symm ▸ hy⟩
    exact reach_off_of_outside (hS.symm ▸ hu) (hS.symm ▸ hv) (hS.symm ▸ hv) (hS.symm ▸ hy)
      (hr.mono (fun _ _ h => h.1) (head e) y)

private theorem tail_in_cluster {p : unitInterval} {ω : Labels} {x : Sites} {e : Bonds}
    (hv : head e ∉ C p ω e x) (h : Reach (Open p ω) x (tail e)) : tail e ∈ C p ω e x := by
  by_contra hu
  have hStay {y : Sites} (hy : Reach (Open p ω) x y) : y ∈ C p ω e x := by
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      by_contra hb
      exact hu (by simpa only [← (cluster_crosses p ω e x hv hab ih hb).1] using ih)
  exact hu (hStay h)

private theorem measure_cutting_slice (p : unitInterval) (A : Set Sites) (x y : Sites) (e : Bonds)
    (S : Finset Sites) :
    μ (clusterSlice p x e S ∩ CuttingEvent p A x y e) = ENNReal.ofReal (p : ℝ) *
      (μ (noCutSlice p A x e S) * μ (exteriorEvent p S (head e) y)) := by
  let E := openBondEvent p (edge e)
  let N := noCutSlice p A x e S
  let O := exteriorEvent p S (head e) y
  have hSet : clusterSlice p x e S ∩ CuttingEvent p A x y e = (E ∩ N) ∩ O := by
    ext ω
    constructor
    · rintro ⟨hs, hn, hp⟩
      obtain ⟨ho, hext⟩ := (pivot_iff_exterior hs (hs ▸ hp.2.1) (hs ▸ hp.head_outside)).mp hp
      exact ⟨⟨ho, hs, hn⟩, hext⟩
    · rintro ⟨⟨ho, hs, hn⟩, hext⟩
      have hv : head e ∉ C p ω e x := (hs : C p ω e x = (S : Set Sites)).symm ▸ hext.1
      have hu := tail_in_cluster hv hn.1.1
      exact ⟨hs, hn, (pivot_iff_exterior hs (hs ▸ hu) hext.1).mpr ⟨ho, hext⟩⟩
  rw [hSet]
  change μ ((E ∩ N) ∩ O) = _
  have hO : MeasurableSet[labelInfo (exteriorBonds (S : Set Sites))] O := exteriorEvent_info _ _ _ _
  have hE : MeasurableSet[labelInfo ({edge e} : Set (SpreadBond dd 1))] E := openBond_info _ _
  have hp : μ E = ENNReal.ofReal (p : ℝ) := by
    rw [← openBond_real (p := (p : ℝ)) p.property (edge e), Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ E)]
  by_cases hv : head e ∈ (S : Set Sites)
  · have hEmpty : O = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => h.1 hv
    simp [hEmpty, O] at *
  by_cases hu : tail e ∈ (S : Set Sites)
  · have hN := noCutSlice_info p A x e S hu hv
    have hd₁ : Disjoint ({edge e} : Set (SpreadBond dd 1)) (exposedBonds e S) := by
      rw [Set.disjoint_singleton_left]
      exact fun h => h.2 (mem_singleton _)
    have hd₂ : Disjoint (({edge e} : Set (SpreadBond dd 1)) ∪ exposedBonds e S)
        (exteriorBonds (S : Set Sites)) := by
      refine disjoint_union_left.mpr ⟨Set.disjoint_singleton_left.mpr ?_, ?_⟩
      · exact fun h => h (tail e) (Sym2.mem_mk_left _ _) hu
      · exact Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.1 h₂
    have hEN : MeasurableSet[labelInfo (({edge e} : Set (SpreadBond dd 1)) ∪ exposedBonds e S)]
        (E ∩ N) := by
      rw [labelInfo_union]
      exact ((le_sup_left : labelInfo ({edge e} : Set (SpreadBond dd 1)) ≤ _) _ hE).inter
        ((le_sup_right : labelInfo (exposedBonds e S) ≤ _) _ hN)
    rw [(Indep_iff ..).mp (spreadLaw_indep_labels hd₂) _ _ hEN hO,
      (Indep_iff ..).mp (spreadLaw_indep_labels hd₁) _ _ hE hN, hp, mul_assoc]
  · have hEmpty : N = ∅ := eq_empty_iff_forall_notMem.mpr fun ω ⟨hs, hn⟩ => by
      have hout : head e ∉ C p ω e x := (hs : C p ω e x = (S : Set Sites)).symm ▸ hv
      exact hu (hs ▸ tail_in_cluster hout hn.1.1)
    change μ ((E ∩ N) ∩ O) = ENNReal.ofReal (p : ℝ) * (μ N * μ O)
    simp [hEmpty]

private theorem measure_cluster_slices {p : unitInterval} (hτ : Summable (tau p))
    (x : Sites) (e : Bonds) {E : Set Labels} (hE : MeasurableSet E) :
    (∑' S : Finset Sites, μ (clusterSlice p x e S ∩ E)) = μ E := by
  have hAe : (⋃ S : Finset Sites, clusterSlice p x e S ∩ E) =ᵐ[μ] E := by
    filter_upwards [cluster_finite hτ] with ω hω
    apply propext
    refine ⟨fun h => (mem_iUnion.mp h).choose_spec.2, fun h => ?_⟩
    have hFin := (hω x).subset (cluster_subset p ω e x)
    exact mem_iUnion.mpr ⟨hFin.toFinset, hFin.coe_toFinset.symm, h⟩
  have hDisj : Pairwise (Disjoint on fun S : Finset Sites => clusterSlice p x e S ∩ E) := by
    intro S T hST
    exact Set.disjoint_left.mpr fun ω hS hT => hST (Finset.coe_injective
      ((show C p ω e x = (S : Set Sites) from hS.1).symm.trans hT.1))
  rw [← measure_iUnion hDisj (fun S => (clusterSlice_measurable p x e S).inter hE), measure_congr hAe]

private theorem lintegral_cluster_slices {p : unitInterval} (hτ : Summable (tau p))
    (x : Sites) (e : Bonds) {E : Set Labels} (hE : MeasurableSet E) (F : Set Sites → ℝ≥0∞) :
    (∫⁻ ω, (if ω ∈ E then F (C p ω e x) else 0) ∂μ) =
      ∑' S : Finset Sites, F S * μ (clusterSlice p x e S ∩ E) := by
  let term (S : Finset Sites) := (clusterSlice p x e S ∩ E).indicator (fun _ : Labels => F S)
  have hMeas (S : Finset Sites) : Measurable (term S) :=
    measurable_const.indicator ((clusterSlice_measurable p x e S).inter hE)
  have hAe : (fun ω => if ω ∈ E then F (C p ω e x) else 0) =ᵐ[μ]
      fun ω => ∑' S, term S ω := by
    filter_upwards [cluster_finite hτ] with ω hω
    let hFin := (hω x).subset (cluster_subset p ω e x)
    by_cases h : ω ∈ E
    · have hMem : ω ∈ clusterSlice p x e hFin.toFinset ∩ E := ⟨hFin.coe_toFinset.symm, h⟩
      rw [ite_eq_left h, tsum_eq_single hFin.toFinset]
      · rw [show term hFin.toFinset ω = F (hFin.toFinset : Set Sites) from
          indicator_of_mem hMem _, hFin.coe_toFinset]
      · intro S hS
        apply indicator_of_notMem _
        intro hz
        exact hS (Finset.coe_injective ((show C p ω e x = (S : Set Sites) from hz.1).symm.trans
          hFin.coe_toFinset.symm))
    · simp [h, term]
  rw [lintegral_congr_ae hAe, lintegral_tsum (fun S => (hMeas S).aemeasurable)]
  exact tsum_congr fun S => lintegral_indicator_const ((clusterSlice_measurable p x e S).inter hE) _

private abbrev through (p : unitInterval) (A : Set Sites) :=
  BlancRenaudieHutchcroft.onlyVia (fun _ => p) (viaVertices A)

private abbrev line (p : unitInterval) (z : Sites) : ℝ≥0∞ := ENNReal.ofReal (tau p z)

private theorem measure_open_connection (p : unitInterval) (x y : Sites) :
    μ {ω | Reach (Open p ω) x y} = line p (y - x) := by
  change μ _ = ENNReal.ofReal (tau (p : ℝ) (y - x))
  rw [← connection_eq_tau]
  change μ _ = ENNReal.ofReal (μ.real (connectionEvent p x y))
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  congr 1
  ext ω
  exact ⟨fun h => Relation.ReflTransGen.mono (fun a b => (opened_eq p ω a b).mp) x y h,
    fun h => Relation.ReflTransGen.mono (fun a b => (opened_eq p ω a b).mpr) x y h⟩

private theorem through_le_line (p : unitInterval) (A : Set Sites) (x y : Sites) :
    through p A x y ≤ line p (y - x) := by
  rw [← measure_open_connection]
  exact measure_mono fun _ h => h.1

private theorem through_add_exterior (p : unitInterval) (A : Set Sites) (x y : Sites) :
    through p A x y + μ (exteriorEvent p A x y) = line p (y - x) := by
  rw [← measure_open_connection]
  change μ {ω | Via p ω A x y} + μ (exteriorEvent p A x y) = _
  have hd : Disjoint {ω | Via p ω A x y} (exteriorEvent p A x y) :=
    Set.disjoint_left.mpr fun ω hV hE => ((via_iff p ω A x y).mp hV).2 hE
  rw [← measure_union hd (avoids_measurable p A x y).setOf]
  congr 1
  ext ω
  simp only [mem_union, mem_ofPred_eq, via_iff, exteriorEvent]
  exact ⟨fun h => h.elim And.left (fun hE => hE.2.2.mono (fun _ _ h' => h'.1) x y),
    fun h => by by_cases hE : avoids (Open p ω) A x y
                · exact Or.inr hE
                · exact Or.inl ⟨h, hE⟩⟩

private theorem through_univ (p : unitInterval) (x y : Sites) :
    through p univ x y = line p (y - x) := by
  have hE : exteriorEvent p univ x y = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => h.1 (mem_univ _)
  simpa only [hE, measure_empty, add_zero] using through_add_exterior p univ x y

private theorem noCut_le_through (p : unitInterval) (A : Set Sites) (x y : Sites) :
    noCuttingProbability p A x y ≤ through p A x y := measure_mono fun _ h => h.1

private theorem measure_cutting_partition {p : unitInterval} (hτ : Summable (tau p))
    (A : Set Sites) (x y : Sites) :
    through p A x y = noCuttingProbability p A x y + ∑' e, μ (CuttingEvent p A x y e) := by
  let N := {ω | NoCut p ω A x y}
  have hAe : {ω | Via p ω A x y} =ᵐ[μ] (N ∪ ⋃ e, CuttingEvent p A x y e) := by
    filter_upwards [cluster_finite hτ] with ω hω
    apply propext
    simpa only [N, mem_union, mem_iUnion, mem_ofPred_eq] using cutting_partition A x y (hω x)
  have hd : Disjoint N (⋃ e, CuttingEvent p A x y e) := by
    refine Set.disjoint_left.mpr fun ω hN hE => ?_
    obtain ⟨e, he⟩ := mem_iUnion.mp hE
    exact ((noCut_iff p ω A x y).mp hN).2 ⟨e, he.2, he.1.1⟩
  change μ {ω | Via p ω A x y} = μ N + _
  rw [measure_congr hAe, measure_union hd (.iUnion (cutting_measurable p A x y)),
    measure_iUnion (cutting_disjoint p A x y) (cutting_measurable p A x y)]

/-! ## The positive recursion and its last-bond kernel -/

private abbrev Kernel := Set Sites → Sites → Sites → ℝ≥0∞

private abbrev openWeight (p : unitInterval) := ENNReal.ofReal (p : ℝ)

private def sliceWeight (p : unitInterval) (A : Set Sites) (x : Sites) (e : Bonds) (S : Finset Sites) : ℝ≥0∞ :=
  openWeight p * μ (noCutSlice p A x e S)

private theorem step_eq {p : unitInterval} (hτ : Summable (tau p)) (F : Kernel)
    (A : Set Sites) (x y : Sites) :
    pivotalStep p F A x y = ∑' j : Bonds × Finset Sites,
      sliceWeight p A x j.1 j.2 * F j.2 (head j.1) y := by
  rw [pivotalStep, ENNReal.tsum_prod']
  refine tsum_congr fun e => ?_
  let E := {ω | NoCut p ω A x (tail e)}
  change (openWeight p * ∫⁻ ω, (if ω ∈ E then F (C p ω e x) (head e) y else 0) ∂μ) = _
  rw [lintegral_cluster_slices hτ x e (noCut_measurable p A x (tail e)).setOf (fun S => F S (head e) y),
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun S => by simp only [sliceWeight, noCutSlice]; ac_rfl

private theorem step_mono (p : unitInterval) : Monotone (pivotalStep p : Kernel → Kernel) := by
  intro F G hFG A x y
  refine ENNReal.tsum_le_tsum fun e => mul_le_mul' le_rfl (lintegral_mono fun ω => ?_)
  split
  · exact hFG _ _ _
  · exact le_rfl

private theorem step_add {p : unitInterval} (hτ : Summable (tau p)) (F G : Kernel) :
    pivotalStep p (F + G) = pivotalStep p F + pivotalStep p G := by
  funext A x y
  simp only [Pi.add_apply, step_eq hτ, mul_add, ENNReal.tsum_add]

private def bondSum (p : unitInterval) (F : Kernel) (A : Set Sites) (x y : Sites) : ℝ≥0∞ :=
  ∑' e : Bonds, openWeight p * F A x (tail e) * line p (y - head e)

private theorem sum_sliceWeight {p : unitInterval} (hτ : Summable (tau p))
    (A : Set Sites) (x : Sites) (e : Bonds) :
    (∑' S, sliceWeight p A x e S) = openWeight p * noCuttingProbability p A x (tail e) := by
  simp only [sliceWeight, ENNReal.tsum_mul_left]
  exact congrArg (openWeight p * ·) (measure_cluster_slices hτ x e (noCut_measurable p A x (tail e)).setOf)

private theorem bondSum_noCut_eq {p : unitInterval} (hτ : Summable (tau p))
    (A : Set Sites) (x y : Sites) :
    bondSum p (noCuttingProbability p) A x y = ∑' j : Bonds × Finset Sites,
      sliceWeight p A x j.1 j.2 * line p (y - head j.1) := by
  rw [bondSum, ENNReal.tsum_prod']
  refine tsum_congr fun e => ?_
  change _ = ∑' S : Finset Sites, sliceWeight p A x e S * line p (y - head e)
  rw [ENNReal.tsum_mul_right, sum_sliceWeight hτ]

/-- [PROVED] The positive form of the first-pivotal decomposition, BCHSS v1,
Lemma 3.2 and (3.27)–(3.30). The exposed cluster is finite almost surely under
the subcritical summability hypothesis. Its slice with the no-cutting event
depends on the queried bonds, while the exterior path and the chosen bond
use two disjoint sets of labels. -/
private theorem first_pivotal {p : unitInterval} (hτ : Summable (tau p)) :
    through p + pivotalStep p (through p) = noCuttingProbability p + bondSum p (noCuttingProbability p) := by
  funext A x y
  simp only [Pi.add_apply]
  rw [measure_cutting_partition hτ, step_eq hτ, bondSum_noCut_eq hτ, add_assoc]
  congr 1
  have hCut (e : Bonds) : μ (CuttingEvent p A x y e) = ∑' S,
      sliceWeight p A x e S * μ (exteriorEvent p S (head e) y) := by
    rw [← measure_cluster_slices hτ x e (cutting_measurable p A x y e)]
    exact tsum_congr fun S => (measure_cutting_slice p A x y e S).trans (mul_assoc _ _ _).symm
  simp_rw [hCut]
  rw [← ENNReal.tsum_prod' (f := fun j : Bonds × Finset Sites =>
    sliceWeight p A x j.1 j.2 * μ (exteriorEvent p j.2 (head j.1) y)), ← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  rw [← mul_add, add_comm (μ (exteriorEvent p j.2 (head j.1) y)), through_add_exterior]

private theorem step_through_le_bondSum {p : unitInterval} (hτ : Summable (tau p)) :
    pivotalStep p (through p) ≤ bondSum p (noCuttingProbability p) := by
  intro A x y
  rw [step_eq hτ, bondSum_noCut_eq hτ]
  exact ENNReal.tsum_le_tsum fun j => mul_le_mul' le_rfl (through_le_line p j.2 (head j.1) y)

private def lastBondKernel (p : unitInterval) (z : Sites) : ℝ≥0∞ :=
  ∑' d : ↥(unitSteps dd), openWeight p * line p (z - d.val)

private theorem bondSum_eq_econv (p : unitInterval) (F : Kernel) (A : Set Sites) (x y : Sites) :
    bondSum p F A x y = econv (lastBondKernel p) (F A x) y := by
  have hReindex : bondSum p F A x y = ∑' du : ↥(unitSteps dd) × Sites,
      openWeight p * F A x du.2 * line p (y - (du.2 + du.1.val)) :=
    (directedStepEquiv.symm.tsum_eq
      (fun e : Bonds => openWeight p * F A x (tail e) * line p (y - head e))).symm
  rw [hReindex, ENNReal.tsum_prod', ENNReal.tsum_comm, econv]
  apply tsum_congr
  intro u
  rw [lastBondKernel, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun d => ?_
  change openWeight p * F A x u * line p (y - (u + d.val)) =
    openWeight p * line p (y - u - d.val) * F A x u
  rw [sub_add_eq_sub_sub]
  ac_rfl

private theorem step_bondSum {p : unitInterval} (hτ : Summable (tau p)) (F : Kernel) :
    pivotalStep p (bondSum p F) = bondSum p (pivotalStep p F) := by
  funext A x y
  rw [step_eq hτ, bondSum_eq_econv]
  simp only [bondSum_eq_econv, econv, step_eq hτ, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun u => tsum_congr fun j => ?_
  ac_rfl

private theorem lastBondKernel_mass {p : unitInterval} (hτ : Summable (tau p)) :
    (∑' z, lastBondKernel p z) = ENNReal.ofReal (20 * (p : ℝ) * chi p) := by
  have hChi (d : Sites) : (∑' z, line p (z - d)) = ENNReal.ofReal (chi p) :=
    ((Equiv.subRight d).tsum_eq (line p)).trans
      (ENNReal.ofReal_tsum_of_nonneg (tau_nonneg p) hτ).symm
  simp only [lastBondKernel]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, hChi]
  have hCard : (Finset.univ : Finset ↥(unitSteps dd)).card = 20 := by
    change Fintype.card ↥(unitSteps dd) = 20
    rw [Fintype.card_coe, card_unitSteps]
    rfl
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, hCard]
  rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) p.property.1),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 20), ENNReal.ofReal_ofNat, Nat.cast_ofNat]
  ac_rfl

private theorem bondSum_mass (p : unitInterval) (F : Kernel) (A : Set Sites) (x : Sites) :
    (∑' y, bondSum p F A x y) = (∑' z, lastBondKernel p z) * (∑' y, F A x y) := by
  simp only [bondSum_eq_econv, econv]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_right]
  have hShift (u : Sites) : (∑' y, lastBondKernel p (y - u)) = ∑' z, lastBondKernel p z :=
    (Equiv.subRight u).tsum_eq (lastBondKernel p)
  simp only [hShift, ENNReal.tsum_mul_left]

private theorem lastBondKernel_eq {p : unitInterval} (hτ : Summable (tau p)) :
    lastBondKernel p = ENNReal.ofReal ∘ fun z => (20 * (p : ℝ)) * conv J (tau p) z := by
  funext z
  have h := congrFun (econv_ofReal hτ J_summable (tau_nonneg p) J_nonneg) z
  change _ = ENNReal.ofReal (conv (tau p) J z) at h
  rw [Function.comp_apply, ENNReal.ofReal_mul (mul_nonneg (by norm_num) p.property.1), conv_comm J, ← h]
  simp only [lastBondKernel, econv, Function.comp_apply, ← ENNReal.tsum_mul_left]
  have hSum : (∑' d : ↥(unitSteps dd), openWeight p * line p (z - d.val)) =
      ∑' d : Sites, (↑(unitSteps dd) : Set Sites).indicator (fun u => openWeight p * line p (z - u)) d :=
    tsum_subtype (↑(unitSteps dd) : Set Sites) (fun u => openWeight p * line p (z - u))
  rw [hSum]
  refine tsum_congr fun d => ?_
  by_cases hd : d ∈ unitSteps dd
  · have hAdj : MSF.Highdim.spreadAdj 1 (0 : Sites) d := mem_unitSteps.mp hd
    have hJ : J d = 1 / 20 := by simp [J, hAdj]
    rw [Set.indicator_of_mem (show d ∈ (↑(unitSteps dd) : Set Sites) from hd), hJ,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 20)]
    have h : ENNReal.ofReal 20 * ENNReal.ofReal (1 / 20) = 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 20)]
      norm_num
    calc
      _ = (ENNReal.ofReal 20 * ENNReal.ofReal (1 / 20)) * (openWeight p * line p (z - d)) := by
        rw [h, one_mul]
      _ = _ := by
        simp only [openWeight, line]
        ac_rfl
  · have hAdj : ¬ MSF.Highdim.spreadAdj 1 (0 : Sites) d := fun h => hd (mem_unitSteps.mpr h)
    rw [Set.indicator_of_notMem (show d ∉ (↑(unitSteps dd) : Set Sites) from hd),
      show J d = 0 by simp [J, hAdj], ENNReal.ofReal_zero, mul_zero, mul_zero]

private abbrev positiveTerm (p : unitInterval) (n : ℕ) : Kernel :=
  (pivotalStep p)^[n] (noCuttingProbability p)

private abbrev throughTerm (p : unitInterval) (n : ℕ) : Kernel :=
  (pivotalStep p)^[n] (through p)

private theorem iterate_step_add {p : unitInterval} (hτ : Summable (tau p)) (n : ℕ) (F G : Kernel) :
    (pivotalStep p)^[n] (F + G) = (pivotalStep p)^[n] F + (pivotalStep p)^[n] G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, step_add hτ]

private theorem iterate_step_bondSum {p : unitInterval} (hτ : Summable (tau p)) (n : ℕ) (F : Kernel) :
    (pivotalStep p)^[n] (bondSum p F) = bondSum p ((pivotalStep p)^[n] F) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, step_bondSum hτ]

private theorem throughTerm_add_succ {p : unitInterval} (hτ : Summable (tau p)) (n : ℕ) :
    throughTerm p n + throughTerm p (n + 1) = positiveTerm p n + bondSum p (positiveTerm p n) := by
  have h := congrArg (pivotalStep p)^[n] (first_pivotal hτ)
  simp only [iterate_step_add hτ, iterate_step_bondSum hτ, Function.iterate_succ_apply] at h ⊢
  exact h

private theorem throughTerm_succ_le {p : unitInterval} (hτ : Summable (tau p)) (n : ℕ) :
    throughTerm p (n + 1) ≤ bondSum p (positiveTerm p n) := by
  simpa only [Function.iterate_succ_apply, iterate_step_bondSum hτ] using
    ((step_mono p).iterate n) (step_through_le_bondSum hτ)

private theorem positiveTerm_le_throughTerm (p : unitInterval) (n : ℕ) :
    positiveTerm p n ≤ throughTerm p n :=
  ((step_mono p).iterate n) (noCut_le_through p)

private theorem throughTerm_finite {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (A : Set Sites) (x : Sites) : (∑' y, throughTerm p n A x y) < ∞ := by
  induction n with
  | zero =>
    refine (ENNReal.tsum_le_tsum (through_le_line p A x)).trans_lt ?_
    exact ((Equiv.subRight x).tsum_eq (line p)).trans_lt hτ.tsum_ofReal_lt_top
  | succ n ih =>
    refine (ENNReal.tsum_le_tsum (fun y => throughTerm_succ_le hτ n A x y)).trans_lt ?_
    rw [bondSum_mass, lastBondKernel_mass hτ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((ENNReal.tsum_le_tsum (positiveTerm_le_throughTerm p n A x)).trans_lt ih)

private theorem positiveTerm_finite {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (A : Set Sites) (x : Sites) : (∑' y, positiveTerm p n A x y) < ∞ :=
  (ENNReal.tsum_le_tsum (positiveTerm_le_throughTerm p n A x)).trans_lt (throughTerm_finite hτ n A x)

private theorem bondSum_toReal {p : unitInterval} (hτ : Summable (tau p)) {F : Kernel}
    (A : Set Sites) (x y : Sites) (hF : (∑' z, F A x z) ≠ ∞) :
    (bondSum p F A x y).toReal = (20 * (p : ℝ)) * conv (conv J (tau p)) (fun z => (F A x z).toReal) y := by
  let g (z : Sites) := (F A x z).toReal
  let f := conv J (tau p)
  let c : ℝ := 20 * (p : ℝ)
  have hc : 0 ≤ c := mul_nonneg (by norm_num) p.property.1
  have hFG : econv (ENNReal.ofReal ∘ f) (ENNReal.ofReal ∘ g) = ENNReal.ofReal ∘ conv f g :=
    econv_ofReal (summable_conv J_summable hτ J_nonneg (tau_nonneg p)) (ENNReal.summable_toReal hF)
      (conv_nonneg J_nonneg (tau_nonneg p)) (fun _ => ENNReal.toReal_nonneg)
  have h := congrFun hFG y
  simp only [econv, Function.comp_apply, g,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hF (ENNReal.le_tsum _))] at h
  have hK : lastBondKernel p = fun z => ENNReal.ofReal (c * f z) := lastBondKernel_eq hτ
  change (bondSum p F A x y).toReal = c * conv f g y
  rw [bondSum_eq_econv, hK, econv]
  simp only [ENNReal.ofReal_mul hc, mul_assoc, ENNReal.tsum_mul_left]
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal (conv_nonneg (conv_nonneg J_nonneg (tau_nonneg p)) (fun _ => ENNReal.toReal_nonneg) y)]

private theorem noCut_univ_diag (p : unitInterval) : noCuttingProbability p univ 0 0 = 1 := by
  have h : {ω | NoCut p ω univ 0 0} = (univ : Set Labels) := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true, noCut_iff, via_iff, avoids]
    refine ⟨⟨.refl, fun hn => hn.1 trivial⟩, ?_⟩
    exact fun ⟨_, hp, _⟩ => hp.2.2.2 Relation.ReflTransGen.refl
  change μ {ω | NoCut p ω univ 0 0} = 1
  rw [h, measure_univ]

private theorem positiveTerm_partial_sum (p : unitInterval) (m : ℕ) (x : Sites) :
    (∑ n ∈ Finset.range (m + 1), (-1 : ℝ) ^ n * (positiveTerm p n univ 0 x).toReal) =
      Hara.numerator (partialCoefficient p m) x := by
  induction m with
  | zero =>
    by_cases hx : x = 0
    · subst x
      simp [positiveTerm, noCut_univ_diag, Hara.numerator, partialCoefficient, pivotalCoefficient]
    · simp [positiveTerm, Hara.numerator, partialCoefficient, pivotalCoefficient, hx]
  | succ m ih =>
    simp only [Hara.numerator, partialCoefficient] at ih ⊢
    rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1), ih, add_assoc]
    rfl

/-! ## The finite expansion -/

/-- [PROVED] The positive total-mass remainder bound of BCHSS v1, (3.36).
The terminal through-set event is bounded by the unrestricted two-point
function. Summing the resulting last-bond kernel gives `20 * p * chi p`. -/
theorem pivotalRemainder_mass_le (p : unitInterval) (hp : (p : ℝ) ∈ Ico pTwo pc)
    (m : ℕ) (hm : 1 ≤ m) :
    (∑' x, pivotalRemainder p m x) ≤ ENNReal.ofReal (20 * (p : ℝ) * chi p) *
      (∑' x, pivotalCoefficient p m x) := by
  have hτ := subcritical_tau_summable ⟨pTwo_pos.trans_le hp.1, hp.2⟩
  cases m with
  | zero => omega
  | succ m =>
    change (∑' y, throughTerm p (m + 1 + 1) univ 0 y) ≤
      ENNReal.ofReal (20 * (p : ℝ) * chi p) * ∑' y, positiveTerm p (m + 1) univ 0 y
    exact (ENNReal.tsum_le_tsum (fun y => throughTerm_succ_le hτ (m + 1) univ 0 y)).trans_eq
      ((bondSum_mass p (positiveTerm p (m + 1)) univ 0).trans (by rw [lastBondKernel_mass hτ]))

/-- [PROVED] The finite classical lace identity, BCHSS v1, (3.9) and (3.33)–(3.34),
for the lattice pivotal recursion. The proof telescopes the positive one-step
decompositions and uses the finite subcritical susceptibility to take real values. -/
theorem finite_pivotal_identity (p : unitInterval) (hp : (p : ℝ) ∈ Ico pTwo pc)
    (m : ℕ) (x : Sites) :
    let g := Hara.numerator (partialCoefficient p m)
    tau p x = g x + (20 * (p : ℝ)) * conv (conv J (tau p)) g x +
      (-1 : ℝ) ^ (m + 1) * (pivotalRemainder p m x).toReal := by
  have hτ := subcritical_tau_summable ⟨pTwo_pos.trans_le hp.1, hp.2⟩
  let T (n : ℕ) (y : Sites) := (positiveTerm p n univ 0 y).toReal
  let R (n : ℕ) := (throughTerm p n univ 0 x).toReal
  let b := 20 * (p : ℝ)
  let f := conv J (tau p)
  have hF (n : ℕ) : Summable (T n) := ENNReal.summable_toReal (positiveTerm_finite hτ n univ 0).ne
  have hR (n : ℕ) : throughTerm p n univ 0 x ≠ ∞ :=
    ne_top_of_le_ne_top (throughTerm_finite hτ n univ 0).ne (ENNReal.le_tsum x)
  have hB (n : ℕ) : bondSum p (positiveTerm p n) univ 0 x ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.le_tsum x)
    rw [bondSum_mass, lastBondKernel_mass hτ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (positiveTerm_finite hτ n univ 0).ne
  have hRec (n : ℕ) : R n + R (n + 1) = T n x + b * conv f (T n) x := by
    have h := congrArg ENNReal.toReal (congrFun (congrFun (congrFun (throughTerm_add_succ hτ n) univ) 0) x)
    simp only [Pi.add_apply, ENNReal.toReal_add (hR n) (hR (n + 1)), ENNReal.toReal_add
      (ne_top_of_le_ne_top (positiveTerm_finite hτ n univ 0).ne (ENNReal.le_tsum x)) (hB n),
      bondSum_toReal hτ univ 0 x (positiveTerm_finite hτ n univ 0).ne] at h
    exact h
  have hTel (n : ℕ) : R 0 =
      (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (T j x + b * conv f (T j) x)) +
        (-1 : ℝ) ^ (n + 1) * R (n + 1) := by
    induction n with
    | zero => simpa [sub_eq_add_neg] using eq_sub_of_add_eq (hRec 0)
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ (-1 : ℝ) (n + 1)]
      linear_combination ih + (-1 : ℝ) ^ (n + 1) * hRec (n + 1)
  have hConv (n : ℕ) : conv f (fun y => ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * T j y) x =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * conv f (T j) x := by
    simp only [conv, Finset.mul_sum]
    rw [Summable.tsum_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => by simp only [mul_left_comm (f (x - _)), tsum_mul_left]
    · intro j _
      have hs := summable_conv_term (summable_conv J_summable hτ J_nonneg (tau_nonneg p))
        (hF j) (conv_nonneg J_nonneg (tau_nonneg p)) (fun _ => ENNReal.toReal_nonneg) x
      exact (hs.mul_left ((-1 : ℝ) ^ j)).congr fun y => by ring
  have hStart : R 0 = tau p x := by
    change (through p univ 0 x).toReal = _
    rw [through_univ, sub_zero, ENNReal.toReal_ofReal (tau_nonneg p x)]
  have hSum := hTel m
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm ((-1 : ℝ) ^ _ ) b,
    ← Finset.mul_sum, ← hConv, T, positiveTerm_partial_sum, hStart] at hSum
  exact hSum

end MSF10.ClassicalLace
