import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-! Finite exploration transcripts for the product of independent threshold coins. -/

noncomputable section

namespace MSF10.Exploration

open MeasureTheory Set
open scoped ENNReal Classical

/-- Independent uniform labels indexed by potential tests. Thresholding gives Bernoulli coins. -/
def labelLaw (ι : Type*) : Measure (ι → unitInterval) :=
  Measure.infinitePi fun _ : ι => (volume : Measure unitInterval)

instance (ι : Type*) : IsProbabilityMeasure (labelLaw ι) := by
  unfold labelLaw
  infer_instance

/-- The result of testing a label at threshold `p`. -/
def test (p u : unitInterval) : Bool := decide (u ≤ p)

/-- The probability of a prescribed result for one test. -/
def coinMass (p : unitInterval) (b : Bool) : ℝ≥0∞ :=
  if b then ENNReal.ofReal (p : ℝ) else 1 - ENNReal.ofReal (p : ℝ)

theorem measurableSet_test (p : unitInterval) (b : Bool) : MeasurableSet {u | test p u = b} := by
  cases b
  · rw [show {u | test p u = false} = Ioi p by ext u; simp [test, not_le]]
    exact measurableSet_Ioi
  · rw [show {u | test p u = true} = Iic p by ext u; simp [test]]
    exact measurableSet_Iic

theorem volume_test (p : unitInterval) (b : Bool) : volume {u | test p u = b} = coinMass p b := by
  cases b
  · rw [show {u | test p u = false} = Ioi p by ext u; simp [test, not_le]]
    rw [unitInterval.volume_Ioi, ENNReal.ofReal_sub 1 p.2.1]
    simp [coinMass]
  · rw [show {u | test p u = true} = Iic p by ext u; simp [test]]
    exact unitInterval.volume_Iic p

variable {ι κ σ α : Type*}

/-- The cylinder fixing the results of a list of tests. -/
def cylinder (p : unitInterval) (requirements : List (ι × Bool)) : Set (ι → unitInterval) :=
  {ω | ∀ q ∈ requirements, test p (ω q.1) = q.2}

theorem measurableSet_cylinder (p : unitInterval) (rs : List (ι × Bool)) :
    MeasurableSet (cylinder p rs) := by
  induction rs with
  | nil => simp [cylinder]
  | cons q qs ih =>
    have h : MeasurableSet ((fun ω : ι → unitInterval => ω q.1) ⁻¹' {u | test p u = q.2}) :=
      (measurable_pi_apply (X := fun _ : ι => unitInterval) q.1) (measurableSet_test p q.2)
    convert h.inter ih using 1
    ext ω
    simp [cylinder]

theorem labelLaw_cylinder (p : unitInterval) (rs : List (ι × Bool))
    (h : (rs.map Prod.fst).Nodup) :
    labelLaw ι (cylinder p rs) = (rs.map (coinMass p ∘ Prod.snd)).prod := by
  let indices := (rs.map Prod.fst).toFinset
  have exists_record (i : ι) (hi : i ∈ indices) : ∃ q ∈ rs, q.1 = i :=
    List.mem_map.mp (List.mem_toFinset.mp hi)
  let prescribed (i : ι) := if hi : i ∈ indices then (exists_record i hi).choose.2 else false
  have hprescribed {q : ι × Bool} (hq : q ∈ rs) : prescribed q.1 = q.2 := by
    have hi : q.1 ∈ indices := List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)
    dsimp only [prescribed]
    rw [dite_eq_left hi]
    have he := (exists_record q.1 hi).choose_spec
    exact congrArg Prod.snd (List.inj_on_of_nodup_map h he.1 hq he.2)
  have heq : cylinder p rs = (↑indices : Set ι).pi (fun i => {u | test p u = prescribed i}) := by
    ext ω
    constructor
    · intro hw i hi
      obtain ⟨q, hq, rfl⟩ := exists_record i hi
      exact (hw q hq).trans (hprescribed hq).symm
    · intro hw q hq
      have hi : q.1 ∈ indices := List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact (hw q.1 hi).trans (hprescribed hq)
  rw [heq, labelLaw, Measure.infinitePi_pi _ (fun i _ => measurableSet_test p (prescribed i))]
  simp_rw [volume_test]
  dsimp only [indices]
  rw [List.prod_toFinset _ h]
  simp only [List.map_map, Function.comp_def]
  congr 1
  exact List.map_congr_left fun q hq => by simp [hprescribed hq]

/-- Apply a prescribed sequence of test results to the deterministic state update. -/
def replay (step : σ → α → Bool → σ) : σ → List α → List Bool → σ
  | s, a :: as, b :: bs => replay step (step s a b) as bs
  | s, _, _ => s

/-- Read the transcript for the listed tests, in chronological order. The query key can depend on
the state after all earlier results. -/
def transcript (step : σ → α → Bool → σ) (key : σ → α → ι) (read : ι → Bool) :
    σ → List α → List Bool
  | _, [] => []
  | s, a :: as =>
    let b := read (key s a)
    b :: transcript step key read (step s a b) as

/-- Resolve the coordinate of each query by replaying the prescribed transcript. -/
def queries (step : σ → α → Bool → σ) (key : σ → α → ι) :
    σ → List α → List Bool → List (ι × Bool)
  | s, a :: as, b :: bs => (key s a, b) :: queries step key (step s a b) as bs
  | _, _, _ => []

variable (step : σ → α → Bool → σ) (key : σ → α → ι)

@[simp] theorem length_transcript (read : ι → Bool) (s : σ) (as : List α) :
    (transcript step key read s as).length = as.length := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => simp [transcript, ih]

theorem queries_results (s : σ) (as : List α) (bs : List Bool)
    (h : as.length = bs.length) : (queries step key s as bs).map Prod.snd = bs := by
  induction as generalizing s bs with
  | nil => cases bs <;> simp_all [queries]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs => simpa [queries] using ih (step s a b) bs (by simpa using h)

theorem transcript_eq_iff (read : ι → Bool) (s : σ) (as : List α) (bs : List Bool)
    (h : as.length = bs.length) :
    transcript step key read s as = bs ↔
      ∀ q ∈ queries step key s as bs, read q.1 = q.2 := by
  induction as generalizing s bs with
  | nil => cases bs <;> simp_all [transcript, queries]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have hlen : as.length = bs.length := by simpa using h
      simp only [transcript, List.cons.injEq, queries, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hb, hr⟩
        refine ⟨hb, (ih (step s a b) bs hlen).mp ?_⟩
        simpa [hb] using hr
      · rintro ⟨hb, hr⟩
        exact ⟨hb, by simpa [hb] using (ih (step s a b) bs hlen).mpr hr⟩

private theorem transcript_event (p : unitInterval) (s : σ) (as : List α)
    (event : List Bool → Prop) :
    {ω : ι → unitInterval | event (transcript step key (fun i => test p (ω i)) s as)} =
      ⋃ bs : {bs : List Bool // as.length = bs.length ∧ event bs},
        cylinder p (queries step key s as bs.val) := by
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
  constructor
  · intro he
    refine ⟨_, ⟨(length_transcript step key _ s as).symm, he⟩, ?_⟩
    exact (transcript_eq_iff step key _ s as _ (length_transcript step key _ s as).symm).mp rfl
  · rintro ⟨bs, ⟨hlen, he⟩, hs⟩
    rwa [(transcript_eq_iff step key (fun i => test p (ω i)) s as bs hlen).mpr hs]

private theorem transcript_fibers_disjoint (p : unitInterval) (s : σ) (as : List α)
    (event : List Bool → Prop) :
    Pairwise (fun a b : {bs : List Bool // as.length = bs.length ∧ event bs} =>
      Disjoint (cylinder p (queries step key s as a.val)) (cylinder p (queries step key s as b.val))) := by
  intro a b hab
  refine Set.disjoint_left.mpr fun ω ha hb => hab (Subtype.ext ?_)
  exact ((transcript_eq_iff step key (fun i => test p (ω i)) s as _ a.2.1).mpr ha).symm.trans
    ((transcript_eq_iff step key (fun i => test p (ω i)) s as _ b.2.1).mpr hb)

theorem measurableSet_transcript_event (p : unitInterval) (s : σ) (as : List α)
    (event : List Bool → Prop) :
    MeasurableSet {ω : ι → unitInterval | event (transcript step key (fun i => test p (ω i)) s as)} := by
  rw [transcript_event]
  exact MeasurableSet.iUnion fun _ => measurableSet_cylinder _ _

/-- [PROVED] Two ways to choose query keys give the same finite transcript law if each replay
uses distinct coordinates in both product spaces. -/
theorem transcript_law (key' : σ → α → κ) (p : unitInterval) (s : σ) (as : List α)
    (fresh : ∀ bs, as.length = bs.length → ((queries step key s as bs).map Prod.fst).Nodup)
    (fresh' : ∀ bs, as.length = bs.length → ((queries step key' s as bs).map Prod.fst).Nodup)
    (event : List Bool → Prop) :
    labelLaw ι {ω | event (transcript step key (fun i => test p (ω i)) s as)} =
    labelLaw κ {ω | event (transcript step key' (fun i => test p (ω i)) s as)} := by
  rw [transcript_event, transcript_event,
    measure_iUnion (transcript_fibers_disjoint ..) (fun _ => measurableSet_cylinder _ _),
    measure_iUnion (transcript_fibers_disjoint ..) (fun _ => measurableSet_cylinder _ _)]
  apply tsum_congr
  intro bs
  rw [labelLaw_cylinder _ _ (fresh _ bs.2.1), labelLaw_cylinder _ _ (fresh' _ bs.2.1),
    ← List.map_map, ← List.map_map, queries_results _ _ _ _ _ bs.2.1,
    queries_results _ _ _ _ _ bs.2.1]

/-- Restriction to any injectively indexed family of coordinates preserves their product law. -/
theorem labelLaw_map (f : κ ↪ ι) :
    (labelLaw ι).map (fun (ω : ι → unitInterval) i => ω (f i)) = labelLaw κ := by
  apply Measure.eq_infinitePi
  intro s A hA
  let target (j : ι) : Set unitInterval :=
    if h : ∃ i ∈ s, f i = j then A h.choose else univ
  have htarget (i : κ) (hi : i ∈ s) : target (f i) = A i := by
    have h : ∃ k ∈ s, f k = f i := ⟨i, hi, rfl⟩
    dsimp only [target]
    rw [dite_eq_left h, f.injective h.choose_spec.2]
  have hpre : (fun (ω : ι → unitInterval) i => ω (f i)) ⁻¹' (↑s : Set κ).pi A =
      (↑(s.map f) : Set ι).pi target := by
    ext ω
    constructor
    · intro hw j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      rw [htarget i hi]
      exact hw i hi
    · intro hw i hi
      have h := hw (f i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
      rwa [htarget i hi] at h
  rw [Measure.map_apply (Measurable.of_eval fun i => measurable_pi_apply (f i))
    (.pi s.countable_toSet fun i _ => hA i), hpre, labelLaw, Measure.infinitePi_pi _, Finset.prod_map]
  · exact Finset.prod_congr rfl fun i hi => by rw [htarget i hi]
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    rw [htarget i hi]
    exact hA i

/-- Run the prescribed tests using the selected coordinates. -/
def run (read : ι → Bool) (s : σ) (as : List α) : σ :=
  replay step s as (transcript step key read s as)

@[simp] theorem run_nil (read : ι → Bool) (s : σ) : run step key read s [] = s := rfl

@[simp] theorem run_cons (read : ι → Bool) (s : σ) (a : α) (as : List α) :
    run step key read s (a :: as) = run step key read (step s a (read (key s a))) as := rfl

theorem run_append (read : ι → Bool) (s : σ) (as bs : List α) :
    run step key read s (as ++ bs) = run step key read (run step key read s as) bs := by
  induction as generalizing s with
  | nil => simp
  | cons a as ih => simp [ih]

theorem run_congr (read read' : ι → Bool) (s : σ) (as : List α)
    (h : ∀ s a, a ∈ as → read (key s a) = read' (key s a)) :
    run step key read s as = run step key read' s as := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [run_cons, run_cons, h s a List.mem_cons_self]
    exact ih _ fun s a ha => h s a (List.mem_cons_of_mem _ ha)

/-- The data for a rooted tree of tests projected onto a simple graph. Each code represents
one potential nonroot child. The parent's code is absent for children of the root. -/
structure Search {V : Type*} (G : SimpleGraph V) (ι : Type*) where
  root : V
  endpoint : ι → V
  parent : ι → Option ι
  adjacent : ∀ a, G.Adj ((parent a).elim root endpoint) (endpoint a)
  child_unique : ∀ a b, parent a = parent b → endpoint a = endpoint b → a = b

namespace Search

variable {V : Type*} {G : SimpleGraph V} (S : Search G ι)

/-- Project a tree vertex onto the graph. The root is represented by `none`. -/
def site (a : Option ι) : V := a.elim S.root S.endpoint

/-- A set of accepted nonroot vertices, with the root always present. -/
def Present (s : Finset ι) (a : Option ι) : Prop := ∀ b, a = some b → b ∈ s

@[simp] theorem present_none (s : Finset ι) : Present s none := by simp [Present]

@[simp] theorem present_some (s : Finset ι) (a : ι) : Present s (some a) ↔ a ∈ s := by
  simp [Present]

theorem present_mono {s t : Finset ι} (h : s ⊆ t) {a : Option ι} (ha : Present s a) :
    Present t a := fun b hb => h (ha b hb)

/-- The set of graph sites that already have an accepted copy. -/
def Discovered (s : Finset ι) (x : V) : Prop := ∃ a : Option ι, Present s a ∧ S.site a = x

theorem discovered_mono {s t : Finset ι} (h : s ⊆ t) {x : V} (hx : S.Discovered s x) :
    S.Discovered t x := by
  obtain ⟨a, ha, he⟩ := hx
  exact ⟨a, present_mono h ha, he⟩

/-- A test can discover its target when the parent is present and the target has no copy yet. -/
def New (s : Finset ι) (a : ι) : Prop := Present s (S.parent a) ∧ ¬ S.Discovered s (S.endpoint a)

/-- A positive test of an undiscovered target adds the child. -/
def advance (s : Finset ι) (a : ι) (b : Bool) : Finset ι :=
  if S.New s a ∧ b = true then insert a s else s

/-- The unoriented lattice bond of a test. -/
def bond (a : ι) : ↥G.edgeSet := ⟨s(S.site (S.parent a), S.endpoint a), S.adjacent a⟩

/-- Use the lattice bond to test a new site. Use an auxiliary coordinate indexed by the child
for a discarded attempt. The coordinates for tests with an absent parent have no effect. -/
def latticeKey (s : Finset ι) (a : ι) : ι ⊕ ↥G.edgeSet :=
  if S.New s a then .inr (S.bond a) else .inl a

theorem subset_advance (s : Finset ι) (a : ι) (b : Bool) : s ⊆ S.advance s a b := by
  unfold advance
  split <;> simp

theorem advance_subset_insert (s : Finset ι) (a : ι) (b : Bool) : S.advance s a b ⊆ insert a s := by
  unfold advance
  split <;> simp

theorem mem_advance_iff {a : ι} {s : Finset ι} {b : Bool} (ha : a ∉ s) :
    a ∈ S.advance s a b ↔ S.New s a ∧ b = true := by
  unfold advance
  split <;> simp_all

/-- Accepted copies have distinct sites. -/
def Unique (s : Finset ι) : Prop := Set.InjOn S.site {a | Present s a}

theorem unique_empty : S.Unique ∅ := by
  rintro (a | a) ha (b | b) hb h
  all_goals simp_all

theorem unique_advance {s : Finset ι} (hs : S.Unique s) (a : ι) (b : Bool) :
    S.Unique (S.advance s a b) := by
  unfold advance
  split
  · rename_i hnew
    intro u hu v hv heq
    have hsplit (c : Option ι) (hc : Present (insert a s) c) : c = some a ∨ Present s c := by
      cases c with
      | none => exact Or.inr (present_none _)
      | some c => simpa using hc
    rcases hsplit u hu with rfl | hu'
    · rcases hsplit v hv with rfl | hv'
      · rfl
      · exact (hnew.1.2 ⟨v, hv', heq.symm⟩).elim
    · rcases hsplit v hv with rfl | hv'
      · exact (hnew.1.2 ⟨u, hu', heq⟩).elim
      · exact hs hu' hv' heq
  · exact hs

theorem run_mono (key : Finset ι → ι → κ) (read : κ → Bool) (s : Finset ι) (as : List ι) :
    s ⊆ run S.advance key read s as := by
  induction as generalizing s with
  | nil => simp
  | cons a as ih =>
    rw [run_cons]
    exact (S.subset_advance _ _ _).trans (ih _)

theorem run_mem {key : Finset ι → ι → κ} {read : κ → Bool} {s : Finset ι} {as : List ι}
    {a : ι} (ha : a ∈ run S.advance key read s as) : a ∈ s ∨ a ∈ as := by
  induction as generalizing s with
  | nil => simpa using ha
  | cons b as ih =>
    rw [run_cons] at ha
    rcases ih ha with h | h
    · rcases Finset.mem_insert.mp (S.advance_subset_insert _ _ _ h) with rfl | h
      · exact Or.inr List.mem_cons_self
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem unique_run (key : Finset ι → ι → κ) (read : κ → Bool) {s : Finset ι}
    (hs : S.Unique s) (as : List ι) : S.Unique (run S.advance key read s as) := by
  induction as generalizing s with
  | nil => exact hs
  | cons a as ih => exact ih (S.unique_advance hs a _)

private theorem queries_mem_key {key : Finset ι → ι → κ} {s : Finset ι} {as : List ι}
    {bs : List Bool} {q : κ × Bool} (hq : q ∈ queries S.advance key s as bs) (hs : S.Unique s) :
    ∃ t, s ⊆ t ∧ S.Unique t ∧ ∃ a ∈ as, q.1 = key t a := by
  induction as generalizing s bs with
  | nil => simp [queries] at hq
  | cons a as ih =>
    cases bs with
    | nil => simp [queries] at hq
    | cons b bs =>
      rcases List.mem_cons.mp hq with rfl | h
      · exact ⟨s, Finset.Subset.rfl, hs, a, List.mem_cons_self, rfl⟩
      · obtain ⟨t, hst, ht, c, hc, heq⟩ := ih h (S.unique_advance hs a b)
        exact ⟨t, (S.subset_advance _ _ _).trans hst, ht, c, List.mem_cons_of_mem _ hc, heq⟩

private theorem latticeKey_ne {s t : Finset ι} {a b : ι} (hst : s ⊆ t) (ht : S.Unique t)
    (hab : a ≠ b) : S.latticeKey s a ≠ S.latticeKey t b := by
  unfold latticeKey
  split_ifs with ha hb hb
  · intro h
    have he := congrArg Subtype.val (Sum.inr.inj h)
    change s(S.site (S.parent a), S.endpoint a) = s(S.site (S.parent b), S.endpoint b) at he
    rcases (Sym2.mk_eq_mk_iff (p := (S.site (S.parent a), S.endpoint a))
      (q := (S.site (S.parent b), S.endpoint b))).mp he with hsame | hswap
    · exact hab (S.child_unique a b
        (ht (present_mono hst ha.1) hb.1 (congrArg Prod.fst hsame)) (congrArg Prod.snd hsame))
    · exact hb.2 ⟨S.parent a, present_mono hst ha.1, congrArg Prod.fst hswap⟩
  · simp
  · simp
  · simpa using hab

theorem lattice_queries_nodup {s : Finset ι} (hs : S.Unique s) {as : List ι} (has : as.Nodup)
    (bs : List Bool) : ((queries S.advance S.latticeKey s as bs).map Prod.fst).Nodup := by
  induction as generalizing s bs with
  | nil => simp [queries]
  | cons a as ih =>
    cases bs with
    | nil => simp [queries]
    | cons b bs =>
      have h := List.nodup_cons.mp has
      refine List.nodup_cons.mpr ⟨?_, ih (S.unique_advance hs a b) h.2 bs⟩
      intro he
      obtain ⟨q, hq, heq⟩ := List.mem_map.mp he
      obtain ⟨t, hst, ht, c, hc, hqc⟩ := S.queries_mem_key hq (S.unique_advance hs a b)
      exact S.latticeKey_ne ((S.subset_advance _ _ _).trans hst) ht
        (fun hac => h.1 (by simpa [hac] using hc)) (heq.symm.trans hqc)

/-- The fixed keys for the tree-coins run are just the potential children. -/
def treeKey (_ : Finset ι) (a : ι) : ι := a

theorem tree_queries_sublist (s : Finset ι) (as : List ι) (bs : List Bool) :
    List.Sublist ((queries S.advance treeKey s as bs).map Prod.fst) as := by
  induction as generalizing s bs with
  | nil => simp [queries]
  | cons a as ih =>
    cases bs with
    | nil => simp [queries]
    | cons b bs =>
      exact (ih (S.advance s a b) bs).cons_cons a

/-- [PROVED] The tree and lattice versions give the same law for every event determined by a
finite, nonrepeating list of tests. -/
theorem finite_search_law (p : unitInterval) {as : List ι} (has : as.Nodup)
    (event : List Bool → Prop) :
    labelLaw ι {ω | event (transcript S.advance treeKey (fun i => test p (ω i)) ∅ as)} =
    labelLaw (ι ⊕ ↥G.edgeSet)
      {ω | event (transcript S.advance S.latticeKey (fun i => test p (ω i)) ∅ as)} :=
  transcript_law _ _ _ _ _ _ (fun bs _ => has.sublist (S.tree_queries_sublist ∅ as bs))
    (fun bs _ => S.lattice_queries_nodup S.unique_empty has bs) event

/-- [PROVED] A finite tree-coins history is independent of every cylinder on fresh coordinates. -/
theorem tree_history_inter_cylinder (p : unitInterval) (s : Finset ι) {as : List ι} (has : as.Nodup)
    (event : List Bool → Prop) (rs : List (ι × Bool)) (hrs : (rs.map Prod.fst).Nodup)
    (hfresh : ∀ a ∈ rs.map Prod.fst, a ∉ as) :
    labelLaw ι ({ω | event (transcript S.advance treeKey (fun i => test p (ω i)) s as)} ∩ cylinder p rs) =
      labelLaw ι {ω | event (transcript S.advance treeKey (fun i => test p (ω i)) s as)} *
        (rs.map (coinMass p ∘ Prod.snd)).prod := by
  let fiber (bs : {bs : List Bool // as.length = bs.length ∧ event bs}) :=
    cylinder p (queries S.advance treeKey s as bs.val)
  rw [transcript_event, Set.iUnion_inter,
    measure_iUnion (fun a b hab => (transcript_fibers_disjoint S.advance treeKey p s as event hab).mono
      Set.inter_subset_left Set.inter_subset_left)
      (fun a => (measurableSet_cylinder p _).inter (measurableSet_cylinder p rs)),
    measure_iUnion (transcript_fibers_disjoint ..) (fun _ => measurableSet_cylinder _ _),
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro bs
  let qs := queries S.advance treeKey s as bs.val
  have hsub := S.tree_queries_sublist s as bs.val
  have hd : ((qs ++ rs).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    exact ⟨has.sublist hsub, hrs, fun a ha b hb he => hfresh b hb (he ▸ hsub.subset ha)⟩
  have hinter : fiber bs ∩ cylinder p rs = cylinder p (qs ++ rs) := by
    ext ω
    constructor
    · rintro ⟨hl, hr⟩ q hq
      exact (List.mem_append.mp hq).elim (hl q) (hr q)
    · intro h
      exact ⟨fun q hq => h q (List.mem_append_left _ hq),
        fun q hq => h q (List.mem_append_right _ hq)⟩
  change labelLaw ι (fiber bs ∩ cylinder p rs) = _
  rw [hinter, labelLaw_cylinder p _ hd, List.map_append, List.prod_append]
  change _ = labelLaw ι (cylinder p qs) * _
  rw [labelLaw_cylinder p _ (has.sublist hsub)]

end Search

/-- A breadth-first enumeration given by the ordered finite list of tests at each depth. -/
structure Schedule (ι : Type*) where
  depth : ι → ℕ
  level : ℕ → List ι
  mem_level : ∀ a n, a ∈ level n ↔ depth a = n
  nodup_level : ∀ n, (level n).Nodup

namespace Schedule

variable (Q : Schedule ι)

/-- The first `n` levels of tests. -/
def through : ℕ → List ι
  | 0 => []
  | n + 1 => through n ++ Q.level n

theorem mem_prefix (a : ι) (n : ℕ) : a ∈ Q.through n ↔ Q.depth a < n := by
  induction n with
  | zero => simp [through]
  | succ n ih => simp [through, ih, Q.mem_level, le_iff_lt_or_eq]

theorem nodup_prefix (n : ℕ) : (Q.through n).Nodup := by
  induction n with
  | zero => simp [through]
  | succ n ih =>
    rw [through, List.nodup_append]
    refine ⟨ih, Q.nodup_level _, ?_⟩
    intro a ha b hb he
    exact (Nat.ne_of_lt ((Q.mem_prefix _ _).mp ha)) ((congrArg Q.depth he).trans ((Q.mem_level _ _).mp hb))

theorem prefix_prefix {m n : ℕ} (hmn : m ≤ n) : List.IsPrefix (Q.through m) (Q.through n) := by
  induction hmn with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

/-- The tests scheduled strictly before a given child. -/
def before (a : ι) : List ι :=
  Q.through (Q.depth a) ++ (Q.level (Q.depth a)).take (List.idxOf a (Q.level (Q.depth a)))

theorem split_prefix (a : ι) : ∃ rest, Q.through (Q.depth a + 1) = Q.before a ++ a :: rest := by
  have ha := (Q.mem_level a _).mpr rfl
  obtain ⟨left, right, h⟩ := List.append_of_mem ha
  have hnot : a ∉ left := by
    have hn := Q.nodup_level (Q.depth a)
    rw [h, List.nodup_append] at hn
    exact fun ha => hn.2.2 a ha a (by simp) rfl
  refine ⟨right, ?_⟩
  simp [through, before, h, List.idxOf_append_of_notMem hnot]

theorem not_mem_before (a : ι) : a ∉ Q.before a := by
  obtain ⟨rest, h⟩ := Q.split_prefix a
  have hn := Q.nodup_prefix (Q.depth a + 1)
  rw [h, List.nodup_append] at hn
  exact fun ha => hn.2.2 a ha a (by simp) rfl

theorem mem_before_depth {a b : ι} (ha : a ∈ Q.before b) : Q.depth a ≤ Q.depth b := by
  obtain ⟨rest, h⟩ := Q.split_prefix b
  apply Nat.le_of_lt_succ
  exact (Q.mem_prefix a _).mp (h ▸ List.mem_append_left _ ha)

end Schedule

namespace Search

variable {V : Type*} {G : SimpleGraph V} (S : Search G ι) (Q : Schedule ι)
variable (key : Finset ι → ι → κ) (read : κ → Bool)

theorem run_prefix_mono {as bs : List ι} (h : List.IsPrefix as bs) (s : Finset ι) :
    run S.advance key read s as ⊆ run S.advance key read s bs := by
  obtain ⟨cs, rfl⟩ := h
  rw [run_append]
  exact S.run_mono key read _ _

theorem run_append_mem_iff {a : ι} {as bs : List ι} (ha : a ∉ bs) (s : Finset ι) :
    a ∈ run S.advance key read s (as ++ bs) ↔ a ∈ run S.advance key read s as := by
  rw [run_append]
  exact ⟨fun h => (S.run_mem h).resolve_right ha, fun h => S.run_mono key read _ _ h⟩

/-- The accepted copies at the end of the first `n` levels. -/
def explored (n : ℕ) : Finset ι := run S.advance key read ∅ (Q.through n)

/-- The accepted copies immediately before a specified test. -/
def earlier (a : ι) : Finset ι := run S.advance key read ∅ (Q.before a)

/-- A child is accepted at its test, which occurs within its prescribed level. -/
def Accepted (a : ι) : Prop := a ∈ S.explored Q key read (Q.depth a + 1)

theorem explored_mono {m n : ℕ} (hmn : m ≤ n) :
    S.explored Q key read m ⊆ S.explored Q key read n :=
  S.run_prefix_mono key read (Q.prefix_prefix hmn) _

theorem mem_explored_iff (a : ι) (n : ℕ) :
    a ∈ S.explored Q key read n ↔ Q.depth a < n ∧ S.Accepted Q key read a := by
  by_cases hn : Q.depth a < n
  · simp only [hn, true_and, explored, Accepted]
    obtain ⟨cs, hcs⟩ := Q.prefix_prefix (Nat.succ_le_of_lt hn)
    rw [← hcs]
    apply S.run_append_mem_iff
    have hn := Q.nodup_prefix n
    rw [← hcs, List.nodup_append] at hn
    exact fun hc => hn.2.2 a ((Q.mem_prefix _ _).mpr (Nat.lt_succ_self _)) a hc rfl
  · simp only [hn, false_and, iff_false]
    exact fun h => hn ((Q.mem_prefix _ _).mp ((S.run_mem h).resolve_left (by simp)))

theorem earlier_subset_explored (a : ι) :
    S.earlier Q key read a ⊆ S.explored Q key read (Q.depth a + 1) := by
  obtain ⟨rest, hr⟩ := Q.split_prefix a
  exact S.run_prefix_mono key read ⟨_, hr.symm⟩ _

theorem accepted_iff (a : ι) :
    S.Accepted Q key read a ↔
      S.New (S.earlier Q key read a) a ∧ read (key (S.earlier Q key read a) a) = true := by
  obtain ⟨rest, hr⟩ := Q.split_prefix a
  have hn := Q.nodup_prefix (Q.depth a + 1)
  rw [hr, List.nodup_append, List.nodup_cons] at hn
  have hnot : a ∉ S.earlier Q key read a := fun h =>
    Q.not_mem_before a ((S.run_mem h).resolve_left (by simp))
  unfold Accepted explored earlier
  rw [hr, run_append, run_cons]
  exact (S.run_append_mem_iff key read (as := []) (bs := rest) hn.2.1.1 _).trans
    (S.mem_advance_iff hnot)

theorem mem_earlier {a b : ι} (ha : a ∈ S.earlier Q key read b) :
    Q.depth a ≤ Q.depth b ∧ S.Accepted Q key read a := by
  have h := (S.mem_explored_iff Q key read a _).mp (S.earlier_subset_explored Q key read b ha)
  exact ⟨Nat.le_of_lt_succ h.1, h.2⟩

theorem mem_earlier_of_depth_lt {a b : ι} (h : Q.depth a < Q.depth b)
    (ha : S.Accepted Q key read a) : a ∈ S.earlier Q key read b := by
  have hprefix : List.IsPrefix (Q.through (Q.depth a + 1)) (Q.before b) :=
    (Q.prefix_prefix (Nat.succ_le_of_lt h)).trans (List.prefix_append _ _)
  exact S.run_prefix_mono key read hprefix _ ha

theorem accepted_unique {a b : Option ι}
    (ha : ∀ c, a = some c → S.Accepted Q key read c)
    (hb : ∀ c, b = some c → S.Accepted Q key read c) (he : S.site a = S.site b) : a = b := by
  let n := max (a.elim 0 Q.depth) (b.elim 0 Q.depth) + 1
  apply S.unique_run key read S.unique_empty (Q.through n) _ _ he
  · intro c hc
    exact (S.mem_explored_iff Q key read c n).mpr ⟨by simp [n, hc], ha c hc⟩
  · intro c hc
    exact (S.mem_explored_iff Q key read c n).mpr ⟨by simp [n, hc], hb c hc⟩

/-- Membership in the completed accepted tree, including the root. -/
def Retained (a : Option ι) : Prop := ∀ b, a = some b → S.Accepted Q key read b

/-- The projection of the completed accepted tree. -/
def Reached (x : V) : Prop := ∃ a, S.Retained Q key read a ∧ S.site a = x

theorem reached_iff (x : V) : S.Reached Q key read x ↔
    ∃ n, S.Discovered (S.explored Q key read n) x := by
  constructor
  · rintro ⟨a, ha, hx⟩
    cases a with
    | none => exact ⟨0, none, present_none _, hx⟩
    | some a => exact ⟨Q.depth a + 1, some a, (present_some ..).mpr (ha a rfl), hx⟩
  · rintro ⟨n, a, ha, hx⟩
    exact ⟨a, fun b hb => ((S.mem_explored_iff Q key read b n).mp (ha b hb)).2, hx⟩

theorem retained_parent {a : ι} (ha : S.Accepted Q key read a) :
    S.Retained Q key read (S.parent a) := by
  have hp := ((S.accepted_iff Q key read a).mp ha).1.1
  exact fun b hb => (S.mem_earlier Q key read (hp b hb)).2

theorem earlier_present_of_retained {a : ι} (h : S.Retained Q key read (S.parent a))
    (hdepth : ∀ b, S.parent a = some b → Q.depth b < Q.depth a) :
    Present (S.earlier Q key read a) (S.parent a) :=
  fun b hb => S.mem_earlier_of_depth_lt Q key read (hdepth b hb) (h b hb)

theorem reached_root : S.Reached Q key read S.root := ⟨none, by simp [Retained], rfl⟩

end Search

end MSF10.Exploration
