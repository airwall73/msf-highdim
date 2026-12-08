import MSF10.InvasionIntrinsic

/-! Successive intrinsic searches with deletion of the revealed balls. -/

noncomputable section

namespace MSF10

open MeasureTheory Set
open WP2 (Site)
open MSF.Highdim (SpreadBond SpreadWgt spreadLaw spreadAdj spreadWeight spreadOpened)
open scoped Classical ENNReal

open private measurable_restrictedIntrinsicBall from MSF10.InvasionIntrinsic
open private nearestLabels nearestLabels_preserving nearestOpened_iff from MSF10.FiniteSource
open private cubeBonds labelInfo labelInfo_le measurableSet_labelInfo spreadLaw_real_inter
  spreadWeight_eq_label spreadLaw_probability from MSF.Highdim.ProofForestLower
open private incidentBonds invasion_open_symm from MSF10.Invasion

attribute [local instance] spreadLaw_probability

private theorem walk_prefix_mem_ball {D : Set (Site dd)} {ω : WP2.Wgt dd} {p : ℝ}
    {o : Site dd} {m : ℕ} (w : WP2.Walk dd) (hw : w.len ≤ m) (hs : w.atSite 0 = o)
    (hOpen : w.inside D (WP2.opened ω p)) {i : ℕ} (hi : i ≤ w.len) :
    w.atSite i ∈ restrictedIntrinsicBall D ω p m o :=
  ⟨⟨i, w.atSite⟩, hi.trans hw, hs, rfl, fun j hj => hOpen.1 j (hj.trans hi),
    fun j hj => hOpen.2 j (hj.trans_le hi)⟩

private theorem opened_agree {ω η : SpreadWgt dd 1} {E : Set (SpreadBond dd 1)}
    (hEq : EqOn ω η E) (p : ℝ) (u v : Site dd)
    (hE : ∀ ha : spreadAdj 1 u v, (⟨s(u, v), ha⟩ : SpreadBond dd 1) ∈ E) :
    WP2.opened (nearestLabels ω) p u v ↔ WP2.opened (nearestLabels η) p u v := by
  rw [nearestOpened_iff, nearestOpened_iff]
  by_cases ha : spreadAdj 1 u v
  · have hw : spreadWeight ω u v = spreadWeight η u v := by
      rw [spreadWeight_eq_label ω ha, spreadWeight_eq_label η ha, hEq (hE ha)]
    simp only [spreadOpened, hw]
  · simp [spreadOpened, ha]

private theorem ball_stable {D K : Set (Site dd)} {ω η : WP2.Wgt dd} {p : ℝ}
    {o : Site dd} {r m : ℕ} (hr : r ≤ m) (hK : restrictedIntrinsicBall D ω p m o ⊆ K)
    (hEq : ∀ u ∈ K, ∀ v, u ∈ D → v ∈ D → (WP2.opened ω p u v ↔ WP2.opened η p u v)) :
    restrictedIntrinsicBall D ω p r o = restrictedIntrinsicBall D η p r o := by
  ext x
  constructor
  · rintro ⟨w, hw, hs, hf, hD, hEdges⟩
    refine ⟨w, hw, hs, hf, hD, fun j hj => ?_⟩
    have hKj := hK (walk_prefix_mem_ball w (hw.trans hr) hs ⟨hD, hEdges⟩ hj.le)
    exact ⟨(hEdges j hj).1,
      (hEq _ hKj _ (hD j hj.le) (hD (j + 1) (by omega))).mp (hEdges j hj).2⟩
  · rintro ⟨w, hw, hs, hf, hD, hEdges⟩
    have hPrefix (i : ℕ) (hi : i ≤ w.len) : ∀ j < i, WP2.opened ω p (w.atSite j) (w.atSite (j + 1)) := by
      induction i with
      | zero => exact fun _ hj => (Nat.not_lt_zero _ hj).elim
      | succ i ih =>
        intro j hj
        by_cases hji : j < i
        · exact ih (by omega) j hji
        · have hjEq : j = i := by omega
          subst j
          have hLen : i ≤ w.len := by omega
          have hKi : w.atSite i ∈ K := hK ⟨⟨i, w.atSite⟩, hLen.trans (hw.trans hr), hs, rfl,
            fun k hk => hD k (hk.trans hLen),
            fun k hk => ⟨(hEdges k (hk.trans_le hLen)).1, ih hLen k hk⟩⟩
          exact (hEq _ hKi _ (hD i (by omega)) (hD (i + 1) hi)).mpr (hEdges i (by omega)).2
    exact ⟨w, hw, hs, hf, hD, fun j hj => ⟨(hEdges j hj).1, hPrefix _ le_rfl j hj⟩⟩

private theorem ball_finite (D : Set (Site dd)) (ω : WP2.Wgt dd) (p : ℝ) (r : ℕ) (o : Site dd) :
    (restrictedIntrinsicBall D ω p r o).Finite := by
  refine (WP2.FaceMass.finiteBox o r).finite_toSet.subset ?_
  rw [WP2.FaceMass.coe_finiteBox]
  rintro x ⟨w, hw, hstart, hfinish, _, hEdges⟩
  have hDist : ∀ a b : Site dd, WP2.adj a b → dist a b ≤ 1 := by
    intro a b hab
    rw [dist_eq_norm, ← WP2.ModelChecks.rad_eq_norm]
    have hbnd : WP2.rad (a - b) ≤ 1 := by
      unfold WP2.rad
      apply Finset.sup_le
      intro i _
      rcases hab with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        by_cases hij : i = j <;> simp [WP2.step, Pi.sub_apply, hij]
    exact_mod_cast hbnd
  have hLen (i : ℕ) (hi : i ≤ w.len) : dist (w.atSite i) o ≤ (i : ℝ) := by
    induction i with
    | zero => simp [hstart]
    | succ i ih =>
      have hStep := hDist _ _ (hEdges i (by omega)).1
      rw [dist_comm] at hStep
      have hTri := dist_triangle (w.atSite (i + 1)) (w.atSite i) o
      push_cast
      linarith only [hTri, hStep, ih (by omega)]
  have h := (hLen w.len le_rfl).trans (Nat.cast_le.mpr hw)
  rw [hfinish, dist_eq_norm, ← WP2.ModelChecks.rad_eq_norm] at h
  exact_mod_cast h

private def search (p : ℝ) (m : ℕ) : Set (Site dd) → List (Site dd) → Set (SpreadWgt dd 1)
  | _, [] => univ
  | D, o :: os => {ω | nearestLabels ω ∈ restrictedIntrinsicArm D p m o ∧
      ω ∈ search p m (D \ restrictedIntrinsicBall D (nearestLabels ω) p m o) os}

private def searchSlice (D : Set (Site dd)) (p : ℝ) (m : ℕ) (o : Site dd) (K : Finset (Site dd)) :
    Set (SpreadWgt dd 1) :=
  {ω | restrictedIntrinsicBall D (nearestLabels ω) p m o = K ∧
    nearestLabels ω ∈ restrictedIntrinsicArm D p m o}

private theorem searchSlice_info (D : Set (Site dd)) (p : ℝ) (m : ℕ) (o : Site dd) (K : Finset (Site dd)) :
    MeasurableSet[labelInfo (incidentBonds K)] (searchSlice D p m o K) := by
  have hBall : MeasurableSet {ω : WP2.Wgt dd | restrictedIntrinsicBall D ω p m o = (K : Set (Site dd))} := by
    have hEq : {ω : WP2.Wgt dd | restrictedIntrinsicBall D ω p m o = (K : Set (Site dd))} =
        ⋂ x : Site dd, if x ∈ K then {ω | x ∈ restrictedIntrinsicBall D ω p m o}
          else {ω | x ∈ restrictedIntrinsicBall D ω p m o}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, Set.ext_iff]
      exact forall_congr' fun x => by by_cases hx : x ∈ K <;> simp [hx]
    rw [hEq]
    apply MeasurableSet.iInter
    intro x
    split
    · exact measurable_restrictedIntrinsicBall D p m o x
    · exact (measurable_restrictedIntrinsicBall D p m o x).compl
  have hMeas : MeasurableSet (searchSlice D p m o K) := nearestLabels.measurable
    (hBall.inter (measurable_restrictedIntrinsicArm D p m o))
  refine measurableSet_labelInfo hMeas fun ω η hEq ⟨hK, hArm⟩ => ?_
  have hSame (r : ℕ) (hr : r ≤ m) : restrictedIntrinsicBall D (nearestLabels ω) p r o =
      restrictedIntrinsicBall D (nearestLabels η) p r o := by
    apply ball_stable hr (show restrictedIntrinsicBall D (nearestLabels ω) p m o ⊆ ↑K from hK.le)
    intro u hu v _ _
    exact opened_agree hEq p u v fun _ => ⟨u, hu, Sym2.mem_mk_left _ _⟩
  refine ⟨(hSame m le_rfl).symm.trans hK, ?_⟩
  unfold restrictedIntrinsicArm at hArm ⊢
  simpa only [mem_ofPred_eq, hSame m le_rfl, hSame (m - 1) (Nat.sub_le _ _)] using hArm

private theorem searchSlice_union (D : Set (Site dd)) (p : ℝ) (m : ℕ) (o : Site dd) :
    (⋃ K : Finset (Site dd), searchSlice D p m o K) = nearestLabels ⁻¹' restrictedIntrinsicArm D p m o := by
  ext ω
  constructor
  · intro h
    obtain ⟨K, _, hArm⟩ := mem_iUnion.mp h
    exact hArm
  · intro h
    let F := ball_finite D (nearestLabels ω) p m o
    exact mem_iUnion.mpr ⟨F.toFinset, F.coe_toFinset.symm, h⟩

private theorem search_union (D : Set (Site dd)) (p : ℝ) (m : ℕ) (o : Site dd) (os : List (Site dd)) :
    search p m D (o :: os) = ⋃ K : Finset (Site dd), searchSlice D p m o K ∩ search p m (D \ K) os := by
  ext ω
  constructor
  · rintro ⟨hArm, hSearch⟩
    have hUnion : ω ∈ nearestLabels ⁻¹' restrictedIntrinsicArm D p m o := hArm
    rw [← searchSlice_union] at hUnion
    obtain ⟨K, hK, hArm⟩ := mem_iUnion.mp hUnion
    exact mem_iUnion.mpr ⟨K, ⟨hK, hArm⟩, hK ▸ hSearch⟩
  · intro h
    obtain ⟨K, ⟨hK, hArm⟩, hSearch⟩ := mem_iUnion.mp h
    exact ⟨hArm, hK.symm ▸ hSearch⟩

private theorem search_stable (p : ℝ) (m : ℕ) (os : List (Site dd)) (D : Set (Site dd))
    {ω η : SpreadWgt dd 1} (hEq : EqOn ω η (cubeBonds 1 D)) (hω : ω ∈ search p m D os) :
    η ∈ search p m D os := by
  induction os generalizing D with
  | nil => exact mem_univ _
  | cons o os ih =>
    obtain ⟨hArm, hSearch⟩ := hω
    have hSame (r : ℕ) (hr : r ≤ m) : restrictedIntrinsicBall D (nearestLabels ω) p r o =
        restrictedIntrinsicBall D (nearestLabels η) p r o := by
      apply ball_stable hr (subset_univ _)
      intro u _ v hu hv
      exact opened_agree hEq p u v fun _ z hz => (Sym2.mem_iff.mp hz).elim (· ▸ hu) (· ▸ hv)
    refine ⟨?_, ?_⟩
    · unfold restrictedIntrinsicArm at hArm ⊢
      simpa only [mem_ofPred_eq, hSame m le_rfl, hSame (m - 1) (Nat.sub_le _ _)] using hArm
    · rw [← hSame m le_rfl]
      exact ih _ (fun e he => hEq (fun z hz => (he z hz).1)) hSearch

private theorem measurable_search (p : ℝ) (m : ℕ) (os : List (Site dd)) (D : Set (Site dd)) :
    MeasurableSet (search p m D os) := by
  induction os generalizing D with
  | nil => exact MeasurableSet.univ
  | cons o os ih =>
    rw [search_union]
    exact MeasurableSet.iUnion fun K =>
      (labelInfo_le _ _ (searchSlice_info D p m o K)).inter (ih _)

private theorem searchSlice_disjoint (D : Set (Site dd)) (p : ℝ) (m : ℕ) (o : Site dd) :
    Pairwise (fun K J => Disjoint (searchSlice D p m o K) (searchSlice D p m o J)) := by
  intro K J hne
  refine disjoint_left.mpr fun ω hK hJ => hne (Finset.coe_injective (hK.1.symm.trans hJ.1))

/-- The supremum over all roots and vertex restrictions of the radius-`m` arm probability. -/
def maxIntrinsicArmProbability (p : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ⨆ D : Set (Site dd), ⨆ o : Site dd, WP2.law dd (restrictedIntrinsicArm D p m o)

private theorem search_bound (p : ℝ) (m : ℕ) (os : List (Site dd)) (D : Set (Site dd)) :
    spreadLaw dd 1 (search p m D os) ≤ maxIntrinsicArmProbability p m ^ os.length := by
  let μ := spreadLaw dd 1
  let b := maxIntrinsicArmProbability p m
  induction os generalizing D with
  | nil => simp [search]
  | cons o os ih =>
    let A := searchSlice D p m o
    let B (K : Finset (Site dd)) := search p m (D \ K) os
    have hProd (K : Finset (Site dd)) : μ (A K ∩ B K) = μ (A K) * μ (B K) := by
      have hDis : Disjoint (incidentBonds K) (cubeBonds 1 (D \ (K : Set (Site dd)))) := by
        exact disjoint_left.mpr fun _ ⟨x, hx, hxe⟩ h => (h x hxe).2 hx
      have hB : MeasurableSet[labelInfo (cubeBonds 1 (D \ (K : Set (Site dd))))] (B K) :=
        measurableSet_labelInfo (measurable_search p m os _) (fun _ _ hEq hω => search_stable p m os _ hEq hω)
      have h := spreadLaw_real_inter hDis (searchSlice_info D p m o K) hB
      change (μ (A K ∩ B K)).toReal = (μ (A K)).toReal * (μ (B K)).toReal at h
      rw [← ENNReal.toReal_mul, ENNReal.toReal_eq_toReal_iff'
        (measure_ne_top μ _) (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))] at h
      exact h
    have hS : (∑' K, μ (A K)) = WP2.law dd (restrictedIntrinsicArm D p m o) := by
      rw [← measure_iUnion (searchSlice_disjoint D p m o) (fun K => labelInfo_le _ _ (searchSlice_info D p m o K)),
        searchSlice_union, ← nearestLabels_preserving.map_eq, MeasurableEquiv.map_apply]
    calc
      _ ≤ ∑' K, μ (A K ∩ B K) := by
        rw [search_union]
        exact measure_iUnion_le _
      _ = ∑' K, μ (A K) * μ (B K) := tsum_congr hProd
      _ ≤ ∑' K, μ (A K) * b ^ os.length := ENNReal.tsum_le_tsum fun K =>
        mul_le_mul' le_rfl (ih _)
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_right, hS, List.length_cons, pow_succ']
        exact mul_le_mul' ((le_iSup (fun x => WP2.law dd (restrictedIntrinsicArm D p m x)) o).trans
          (le_iSup (fun U : Set (Site dd) => ⨆ x, WP2.law dd (restrictedIntrinsicArm U p m x)) D)) le_rfl

private theorem ball_unchanged_under_restriction {D : Set (Site dd)} {ω : WP2.Wgt dd} {p : ℝ}
    {o : Site dd} {r m : ℕ} (hr : r ≤ m) (hD : restrictedIntrinsicBall univ ω p m o ⊆ D) :
    restrictedIntrinsicBall D ω p r o = restrictedIntrinsicBall univ ω p r o := by
  ext x
  constructor
  · rintro ⟨w, hw, hs, hf, _, hEdges⟩
    exact ⟨w, hw, hs, hf, fun _ _ => mem_univ _, hEdges⟩
  · rintro ⟨w, hw, hs, hf, hU, hEdges⟩
    exact ⟨w, hw, hs, hf, fun i hi => hD (walk_prefix_mem_ball w (hw.trans hr) hs ⟨hU, hEdges⟩ hi), hEdges⟩

private theorem search_of_disjoint_balls {ω : SpreadWgt dd 1} (p : ℝ) (m : ℕ)
    (os : List (Site dd)) (D : Set (Site dd))
    (hD : ∀ o ∈ os, restrictedIntrinsicBall univ (nearestLabels ω) p m o ⊆ D)
    (hA : ∀ o ∈ os, nearestLabels ω ∈ restrictedIntrinsicArm univ p m o)
    (hSep : os.Pairwise (fun a b => Disjoint (restrictedIntrinsicBall univ (nearestLabels ω) p m a)
      (restrictedIntrinsicBall univ (nearestLabels ω) p m b))) : ω ∈ search p m D os := by
  induction os generalizing D with
  | nil => exact mem_univ _
  | cons o os ih =>
    have hSame := ball_unchanged_under_restriction le_rfl (hD o (List.mem_cons_self ..))
    refine ⟨?_, ?_⟩
    · have hArm := hA o (List.mem_cons_self ..)
      unfold restrictedIntrinsicArm at hArm ⊢
      simpa only [mem_ofPred_eq, hSame, ball_unchanged_under_restriction (Nat.sub_le m 1)
        (hD o (List.mem_cons_self ..))] using hArm
    · rw [hSame]
      refine ih _ (fun x hx z hz => ⟨hD x (List.mem_cons_of_mem _ hx) hz, fun ho => ?_⟩)
        (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hSep.of_cons
      exact disjoint_left.mp ((List.pairwise_cons.mp hSep).1 x hx) ho hz

private theorem concatenate_walks {D : Set (Site dd)} {ω : WP2.Wgt dd} {p : ℝ}
    (v w : WP2.Walk dd) (hJoin : v.atSite v.len = w.atSite 0)
    (hv : v.inside D (WP2.opened ω p)) (hw : w.inside D (WP2.opened ω p)) :
    ∃ U : WP2.Walk dd, U.len = v.len + w.len ∧ U.atSite 0 = v.atSite 0 ∧
      U.atSite U.len = w.atSite w.len ∧ U.inside D (WP2.opened ω p) := by
  let U : WP2.Walk dd := ⟨v.len + w.len,
    fun i => if i ≤ v.len then v.atSite i else w.atSite (i - v.len)⟩
  have hFirst (i : ℕ) (hi : i ≤ v.len) : U.atSite i = v.atSite i := by simp [U, hi]
  have hSecond (j : ℕ) : U.atSite (v.len + j) = w.atSite j := by
    cases j with
    | zero => simpa only [add_zero] using (hFirst v.len le_rfl).trans hJoin
    | succ j => simp [U]
  refine ⟨U, rfl, hFirst _ (Nat.zero_le _), hSecond w.len, ?_, ?_⟩
  · intro i hi
    by_cases h : i ≤ v.len
    · rw [hFirst i h]
      exact hv.1 i h
    · have hidx : i = v.len + (i - v.len) := by omega
      have hlen : i - v.len ≤ w.len := by change i ≤ v.len + w.len at hi; omega
      rw [congrArg U.atSite hidx, hSecond]
      exact hw.1 _ hlen
  · intro i hi
    change i < v.len + w.len at hi
    by_cases h : i < v.len
    · rw [hFirst i h.le, hFirst (i + 1) (by omega)]
      exact hv.2 i h
    · have hi₀ : i = v.len + (i - v.len) := by omega
      have hi₁ : i + 1 = v.len + ((i - v.len) + 1) := by omega
      rw [congrArg U.atSite hi₀, congrArg U.atSite hi₁, hSecond, hSecond]
      exact hw.2 _ (by omega)

private theorem ball_disjoint_of_separation {ω : WP2.Wgt dd} {p : ℝ} {m : ℕ}
    {a b : Site dd} (h : b ∉ restrictedIntrinsicBall univ ω p (2 * m + 2) a) :
    Disjoint (restrictedIntrinsicBall univ ω p m a) (restrictedIntrinsicBall univ ω p m b) := by
  refine disjoint_left.mpr ?_
  rintro x ⟨v, hvl, hvs, hvf, hv⟩ ⟨w, hwl, hws, hwf, hw⟩
  let wRev : WP2.Walk dd := ⟨w.len, fun i => w.atSite (w.len - i)⟩
  have hJoin : v.atSite v.len = wRev.atSite 0 := by simpa [wRev, hwf] using hvf
  have hRev : wRev.inside univ (WP2.opened ω p) := by
    refine ⟨fun _ _ => mem_univ _, fun i hi => ?_⟩
    have hIdx : w.len - (i + 1) + 1 = w.len - i := by change i < w.len at hi; omega
    have hStep := invasion_open_symm (hw.2 (w.len - (i + 1)) (by change i < w.len at hi; omega)).2
    rw [hIdx] at hStep
    exact ⟨hStep.1, hStep⟩
  obtain ⟨U, hU, hStart, hEnd, hOpen⟩ := concatenate_walks v wRev hJoin hv hRev
  apply h
  change U.len = v.len + w.len at hU
  refine ⟨U, by omega, hStart.trans hvs, ?_, hOpen⟩
  simpa [wRev] using hEnd.trans (by simpa [wRev] using hws)

private theorem arm_of_infinite_cluster {ω : WP2.Wgt dd} {p : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {o : Site dd} (hInf : (WP2.cluster ω p univ o).Infinite) : ω ∈ restrictedIntrinsicArm univ p r o := by
  by_contra hn
  have hNested : restrictedIntrinsicBall univ ω p r o ⊆ restrictedIntrinsicBall univ ω p (r - 1) o :=
    fun x hx => by_contra fun hx' => hn ⟨x, hx, hx'⟩
  apply hInf ((ball_finite univ ω p (r - 1) o).subset ?_)
  rintro x ⟨w, hStart, hEnd, _, hEdges⟩
  have hPath (i : ℕ) (hi : i ≤ w.len) : w.atSite i ∈ restrictedIntrinsicBall univ ω p (r - 1) o := by
    induction i with
    | zero => exact ⟨⟨0, w.atSite⟩, Nat.zero_le _, hStart, rfl, fun _ _ => mem_univ _, by simp⟩
    | succ i ih =>
      obtain ⟨v, hvl, hvs, hvf, hv⟩ := ih (by omega)
      let step : WP2.Walk dd := ⟨1, fun j => w.atSite (i + j)⟩
      have hJoin : v.atSite v.len = step.atSite 0 := by simpa [step] using hvf
      have hStep : step.inside univ (WP2.opened ω p) := by
        refine ⟨fun _ _ => mem_univ _, fun j hj => ?_⟩
        have hj₀ : j = 0 := by change j < 1 at hj; omega
        subst j
        simpa [step] using hEdges i (by omega)
      obtain ⟨U, hU, hUStart, hUEnd, hOpen⟩ := concatenate_walks v step hJoin hv hStep
      change U.len = v.len + 1 at hU
      exact hNested ⟨U, by omega, hUStart.trans hvs, hUEnd, hOpen⟩
  exact hEnd ▸ hPath w.len le_rfl

/-- [PROVED] The probability of a prescribed list of separated infinite-cluster sites
is bounded by the uniform restricted arm probability to the power of the list length.
Each ball is determined by incident bonds, and the next search uses only bonds
whose endpoints both survive the deletion. -/
theorem invasion_separated_representatives (p : ℝ) (m : ℕ) (hm : 1 ≤ m) (os : List (Site dd)) :
    WP2.law dd {ω | (∀ o ∈ os, (WP2.cluster ω p univ o).Infinite) ∧
      os.Pairwise (fun a b => b ∉ restrictedIntrinsicBall univ ω p (2 * m + 2) a)} ≤
      maxIntrinsicArmProbability p m ^ os.length := by
  rw [← nearestLabels_preserving.map_eq, MeasurableEquiv.map_apply]
  refine (measure_mono ?_).trans (search_bound p m os univ)
  intro ω hω
  obtain ⟨hInf, hFar⟩ := hω
  exact search_of_disjoint_balls p m os univ (fun _ _ => subset_univ _)
    (fun o ho => arm_of_infinite_cluster hm (hInf o ho)) (hFar.imp fun h => ball_disjoint_of_separation h)

/-- [PROVED] At the separation scale in [9], the probability of prescribed
representatives is controlled by critical arm probabilities in the remaining graphs. -/
theorem invasion_separated_representatives_near_critical {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (hp : pc + h ≤ 1) (os : List (Site dd)) :
    let m := ⌊h⁻¹⌋₊
    WP2.law dd {ω | (∀ o ∈ os, (WP2.cluster ω (pc + h) univ o).Infinite) ∧
      os.Pairwise (fun a b => b ∉ restrictedIntrinsicBall univ ω (pc + h) (2 * m + 2) a)} ≤
      (ENNReal.ofReal (Real.exp (4 / pc)) * maxIntrinsicArmProbability pc m) ^ os.length := by
  dsimp only
  let m := ⌊h⁻¹⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_inv₀ hh).mpr hh₁)
  refine (invasion_separated_representatives (pc + h) m hm os).trans ?_
  gcongr
  refine iSup_le fun D => iSup_le fun o => (invasion_intrinsic_arm_near_critical hh hh₁ hp D o).trans ?_
  refine mul_le_mul' le_rfl ?_
  exact (le_iSup (fun x => WP2.law dd (restrictedIntrinsicArm D pc m x)) o).trans
    (le_iSup (fun U : Set (Site dd) => ⨆ x, WP2.law dd (restrictedIntrinsicArm U pc m x)) D)

end MSF10
