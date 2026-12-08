import MSF10.Invasion

/-! The free and wired equality in the nearest-neighbour invasion argument. -/

noncomputable section

namespace MSF10

open Filter Function MeasureTheory Set
open WP2 (Site)
open MSF.Highdim (ForestMeetingInput SpreadBond SpreadWgt spreadLaw spreadOpened spreadWeight)
open scoped Classical

open private nearestLabels nearestLabels_preserving nearestOpened_iff nearestWeight_eq wp2_adj_iff
  wp2_connectedIn_iff from MSF10.FiniteSource
open private invasion_nearestForestConnected from MSF10.Invasion
open private connectedIn fullPrimVisited invasionSites from MSF.Highdim.StatementsA
open private ordinaryPrimNext ordinaryPrimSites from MSF.Highdim.StatementsB
open private fullPrimVisited_eq_ordinaryPrimSites from MSF.Highdim.Skeleton
open private ordinaryPrimNext_minimizes ordinaryPrimSites_mono path_crosses spreadLaw_ae_injective spreadOpened_symm
  spreadWeight_eq_label from MSF.Highdim.ProofForestLower

private def otherOpen (ω : SpreadWgt dd 1) (p : ℝ) (x y u v : Site dd) : Prop :=
  spreadOpened ω p u v ∧ s(u, v) ≠ s(x, y)

private theorem otherOpen_symm (ω : SpreadWgt dd 1) (p : ℝ) (x y : Site dd) :
    Std.Symm (otherOpen ω p x y) :=
  ⟨fun _ _ h => ⟨spreadOpened_symm h.1, by rw [Sym2.eq_swap]; exact h.2⟩⟩

private theorem invasion_in_infinite_side {ω : SpreadWgt dd 1} (hω : Injective ω)
    {x y o : Site dd} (ha : WP2.adj x y)
    (hInf : {z | Relation.ReflTransGen (otherOpen ω (spreadWeight ω x y) x y) o z}.Infinite) :
    invasionSites ω o ⊆ {z | Relation.ReflTransGen (otherOpen ω (spreadWeight ω x y) x y) o z} := by
  let w := spreadWeight ω x y
  let pEdge := otherOpen ω w x y
  let C := {z | Relation.ReflTransGen pEdge o z}
  have hStrict {u v : Site dd} (h : pEdge u v) : spreadWeight ω u v < w := by
    refine h.1.2.lt_of_ne fun hEq => h.2 ?_
    have hWeight := hEq
    change spreadWeight ω u v = spreadWeight ω x y at hWeight
    rw [spreadWeight_eq_label _ h.1.1, spreadWeight_eq_label _ ((wp2_adj_iff x y).mp ha)] at hWeight
    exact congrArg Subtype.val (hω (Subtype.ext hWeight))
  have hInside (n : ℕ) : (ordinaryPrimSites ω {o} n : Set (Site dd)) ⊆ C := by
    induction n with
    | zero =>
      intro z hz
      have hEq : z = o := by simpa [ordinaryPrimSites] using hz
      subst z
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      let P := ordinaryPrimSites ω {o} n
      have hSeed : o ∈ ordinaryPrimSites ω {o} n := by
        exact ordinaryPrimSites_mono ω {o} (Nat.zero_le n) (by simp [ordinaryPrimSites])
      have hOutside : ¬ C ⊆ (P : Set (Site dd)) := fun h => hInf (P.finite_toSet.subset h)
      obtain ⟨z, hz, hzOut⟩ := Set.not_subset.mp hOutside
      obtain ⟨u, hu, v, hv, hOpen, _⟩ := path_crosses hz hSeed hzOut
      rw [ordinaryPrimSites]
      cases he : ordinaryPrimNext ω P with
      | none => exact ih
      | some e =>
        obtain ⟨⟨heIn, _, heAdj⟩, hMin⟩ := ordinaryPrimNext_minimizes he
        have hBelow : spreadWeight ω e.1 e.2 < w := (hMin (u, v) ⟨hu, hv, hOpen.1.1⟩).trans_lt (hStrict hOpen)
        have hNe : s(e.1, e.2) ≠ s(x, y) := by
          intro hEq
          have hB : (⟨s(e.1, e.2), heAdj⟩ : SpreadBond dd 1) = ⟨s(x, y), (wp2_adj_iff x y).mp ha⟩ :=
            Subtype.ext hEq
          apply hBelow.ne
          change spreadWeight ω e.1 e.2 = spreadWeight ω x y
          rw [spreadWeight_eq_label _ heAdj, spreadWeight_eq_label _ ((wp2_adj_iff x y).mp ha), hB]
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact (ih heIn).tail ⟨⟨heAdj, hBelow.le⟩, hNe⟩
        · exact ih hv
  intro z hz
  obtain ⟨n, hn⟩ := (show ∃ n, z ∈ ordinaryPrimSites ω {o} n from by
    simpa only [invasionSites, mem_ofPred_eq, fullPrimVisited_eq_ordinaryPrimSites] using hz)
  exact hInside n hn

/-- [PROVED] The released forest-meeting premise forces the free and wired
forests to agree almost surely on the nearest-neighbour lattice. If a free
edge failed the wired test, each endpoint's invasion would remain in its own
infinite component of strictly lighter edges, contradicting meeting. -/
theorem invasion_forest_eq_wired_of_meeting (meeting : ForestMeetingInput) :
    ∀ᵐ ω ∂WP2.law dd, WP2.forest ω = WP2.wired ω := by
  rw [← nearestLabels_preserving.map_eq, nearestLabels.measurableEmbedding.ae_map_iff]
  filter_upwards [spreadLaw_ae_injective (d := dd) (R := 1),
    meeting.connected_iff_meeting dd 1 (by decide) (by decide)] with ω hω hMeet
  funext x y
  apply propext
  refine ⟨fun hFree => ⟨hFree, ?_⟩, fun h => h.1⟩
  let w := spreadWeight ω x y
  let rel := otherOpen ω w x y
  have hAlt (u v : Site dd) : WP2.alternative (nearestLabels ω) x y u v ↔ rel u v := by
    rw [WP2.alternative, nearestWeight_eq ω hFree.1, nearestOpened_iff]
    have hSame : WP2.sameBond x y u v ↔ s(u, v) = s(x, y) :=
      ⟨fun h => (Sym2.eq_iff.mpr h).symm, fun h => Sym2.eq_iff.mp h.symm⟩
    exact and_congr_right (fun _ => not_congr hSame)
  have hPaths (u v : Site dd) :
      WP2.connected univ (WP2.alternative (nearestLabels ω) x y) u v ↔
        Relation.ReflTransGen rel u v := by
    rw [wp2_connectedIn_iff univ (fun _ _ h => h.1.1)]
    simp only [connectedIn, mem_univ, true_and]
    exact ⟨fun h => h.mono (fun a b => (hAlt a b).mp) _ _,
      fun h => h.mono (fun a b => (hAlt a b).mpr) _ _⟩
  have hConn : WP2.connected univ (WP2.forest (nearestLabels ω)) x y := by
    rw [wp2_connectedIn_iff univ (fun _ _ h => h.1)]
    exact ⟨mem_univ _, mem_univ _, Relation.ReflTransGen.single ⟨mem_univ _, mem_univ _, hFree⟩⟩
  obtain ⟨z, hx, hy⟩ := (hMeet x y).mp ((invasion_nearestForestConnected ω x y).mp hConn)
  rintro ⟨hX, hY⟩
  have hxInf : {t | Relation.ReflTransGen rel x t}.Infinite := hX.mono fun t ht => (hPaths x t).mp ht
  have hyInf : {t | Relation.ReflTransGen rel y t}.Infinite := hY.mono fun t ht => (hPaths y t).mp ht
  have hxPath := invasion_in_infinite_side hω hFree.1 hxInf hx
  have hyPath := invasion_in_infinite_side hω hFree.1 hyInf hy
  let : Std.Symm rel := otherOpen_symm ω w x y
  exact hFree.2 ((hPaths x y).mpr (hxPath.trans (symm hyPath)))

end MSF10
