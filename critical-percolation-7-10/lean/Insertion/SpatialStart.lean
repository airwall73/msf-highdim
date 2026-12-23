module

public import Insertion.Payment

@[expose] public section


/-! N09, R10. Finite open paths and the nonbacktracking walk majorant. -/
noncomputable section
namespace C710.Squares

open C710.Directed Numeric StartingPoint Percolation Coupling MeasureTheory
open scoped ENNReal

def bonds : V → List V → Cuts
  | _, [] => ∅
  | x, w::l => insert s(x,w) (bonds w l)

variable {D : Cuts} {x y : V} {u : Labels 10}

abbrev paths (D : Cuts) (x y : V) := {l : List V // Simple D [] x y l ∧
  (bonds x l).card = l.length ∧ (bonds x l : Configuration 10) ⊆ (graph nnSteps).edgeSet}

/-- Convert a simple witness to a list of genuine vertices and keep
its exact set of open bonds, including its cardinality. -/
theorem witness (p : unitInterval)
    (a : (openGraph (atLevel nnSteps p u \ (D : Configuration 10))).Walk x y)
    (ha : a.IsPath) (h : List V) (hh : ∀ z ∈ a.support, z ∉ h) :
    ∃ l, Simple D h x y l ∧ (bonds x l).card = l.length ∧
      (bonds x l : Configuration 10) ⊆ (graph nnSteps).edgeSet ∧
      (bonds x l : Configuration 10) ⊆ atLevel nnSteps p u ∧ bonds x l = a.edges.toFinset := by
  induction a generalizing h with
  | nil => exact ⟨[],rfl,by simp [bonds]⟩
  | @cons x w y e a ih =>
    have ht := ha.isTrail.edges_nodup
    rw [SimpleGraph.Walk.edges_cons,List.nodup_cons] at ht
    rw [SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_cons,List.nodup_cons] at ha
    rw [SimpleGraph.Walk.support_cons] at hh
    have hn : ∀ z ∈ a.support, z ∉ x::h := by
      intro z hz
      exact fun hm => (List.mem_cons.mp hm).elim (fun he => ha.1 (he ▸ hz))
        (hh z (List.mem_cons.mpr (Or.inr hz)))
    obtain ⟨l,hl,hc,hg,ho,he⟩ := ih (SimpleGraph.Walk.IsPath.mk' ha.2) _ hn
    have hw := ((openGraph_adj _ _ _).mp e).1
    have hs := (mem_level.mp hw.1).2
    have hm : w ∈ near D x := mem_near.mpr ⟨(graph_adj Orbit.nn.nonzero Orbit.nn.symmetric _ _).mp
      ((graph nnSteps).mem_edgeSet.mp hs),hw.2⟩
    have hf : w ∉ h := hh w (by simp)
    refine ⟨w::l,⟨hm,hf,hl⟩,?_,?_,?_,?_⟩
    · rw [bonds,Finset.card_insert_of_notMem (by simpa [he] using ht.1),hc,List.length_cons]
    · rw [bonds,Finset.coe_insert]; exact Set.insert_subset hs hg
    · rw [bonds,Finset.coe_insert]; exact Set.insert_subset hw.1 ho
    simp [bonds,he]

theorem cylinder (p : unitInterval) (F : Cuts) (hf : (F : Configuration 10) ⊆ (graph nnSteps).edgeSet) :
    uniforms 10 {u | (F : Configuration 10) ⊆ atLevel nnSteps p u} = ENNReal.ofReal (p:ℝ)^F.card := by
  have hm : MeasurableSet {ω : Configuration 10 | (F : Configuration 10) ⊆ ω} := by
    have he : {ω : Configuration 10 | (F : Configuration 10) ⊆ ω} =
        ⋂ e ∈ (F : Configuration 10), {ω : Configuration 10 | e ∈ ω} := by
      ext ω; simp [Set.subset_def]
    rw [he]
    exact MeasurableSet.biInter F.countable_toSet fun _ _ => measurableSet_mem _
  change uniforms 10 (atLevel nnSteps p ⁻¹' {ω | (F : Configuration 10) ⊆ ω}) = _
  rw [← Measure.map_apply (measurable_level _ _) hm,law,← ENNReal.ofReal_pow p.property.1,
    ← bondPercolation_real_setOf_subset _ _ _ hf,measureReal_def,ENNReal.ofReal_toReal
      (measure_ne_top _ _)]
  rfl

/-- N09 and R10, lines 554 and 615. The union bound counts an open
cylinder for each original path, with no independence claim between paths. -/
theorem union (D : Cuts) (p : unitInterval) (x y : V) :
    Deletion.prob nnSteps p D x y ≤ ∑' l : paths D x y, ENNReal.ofReal (p:ℝ)^l.val.length := by
  let E (l : paths D x y) := {u | (bonds x l.val : Configuration 10) ⊆ atLevel nnSteps p u}
  have sub : Deletion.event nnSteps p D x y ⊆ ⋃ l, E l := by
    intro u hu
    obtain ⟨a,ha⟩ := (show (openGraph (atLevel nnSteps p u \ (D : Configuration 10))).Reachable x y
      from hu).exists_isPath
    obtain ⟨l,hl,hc,hg,ho,_⟩ := witness p a ha [] (by simp)
    exact Set.mem_iUnion.mpr ⟨⟨l,hl,hc,hg⟩,ho⟩
  apply ((measure_mono sub).trans (measure_iUnion_le E)).trans
  exact ENNReal.tsum_le_tsum fun l =>
    (cylinder p _ l.property.2.2).le.trans_eq (by rw [l.property.2.1])

theorem comparison (D : Cuts) (f : V → ℕ) (R : Finset V)
    (hb : ∀ x, Blocked D x (f x)) (hn : ∀ x, f x ≤ 36)
    (hr : ∀ u, u ∉ R → f u = 0) (x y : V) :
    Deletion.prob nnSteps start D x y ≤ bill f R * mass D q x y := by
  apply (union D start x y).trans
  apply le_trans _ (mul_le_mul_right (total_credit D x y) (bill f R))
  apply le_trans _ (mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
    (show Function.Injective (Subtype.val : paths D x y → List V) from Subtype.val_injective)
      (credit D [] x y)) (bill f R))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun l => ?_
  simpa [reserve,Bent,start] using
    pay_path f R hb hn (fun z _ => hr z) (empty x) l.property.1

/-- N09, line 554. Pointwise spatial initialization at the exact p₂. -/
theorem spatial_start : Prefixes.Initial := by
  intro y
  have h := comparison ∅ (fun _ => 0) ∅
    (fun _ => ⟨∅,by simp,by simp [Avoid]⟩) (by simp) (by simp) 0 y
  rw [Directed.endpoint,sub_zero] at h
  have he : Deletion.prob nnSteps start (↑(∅ : Cuts)) 0 y = positiveTau nnSteps start y := by
    simp only [Deletion.prob,Deletion.event,Finset.coe_empty,Set.sdiff_empty,positiveTau,tau,
      measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [← law,Measure.map_apply (measurable_level _ _) (measurableSet_connection _ _)]
    rfl
  rw [he] at h
  simpa [bill] using h

end C710.Squares
