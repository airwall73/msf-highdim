import MSF10.Bootstrap
import C710.Proofs.DeletedEnvelope

/-! Lines 50–51, 534–554 and 580. Restrict the common labels to actual bonds.
The two threshold conventions differ only on a countable union of null events. -/
noncomputable section
namespace C710.Transfer

open MeasureTheory Filter Percolation Coupling Orbit Triangle Numeric StartingPoint Punctured
open MSF.Highdim (spreadAdj spreadGraph SpreadWgt SpreadBond spreadLaw spreadOpened
  spreadWeight spreadCluster spreadPc)
open scoped ENNReal

theorem adj (x y : Point) : spreadAdj 1 x y ↔ (graph nnSteps).Adj x y := by
  rw [(graph nnSteps).adj_comm x y, graph_adj nn.nonzero nn.symmetric]
  rfl

private def restrictLabels (u : Labels 10) : SpreadWgt 10 1 := fun e => u e.val

private theorem restrict_law : (uniforms 10).map restrictLabels = spreadLaw 10 1 :=
  Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ => (volume : Measure unitInterval))
    (f := fun e : SpreadBond 10 1 => e.val) Subtype.val_injective

private def bonds (p : unitInterval) (u : SpreadWgt 10 1) : Configuration 10 :=
  {e | ∃ h : e ∈ (spreadGraph 10 1).edgeSet, u ⟨e,h⟩ ≤ p}

private theorem measurable_bonds (p : unitInterval) : Measurable (bonds p) := by
  apply measurable_setOfPred.comp
  apply Measurable.of_eval
  intro e
  apply Measurable.exists
  intro h
  exact measurableSet_setOfPred.mp
    ((measurableSet_Iic (a := p)).preimage (measurable_pi_apply (⟨e,h⟩ : SpreadBond 10 1)))

private theorem mem_bonds (u : SpreadWgt 10 1) (p : unitInterval) (x y : Point) :
    (openGraph (bonds p u)).Adj x y ↔ spreadOpened u p x y := by
  rw [openGraph_adj, spreadOpened, spreadWeight]
  change ((∃ h : spreadAdj 1 x y, u ⟨s(x,y),h⟩ ≤ p) ∧ x ≠ y) ↔ _
  by_cases h : spreadAdj 1 x y
  · rw [dite_eq_left h]
    exact ⟨fun ⟨⟨_,hu⟩,_⟩ => ⟨h,hu⟩, fun ⟨_,hu⟩ => ⟨⟨h,hu⟩, ((adj x y).mp h).ne⟩⟩
  · simp [h]

private theorem bonds_law (p : unitInterval) :
    (spreadLaw 10 1).map (bonds p) = bondLaw nnSteps p := by
  have hr : Measurable restrictLabels := Measurable.of_eval fun e => measurable_pi_apply e.val
  have ht : ∀ᵐ u ∂uniforms 10, ∀ e, u e ≠ p := by
    rw [ae_all_iff]
    intro e
    rw [ae_iff]
    simp only [ne_eq, not_not]
    change uniforms 10 ((fun u : Labels 10 => u e) ⁻¹' {p}) = 0
    rw [← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton p), uniforms,
      Measure.infinitePi_map_eval, measure_singleton]
  rw [← restrict_law, Measure.map_map (measurable_bonds p) hr, ← law]
  apply Measure.map_congr
  filter_upwards [ht] with u hu
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [Function.comp_apply, mem_level, SimpleGraph.mem_edgeSet, ← adj]
    change (∃ _ : spreadAdj 1 x y, u s(x,y) ≤ p) ↔ _
    rw [le_iff_lt_or_eq, or_iff_left (hu _)]
    exact ⟨fun ⟨h,h'⟩ => ⟨h',h⟩, fun ⟨h',h⟩ => ⟨h,h'⟩⟩

private theorem cluster (p : unitInterval) (u : SpreadWgt 10 1) (x : Point) :
    spreadCluster u p x = openCluster (bonds p u) x := by
  have he : (openGraph (bonds p u)).Adj = spreadOpened u p :=
    funext fun a => funext fun b => propext (mem_bonds u p a b)
  ext y
  change Relation.ReflTransGen _ _ _ ↔ (openGraph _).Reachable _ _
  rw [SimpleGraph.reachable_iff_reflTransGen, he]

/-- The zero-to-site connection probability agrees for every parameter. -/
theorem tau_eq (p : unitInterval) (x : Point) : MSF10.tau p x = tau nnSteps p x := by
  rw [MSF10.tau, tau, measureReal_def, measureReal_def, ← bonds_law,
    Measure.map_apply (measurable_bonds _) (measurableSet_connection _ _)]
  congr 2
  ext u
  simp only [Set.mem_ofPred_eq, cluster]
  rfl

theorem chi_eq (p : unitInterval) : MSF10.chi p = chi p := by
  rw [MSF10.chi, chi, param_val]
  exact tsum_congr (tau_eq p)

/-- Subcritical C710 parameters lie below the other threshold as well. -/
theorem pc_le : (pc nnSteps : ℝ) ≤ MSF10.pc := by
  change pc nnSteps ≤ spreadPc 10 1
  apply le_sInf
  intro p hp
  have he : 0 < bondLaw nnSteps p (percolatesAt 0) := by
    rw [← bonds_law, Measure.map_apply (measurable_bonds _) (measurableSet_percolatesAt _)]
    change 0 < spreadLaw 10 1 {u | (spreadCluster u p 0).Infinite} at hp
    simp_rw [cluster] at hp
    exact hp
  change criticalProb (graph nnSteps) 0 ≤ (p : ℝ)
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r (⟨hr,-⟩|hr)
    · exact hr.1
    · exact (Set.mem_singleton_iff.mp hr).symm ▸ zero_le_one
  · exact Or.inl ⟨p.property, ENNReal.toReal_pos he.ne' (measure_ne_top _ _)⟩

/-- R00, line 580. Remove precisely the same unordered pair in both models. -/
theorem deleted_eq (p : unitInterval) (x y : Point) :
    MSF10.deletedTau p 0 neighbour x y = (kernel p x y).toReal := by
  let ev : Set (Configuration 10) := {w | w \ {missing} ∈ connection x y}
  have hm : MeasurableSet ev := by
    have h : Measurable fun w : Configuration 10 => w \ {missing} := by
      apply measurable_setOfPred.comp
      apply Measurable.of_eval
      intro e
      exact (measurable_set_mem e).and measurable_const
    exact h (measurableSet_connection x y)
  have hprob : kernel p x y = bondLaw nnSteps p ev := by
    rw [← law, Measure.map_apply (measurable_level _ _) hm]
    rfl
  rw [MSF10.deletedTau, measureReal_def, hprob, ← bonds_law,
    Measure.map_apply (measurable_bonds p) hm]
  congr 2
  ext u
  have hrel : (openGraph (bonds p u \ {missing})).Adj =
      fun a b => spreadOpened u p a b ∧ s(a,b) ≠ missing := by
    funext a b
    rw [← mem_bonds, openGraph_adj, openGraph_adj, Set.mem_sdiff, Set.mem_singleton_iff]
    apply propext
    tauto
  change Relation.ReflTransGen _ x y ↔ (openGraph _).Reachable x y
  rw [SimpleGraph.reachable_iff_reflTransGen, hrel]

end C710.Transfer
