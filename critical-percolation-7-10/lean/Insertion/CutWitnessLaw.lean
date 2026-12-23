module

public import Insertion.CutWitness

@[expose] public section


/-! Ordered disjoint occurrence for repulsive diagrams, lines
1159–1172 and 1556–1575. The one-bond conditional probability
calculation only needs the product structure of the actual law. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}


namespace Witness
open ProbabilityTheory
variable {e : Bond} {S : Finset Bond}

def prob (p : unitInterval) (e : Bond) := (law p).real (cylinder e)

theorem prob_le (p : unitInterval) (e : Bond) : prob p e ≤ (p:ℝ) := by
  by_cases h : e ∈ (graph nnSteps).edgeSet
  · exact (bondPercolation_cylinder _ _ h).le
  have hs : ∀ᵐ w ∂law p, w ⊆ (graph nnSteps).edgeSet := setBernoulli_ae_subset
  have hz : law p (cylinder e) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hs] with w hw
    exact fun he => h (hw he)
  simp only [prob,measureReal_def,hz,ENNReal.toReal_zero]
  exact p.property.1

theorem factor (p : unitInterval) (h : e ∉ S) (F : Family) :
    (law p).real (cylinder e ∩ seen S F) = prob p e * (law p).real (seen S F) := by
  have hd : Disjoint ({e} : Config) (S : Config) := Set.disjoint_singleton_left.mpr h
  have hc : DeterminedBy (cylinder e) {e} := by
    rw [determinedBy_iff]
    intro w r hx
    simpa [cylinder] using Set.ext_iff.mp hx e
  exact bondPercolation_real_inter_of_disjoint (graph nnSteps) p hd hc (local_seen S F)
    (measurableSet_mem _) (local_seen S F).measurableSet_of_finset

theorem recurrence (p : unitInterval) (h : e ∉ S) (F : Family) :
    (law p).real (seen ↑(insert e S) F) =
      (1-prob p e)*(law p).real (seen S F) + prob p e*(law p).real (seen S (use e F)) := by
  have ht : MeasurableSet (cylinder e ∩ seen S (use e F)) :=
    (measurableSet_mem _).inter (local_seen S _).measurableSet_of_finset
  have he := measureReal_union_add_inter (μ:=law p) (s:=seen S F) ht
    (measure_ne_top _ _) (measure_ne_top _ _)
  have hi : seen S F ∩ (cylinder e ∩ seen S (use e F)) = cylinder e ∩ seen S F :=
    Set.ext fun _ => ⟨fun a => ⟨a.2.1,a.1⟩,fun a => ⟨a.2,a.1,mono _ (old _ _) a.2⟩⟩
  rw [hi,factor _ h,factor _ h] at he
  rw [coe_insert,expose]
  linarith only [he]

theorem joined (p : unitInterval) (h : e ∉ S) (F G : Family) :
    (law p).real (seen ↑(insert e S) (join F G)) ≤
      (1-2*prob p e)*(law p).real (seen S (join F G)) +
      prob p e*((law p).real (seen S (join (use e F) G)) +
        (law p).real (seen S (join F (use e G)))) := by
  have hi : seen S (join F G) ⊆ seen S (join (use e F) G) ∩ seen S (join F (use e G)) :=
    Set.subset_inter (mono _ (join_mono (old _ _) (Set.Subset.refl _)))
      (mono _ (join_mono (Set.Subset.refl _) (old _ _)))
  have hu := measureReal_union_add_inter (μ:=law p) (s:=seen S (join (use e F) G))
    (local_seen S (join F (use e G))).measurableSet_of_finset (measure_ne_top _ _) (measure_ne_top _ _)
  have hw := (add_le_add (measureReal_mono (open_sub (S:=(S:Config)) h F G))
    (measureReal_mono hi)).trans_eq hu
  rw [recurrence _ h]
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ prob p e from measureReal_nonneg)]

end Witness

end C710.NoBLE.Directed.Spatial.Cut
