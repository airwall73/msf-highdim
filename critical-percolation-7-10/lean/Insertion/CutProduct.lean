module

public import Insertion.CutEvent

@[expose] public section


/-! N29, line 749, FH (3.18). Factor the cutting event by independence. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

variable {w r : Config} {x y u v t z : Point} {A : Vert}

theorem mem_piece {B : Config} {C : Cluster} :
    w ∈ piece B A x y u v C ↔ Conn (w \ B) x y ∧ Hit (w \ B) A x y u v ∧
      Early (w \ B) A x u ∧ side (w \ B) x u v = C := by
  constructor
  · rintro ⟨⟨hb,hu,hv,hc,hh⟩,he,hf⟩
    rw [← hc] at hu hv
    have ht := (early_drop hu hv).mp hh
    change Conn (off (w \ B) C) v y at hf
    rw [← hc] at hf
    exact ⟨(ht.1.1.trans (link ⟨he,hb⟩)).trans (extend Set.sdiff_subset hf),
      ⟨⟨he,hb⟩,hu,hv,stays hf hv,ht.1⟩,ht,hc⟩
  · rintro ⟨a,h,hu,hc⟩
    refine ⟨⟨h.occ.2,(show u ∈ (C : Vert) by rw [← hc]; exact h.left),?_,hc,(early_drop h.left h.right).mpr hu⟩,h.occ.1,?_⟩
    · rw [← hc]; exact h.right
    · change Conn (off (w \ B) C) v y
      rw [← hc]
      exact (outside h.left h.right (Set.Subset.refl _) h.cuts a).2.2

theorem closed_local (B : Config) (A : Vert) (x u v : Point) (C : Cluster) :
    DeterminedBy (closed B A x u v C) (touch C \ {s(u,v)}) := by
  have ifftrace (r : Config) :
      (openCluster r x = (C : Vert) ∧ Early r A x u) ↔
      (openCluster (r ∩ touch C) x = (C : Vert) ∧ Early (r ∩ touch C) A x u) := by
    constructor
    · rintro ⟨hc,hh⟩
      exact ⟨(local_cluster hc.subset).trans hc,(local_early hc.subset hh.1.1 A).mpr hh⟩
    · rintro ⟨hc,hh⟩
      have ha := closed_of_trace hc.subset
      exact ⟨(local_cluster ha).symm.trans hc,
        (local_early ha (extend Set.inter_subset_left hh.1.1) A).mp hh⟩
  rw [determinedBy_iff]
  intro w r he
  have heq (q : Config) : drop (q \ B) u v ∩ touch C = (q ∩ (touch C \ {s(u,v)})) \ B := by
    ext
    simp only [drop,Set.mem_inter_iff,Set.mem_sdiff]
    tauto
  simp only [closed,Set.mem_ofPred_eq,side,ifftrace (drop (w \ B) u v),
    ifftrace (drop (r \ B) u v),heq,he]

theorem far_local (B : Config) (C : Cluster) (v y : Point) :
    DeterminedBy (far B C v y) (touch C)ᶜ := by
  rw [determinedBy_iff]
  intro w r he
  have heq (q : Config) : off (q \ B) C = (q ∩ (touch C)ᶜ) \ B := by
    ext
    simp [off,and_right_comm]
  change Conn (off (w \ B) C) v y ↔ Conn (off (r \ B) C) v y
  rw [heq,he,← heq]

def law := bondLaw nnSteps
instance (p : unitInterval) : IsProbabilityMeasure (law p) := by unfold law; infer_instance

theorem prob_piece (p : unitInterval) (B : Config) (A : Vert) (x y u v : Point) (C : Cluster)
    (he : s(u,v) ∈ (graph nnSteps).edgeSet) :
    (law p).real (piece B A x y u v C) =
      (p:ℝ) * (law p).real (closed B A x u v C) * (law p).real (far B C v y) := by
  by_cases hu : u ∈ (C : Vert)
  · have ht : s(u,v) ∈ touch C := ⟨u,hu,by simp⟩
    have ho : DeterminedBy {w : Config | s(u,v) ∈ w} {s(u,v)} := by
      rw [determinedBy_iff]
      intro w r h
      simpa using Set.ext_iff.mp h s(u,v)
    have hb : DeterminedBy ({w : Config | s(u,v) ∈ w} ∩ far B C v y)
        ({s(u,v)} ∪ (touch C)ᶜ) := by
      have ho' := ho.mono (Set.subset_union_left (t := (touch C)ᶜ))
      have hf := (far_local B C v y).mono (Set.subset_union_right (s := {s(u,v)}))
      rw [determinedBy_iff] at ho' hf ⊢
      exact fun w r h => and_congr (ho' w r h) (hf w r h)
    have hd : Disjoint (touch C \ {s(u,v)}) ({s(u,v)} ∪ (touch C)ᶜ) := by
      exact Set.disjoint_left.mpr fun _ a b => b.elim a.2 fun e => e a.1
    have hd' : Disjoint ({s(u,v)} : Config) (touch C)ᶜ :=
      Set.disjoint_left.mpr fun _ a b => b ((Set.mem_singleton_iff.mp a).symm ▸ ht)
    unfold law bondLaw piece
    rw [bondPercolation_real_inter_of_disjoint _ _ hd (closed_local B A x u v C) hb
        (closed_meas B A x u v C) ((measurableSet_mem _).inter (far_meas B y v C)),
      bondPercolation_real_inter_of_disjoint _ _ hd' ho (far_local B C v y)
        (measurableSet_mem _) (far_meas B y v C),bondPercolation_cylinder _ _ he]
    ring
  · have hz : closed B A x u v C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ a => hu a.2.1
    simp [piece,hz]

end Cut

end C710.NoBLE.Directed.Spatial
