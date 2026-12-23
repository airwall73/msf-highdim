module

public import Insertion.CutArms

@[expose] public section


/-! C01–C04 and M13–M17. Finite bond witnesses, lines 1159–1172,
1556–1575. At an exposed bond only one of two disjoint witnesses
can use it. No restriction is imposed on the vertices they share. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}


namespace Witness
abbrev Family := Set (Finset Bond)
variable {S : Config} {e : Bond} {F G : Family}

def seen (S : Config) (F : Family) : Event :=
  {w | ∃ a ∈ F, (a : Config) ⊆ w ∩ S}

def join (F G : Family) : Family :=
  {k | ∃ a ∈ F, ∃ b ∈ G, Disjoint a b ∧ k = a ∪ b}

def use (e : Bond) (F : Family) : Family := {a | a ∈ F ∨ insert e a ∈ F}

theorem local_seen (S : Config) (F : Family) : DeterminedBy (seen S F) S := by
  rw [determinedBy_iff]
  intro w r h
  simp only [seen,Set.mem_ofPred_eq,h]

theorem mono (S : Config) (h : F ⊆ G) : seen S F ⊆ seen S G := by
  rintro w ⟨a,ha,hb⟩
  exact ⟨a,h ha,hb⟩

theorem join_mono {F' G' : Family} (hf : F ⊆ F') (hg : G ⊆ G') : join F G ⊆ join F' G' := by
  rintro k ⟨a,ha,b,hb,hc,hd⟩
  exact ⟨a,hf ha,b,hg hb,hc,hd⟩

theorem old (e : Bond) (F : Family) : F ⊆ use e F := fun _ => Or.inl

theorem open_branch (e : Bond) (F G : Family) :
    use e (join F G) ⊆ join (use e F) G ∪ join F (use e G) ∪
      {a | e ∈ a} := by
  rintro k (h|⟨a,ha,b,hb,hd,he⟩)
  · exact .inl (.inl (join_mono (old e F) (Set.Subset.refl G) h))
  by_cases hk : e ∈ k
  · exact .inr hk
  left
  have ht : k = a.erase e ∪ b.erase e := by
    rw [← Finset.erase_union_distrib,← he,erase_insert hk]
  have hx : e ∈ a ∨ e ∈ b := mem_union.mp (he ▸ mem_insert_self e k : e ∈ a ∪ b)
  rcases hx with h|h
  · have hn := Finset.disjoint_left.mp hd h
    rw [erase_eq_of_notMem hn] at ht
    exact .inl ⟨_,Or.inr ((insert_erase h).symm ▸ ha : insert e (a.erase e) ∈ F),
      b,hb,hd.mono_left (erase_subset _ _),ht⟩
  have hn := Finset.disjoint_right.mp hd h
  rw [erase_eq_of_notMem hn] at ht
  exact .inr ⟨a,ha,_,Or.inr ((insert_erase h).symm ▸ hb : insert e (b.erase e) ∈ G),
    hd.mono_right (erase_subset _ _),ht⟩

theorem open_sub (h : e ∉ S) (F G : Family) :
    seen S (use e (join F G)) ⊆ seen S (join (use e F) G) ∪ seen S (join F (use e G)) := by
  rintro w ⟨a,ha,hb⟩
  rcases open_branch _ _ _ ha with (h'|h')|h'
  · exact .inl ⟨a,h',hb⟩
  · exact .inr ⟨a,h',hb⟩
  exact (h (hb h').2).elim

def cylinder (e : Bond) : Event := {w | e ∈ w}

theorem expose (S : Config) (e : Bond) (F : Family) :
    seen (insert e S) F = seen S F ∪ (cylinder e ∩ seen S (use e F)) := by
  ext w
  constructor
  · rintro ⟨a,ha,hb⟩
    by_cases h : e ∈ a
    · right
      refine ⟨(hb h).1,a.erase e,Or.inr ?_,?_⟩
      · rwa [insert_erase h]
      intro t ht
      obtain ⟨hn,hm⟩ := mem_erase.mp ht
      exact ⟨(hb hm).1,(Set.mem_insert_iff.mp (hb hm).2).resolve_left hn⟩
    exact .inl ⟨a,ha,fun t ht => ⟨(hb ht).1,(Set.mem_insert_iff.mp (hb ht).2).resolve_left
      (fun eq => h (eq ▸ ht))⟩⟩
  have hs : w ∩ S ⊆ w ∩ insert e S :=
    Set.inter_subset_inter_right _ (Set.subset_insert _ _)
  rintro (⟨a,ha,hb⟩|⟨he,a,ha,hb⟩)
  · exact ⟨a,ha,hb.trans hs⟩
  rcases ha with h|h
  · exact ⟨a,h,hb.trans hs⟩
  refine ⟨insert e a,h,?_⟩
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · exact ⟨he,Set.mem_insert _ _⟩
  exact hs (hb ht)

end Witness

end C710.NoBLE.Directed.Spatial.Cut
