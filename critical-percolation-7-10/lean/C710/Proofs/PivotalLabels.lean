module

public import C710.Proofs.Deletion
public import C710.Proofs.Slabs

@[expose] public section


/-! A two-level pivotal comparison without differentiating an infinite-volume sum. -/
noncomputable section
namespace C710.Pivotal

open MeasureTheory ProbabilityTheory Percolation Coupling Tails
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p q : unitInterval} {a b x y : Site d}
  {ω ω' : Configuration d}

theorem measured (a b x y : Site d) : MeasurableSet (separated a b x y) := by
  have hm (A : Finset (Sym2 (Site d))) :
      MeasurableSet {ω : Configuration d | (A : Set _) ⊆ ω} := by
    have he : {ω : Configuration d | (A : Set _) ⊆ ω} =
        ⋂ e ∈ (A : Set _), {ω | e ∈ ω} := by ext; simp [Set.subset_def]
    rw [he]
    exact MeasurableSet.biInter A.countable_toSet fun _ _ => measurableSet_mem _
  rw [separated]
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro A
  apply MeasurableSet.iUnion
  intro B
  simp only [Set.ofPred_and]
  by_cases hd : Disjoint A B <;> by_cases ha : (A : Set _) ∈ connection a b <;>
    by_cases hb : (B : Set _) ∈ connection x y <;> simp [hd,ha,hb,hm A,hm B]
theorem prepend (h : s(a,b) ∈ ω) (hne : a ≠ b) (ht : ω ∈ connection b y) :
    ω ∈ connection a y :=
  ((openGraph_adj _ _ _).mpr ⟨h,hne⟩).reachable.trans ht

/-- NB1, lines 822–826. On a trail connecting only at the upper level,
select a new bond. The two disjoint witnesses avoid the selected bond. -/
theorem split (w : (openGraph ω).Walk a x) (ht : w.IsTrail) (hn : ω' ∉ connection a x) :
    ∃ y z, s(y,z) ∈ w.edges ∧ s(y,z) ∉ ω' ∧
      ((w.edges.toFinset : Set _) \ {s(y,z)}) ∈ separated a y z x := by
  classical
  induction w with
  | nil => exact (hn SimpleGraph.Reachable.rfl).elim
  | @cons a b x h w ih =>
    obtain ⟨ht,he⟩ := (SimpleGraph.Walk.isTrail_cons _ _).mp ht
    have hab := ((openGraph_adj _ _ _).mp h).2
    by_cases hu : s(a,b) ∈ ω'
    · obtain ⟨y,z,hy,hz,A,B,hd,ha,hb,hA,hB⟩ :=
        ih ht (fun hc => hn (prepend hu hab hc))
      refine ⟨y,z,by simp [hy],hz,insert s(a,b) A,B,Finset.disjoint_left.mpr ?_,?_,?_,?_,hB⟩
      · intro e he' he''
        rcases Finset.mem_insert.mp he' with rfl | he'
        · exact he (List.mem_toFinset.mp (hb he'').1)
        exact Finset.disjoint_left.mp hd he' he''
      · intro e hem
        rcases Finset.mem_insert.mp hem with rfl | hem
        · exact ⟨by simp,fun heq => hz ((show s(a,b) = s(y,z) from heq) ▸ hu)⟩
        exact ⟨by simp [List.mem_toFinset.mp (ha hem).1],(ha hem).2⟩
      · intro e hem
        exact ⟨by simp [List.mem_toFinset.mp (hb hem).1],(hb hem).2⟩
      · apply prepend (by simp) hab
        exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (by
          intro e hem; exact Finset.mem_insert_of_mem hem)) hA
    refine ⟨a,b,by simp,hu,∅,w.edges.toFinset,by simp,by simp,?_,
      SimpleGraph.Reachable.rfl,(witness w).2⟩
    intro e hem
    have hh := List.mem_toFinset.mp hem
    refine ⟨by simp [hh],fun heq => he ?_⟩
    exact (show e = s(a,b) from heq) ▸ hh

end C710.Pivotal
