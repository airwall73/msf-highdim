module

public import Insertion.CutCenter

@[expose] public section


/-! M13–M14, line 1556. Separate the initial directed stopped event
at the single vertex that every connection must pass through. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Gate

variable {a x y u v : Point} {w r : Config}

def near (w : Config) (a : Point) := openCluster (off w {a}) 0

theorem away (ha : a ≠ 0) : a ∉ near w a := fun h =>
  stays h (by simpa using ha.symm) (Set.mem_singleton _)

theorem boundary (ha : a ≠ 0) (hi : x ∈ near w a) (he : s(x,y) ∈ w) (hy : y ∉ near w a) : y = a := by
  by_contra hn
  have hx : x ≠ a := by
    rintro rfl
    exact away ha hi
  exact hy (Reachable.trans hi (link ⟨he,by simp [touch_one,Sym2.mem_iff,Ne.symm hx,Ne.symm hn]⟩))

theorem suffix (ha : a ≠ 0) (h : Conn r 0 y) (hr : r ⊆ w) (hy : y ∉ near w a) :
    Conn (off r (near w a)) a y := by
  refine follow (P:=fun j => j ∈ near w a ∨ Conn (off r (near w a)) a j) h
    (.inl (mem_openCluster_self _ _)) ?_ |>.resolve_left hy
  intro i j hi e
  by_cases hj : j ∈ near w a
  · exact .inl hj
  right
  rcases hi with hi|hi
  · rw [boundary ha hi (hr e) hj]
  have hn := stays hi (away ha)
  exact hi.trans (link ⟨e,by simp [touch,Sym2.mem_iff,and_or_left,exists_or,hn,hj]⟩)

theorem approach (ha : a ≠ 0) (h : Conn (drop w 0 a) 0 y) (hy : y ∉ near w a) :
    Conn (drop w 0 a ∩ touch (near w a)) 0 a := by
  let C := near w a
  have hh (i) (hi : i ∈ C) : Conn (drop w 0 a ∩ touch C) 0 i := by
    have ht : i ∈ openCluster (off w {a} ∩ touch C) 0 := by
      rw [local_cluster (show openCluster (off w {a}) 0 ⊆ C from Set.Subset.rfl)]
      exact hi
    exact extend (fun _ e => ⟨⟨e.1.1,by
      rintro he
      exact e.1.2 ((Set.mem_singleton_iff.mp he).symm ▸ (show s(0,a) ∈ touch {a} by simp [touch_one]))⟩,
        e.2⟩) ht
  apply Or.resolve_left _ hy
  refine follow (P:=fun j => j ∈ C ∨ Conn (drop w 0 a ∩ touch C) 0 a)
    h (.inl (mem_openCluster_self _ _)) ?_
  rintro i j (hi|hi) e
  · by_cases hj : j ∈ C
    · exact .inl hj
    have he := boundary ha hi e.1 hj
    subst j
    exact .inr ((hh i hi).trans (link ⟨e,i,hi,by simp⟩))
  exact .inr hi

theorem monotone (g : Early r {a} a y) (hr : r ⊆ w) : Early w {a} a y := by
  refine ⟨⟨extend hr g.1.1,.inl rfl⟩,fun u v b => ?_⟩
  obtain ⟨he,ht,_⟩ := outside b.left b.right hr b.cuts g.1.1
  have sub : drop r u v ⊆ drop w u v := fun _ e => ⟨hr e.1,e.2⟩
  exact g.2 u v ⟨he,ht,fun h => b.right (extend sub h),fun h => b.cuts (extend sub h),
    extend Set.sdiff_subset ht,.inl rfl⟩

theorem separate (ha : a ≠ 0) (h : Early (drop w 0 a) {a} 0 y) :
    Conn (drop w 0 a ∩ touch (near w a)) 0 a ∧ Early (off w (near w a)) {a} a y := by
  let C := near w a
  have hy : y ∉ C := by
    intro he
    apply h.1.2.resolve_left (by simpa using ha.symm)
    refine extend (fun _ e => ⟨⟨e.1,?_⟩,e.2⟩) he
    intro ht
    apply e.2
    rw [Set.mem_singleton_iff.mp ht,touch_one]
    simp
  have hz := approach ha h.1.1 hy
  refine ⟨hz,⟨extend (fun _ e => ⟨e.1.1,e.2⟩) (suffix ha h.1.1 Set.sdiff_subset hy),
    .inl rfl⟩,fun u v b => ?_⟩
  have h₀ : 0 ∈ C := mem_openCluster_self _ _
  have hsub : off w C ⊆ drop w 0 a := by
    intro e he
    refine ⟨he.1,fun hh => he.2 ?_⟩
    rw [Set.mem_singleton_iff.mp hh]
    exact ⟨0,h₀,by simp⟩
  have hl : Conn (drop (drop w 0 a) u v) 0 a :=
    extend (fun _ e => ⟨e.1,fun he => b.occ.2 (Set.mem_singleton_iff.mp he ▸ e.2)⟩) hz
  have ht : Conn (drop (drop w 0 a) u v) 0 u :=
    hl.trans (extend (fun _ e => ⟨hsub e.1,e.2⟩) b.left)
  have hf (j) (hn : j ∉ C) (hc : Conn (drop (drop w 0 a) u v) 0 j) :
      Conn (drop (off w C) u v) a j :=
    extend (fun _ e => ⟨⟨e.1.1.1,e.2⟩,e.1.2⟩)
      (suffix ha hc (Set.Subset.trans Set.sdiff_subset Set.sdiff_subset) hn)
  exact h.2 u v ⟨hsub b.occ,ht,fun g => b.right (hf _ (off_step b.occ).2 g),
    fun g => b.cuts (hf _ hy g),extend Set.sdiff_subset ht,.inr
      (fun g => (off_step b.occ).1 (extend (fun _ e => ⟨e.1.1,e.2⟩) g))⟩

end Gate

end C710.NoBLE.Directed.Spatial.Cut
