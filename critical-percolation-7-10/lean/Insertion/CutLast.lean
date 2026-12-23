module

public import Insertion.CutDisjoint

@[expose] public section


/-! M14–M17 (1159–1183, 1558–1575). Search from the endpoint for the
last pivotal bond. The terminal double connection retains the through
condition, even when its two paths visit different prescribed vertices. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}


namespace Last
variable {x y u v : Point} {w : Config} {A : Vert}

theorem passage (h : Early w A x y) (g : Hit w {y} y x v u) :
    Through w A v y := by
  have hl : u ∈ side w x u v := by
    have H := (outside g.left g.right (Set.Subset.refl _) g.cuts h.1.1.symm).2.2
    rw [show side w x u v = side w x v u by unfold side drop; rw [Sym2.eq_swap]]
    exact (extend (avoid g.left) H).symm
  have hc : y ∉ side w x u v := by
    rw [show side w x u v = side w x v u by unfold side drop; rw [Sym2.eq_swap]]
    exact fun b => g.cuts (Reachable.symm b)
  have hv : v ∉ side w x u v := by
    rw [show side w x u v = side w x v u by unfold side drop; rw [Sym2.eq_swap]]
    exact fun b => g.cuts (Reachable.trans g.left (Reachable.symm b))
  have he : s(u,v) ∈ w := by rw [Sym2.eq_swap]; exact g.occ
  have hn : ¬Through w A x u := fun b => h.2 _ _ ⟨he,hl,hv,hc,b⟩
  have hx : x ∉ A := fun t => hn ⟨extend Set.sdiff_subset hl,.inl t⟩
  have ht : Conn (off w A) x u := by
    by_contra t
    exact hn ⟨extend Set.sdiff_subset hl,.inr t⟩
  refine ⟨(extend Set.sdiff_subset g.left).symm,?_⟩
  by_cases ha : v ∈ A
  · exact .inl ha
  right
  intro b
  have hu := stays ht hx
  apply h.1.2.resolve_left hx
  exact ht.trans ((link (w:=off w A) (x:=u) (y:=v)
    ⟨he,by simp [touch,Sym2.mem_iff,and_or_left,exists_or,hu,ha]⟩).trans b)

/-- The prefix and both terminal paths have disjoint bonds. The prefix
can be empty, and both terminal paths can be empty at a point of A. -/
def paths (A : Vert) (x y : Point) : Event :=
  {w | ∃ (v : Point) (E F G : Finset Bond), (E : Config) ⊆ w ∧
    (F : Config) ⊆ w \ E ∧ (G : Config) ⊆ w \ E ∧ Disjoint F G ∧
    Conn ↑E x v ∧ Through ↑F A v y ∧ Through ↑G A v y}

theorem terminal {r : Config} {E : Finset Bond} (he : (E : Config) ⊆ w)
    (hc : Conn ↑E x v) (hr : r ⊆ w \ E) (ht : Through w A v y)
    (h : Early r {y} y v) : w ∈ paths A x y := by
  obtain ⟨F,G,hd,hf,hg,ha,hb⟩ := Flow.pair h
  have H (s : Config) (hs : s ⊆ r) (a : Conn s y v) : Through s A v y :=
    ⟨a.symm,ht.2.imp_right fun b t => b
      (extend (show off s A ⊆ off w A from fun _ e => ⟨(hr (hs e.1)).1,e.2⟩) t)⟩
  exact ⟨v,E,F,G,he,hf.trans hr,hg.trans hr,hd,hc,H _ hf ha,H _ hg hb⟩

theorem paths_of_early (hf : (openCluster w y).Finite) (h : Early w A x y) :
    w ∈ paths A x y := by
  by_cases hh : ∃ v u, Hit w {y} y x v u
  · obtain ⟨v,u,g⟩ := hh
    obtain ⟨v,u,g,ht⟩ := first hf h.1.1.symm g
    let C := side w y v u
    let r := drop w v u ∩ touch C
    have hr : Early r {y} y v :=
      (local_early (A:=C) (Set.Subset.refl _) g.left _).mpr
        ((early_drop g.left g.right).mpr ht)
    have hv : Conn (w \ r) x v := by
      have hc := (outside g.left g.right (Set.Subset.refl _) g.cuts h.1.1.symm).2.2
      have hs : off w C ⊆ w \ r := fun _ b => ⟨b.1,fun e => b.2 e.2⟩
      have he : s(v,u) ∈ w \ r := ⟨g.occ,fun e => e.1.2 rfl⟩
      exact ((link he).trans (extend hs hc)).symm
    obtain ⟨a⟩ := hv
    obtain ⟨he,ha⟩ := Tails.witness a
    exact terminal (E:=a.edges.toFinset) (fun _ e => (he e).1) ha
      (fun _ e => ⟨e.1.1,fun b => (he b).2 e⟩) (passage h g) hr
  push Not at hh
  exact terminal (E:=∅) (r:=w) (by simp) .rfl (by simp) h.1
    ⟨⟨h.1.1.symm,.inl rfl⟩,hh⟩

end Last

end C710.NoBLE.Directed.Spatial.Cut
