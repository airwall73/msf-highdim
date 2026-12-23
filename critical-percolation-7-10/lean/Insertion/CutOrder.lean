module

public import Insertion.CutPath

@[expose] public section


/-! N29, line 749. Order the occupied pivots by inclusion of their source clusters. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

variable {w r : Config} {x y u v t z : Point} {A : Vert}

def Through (w : Config) (A : Vert) (x y : Point) : Prop :=
  Conn w x y ∧ (x ∈ A ∨ ¬Conn (off w A) x y)

structure Hit (w : Config) (A : Vert) (x y u v : Point) : Prop where
  occ : s(u,v) ∈ w
  left : u ∈ side w x u v
  right : v ∉ side w x u v
  cuts : y ∉ side w x u v
  good : Through w A x u

def Early (w : Config) (A : Vert) (x y : Point) :=
  Through w A x y ∧ ∀ t z, ¬Hit w A x y t z

theorem Hit.through (h : Hit w A x y u v) (a : Conn w x y) : Through w A x y := by
  refine ⟨a, h.good.2.imp_right fun hn b => hn ?_⟩
  exact extend Set.sdiff_subset (outside h.left h.right Set.sdiff_subset h.cuts b).2.1

theorem avoid (h : u ∈ A) : off w A ⊆ drop w u v :=
  fun _ a => ⟨a.1,fun he => a.2 ⟨u,h,by rw [Set.mem_singleton_iff.mp he]; simp⟩⟩

theorem backwards (a : Conn w x y) (h : Hit w A x y u v) (g : Hit w A x u t z) :
    t ∈ side w x u v ∧ z ∈ side w x u v ∧ Hit w A x y t z := by
  obtain ⟨he,ht,_⟩ := outside g.left g.right (show drop w u v ⊆ w from Set.sdiff_subset)
    g.cuts h.left
  have ht' : t ∈ side w x u v := extend Set.sdiff_subset ht
  have hz' : z ∈ side w x u v := Reachable.trans ht' (link he)
  refine ⟨ht',hz',{g with cuts := fun hy => g.cuts ?_}⟩
  have hv : Conn (drop w t z) v y := extend (avoid ht')
    (outside h.left h.right (Set.Subset.refl w) h.cuts a).2.2
  exact Reachable.trans hy (hv.symm.trans (link (x:=u) (y:=v) (w:=drop w t z) ⟨h.occ,Ne.symm he.2⟩).symm)

theorem Hit.smaller (_a : Conn w x y) (h : Hit w A x y u v) (g : Hit w A x u t z) :
    side w x t z ⊂ side w x u v := by
  refine ⟨fun j hj => ?_, fun H => g.cuts (H h.left)⟩
  by_contra hj'
  have hh := outside h.left h.right (show drop w t z ⊆ w from Set.sdiff_subset) hj' hj
  exact g.cuts (extend Set.sdiff_subset hh.2.1)

theorem Hit.unique (a : Conn w x y) (h : Hit w A x y u v) (g : Hit w A x y t z)
    (hu : Early w A x u) (ht : Early w A x t) : u = t ∧ v = z := by
  have hu' : u ∈ side w x t z := by
    by_contra b
    exact hu.2 t z {g with cuts := b}
  have ht' : t ∈ side w x u v := by
    by_contra b
    exact ht.2 u v {h with cuts := b}
  have eq : s(u,v) = s(t,z) := by
    by_contra hne
    have hv : Conn (drop w t z) v y := extend (avoid ht')
      (outside h.left h.right (Set.Subset.refl w) h.cuts a).2.2
    exact g.cuts (Reachable.trans hu' ((link (x:=u) (y:=v) (w:=drop w t z) ⟨h.occ,hne⟩).trans hv))
  rcases Sym2.eq_iff.mp eq with h|⟨rfl,rfl⟩
  · exact h
  · exact (h.right ht').elim

theorem first {u v : Point} (hf : (openCluster w x).Finite) (a : Conn w x y)
    (h : Hit w A x y u v) : ∃ t z, Hit w A x y t z ∧ Early w A x t := by
  classical
  by_cases he : Early w A x u
  · exact ⟨u,v,h,he⟩
  obtain ⟨t,z,g⟩ : ∃ t z, Hit w A x u t z := by
    by_contra! H
    exact he ⟨h.good,H⟩
  exact first (u:=t) (v:=z) hf a (backwards a h g).2.2
termination_by (side w x u v).ncard
decreasing_by
  exact Set.ncard_lt_ncard (h.smaller a g) (hf.subset fun _ h' => extend Set.sdiff_subset h')

end Cut

end C710.NoBLE.Directed.Spatial
