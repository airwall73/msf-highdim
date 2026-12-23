module

public import Insertion.OverlapLaw

@[expose] public section


/-! M13–M16 (1556–1569). Ordered unit squares, their distinct endpoints
and the elementary two-path lower estimate at lace order zero. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Plaquette

def cross (a : Dir) : Finset Dir := univ.filter fun b => a.2 ≠ b.2
def corner (a b : Dir) := edge a + edge b
def ringSet (a b : Dir) : Finset Bond :=
  {s(0,edge b), s(edge b,corner a b), s(corner a b,edge a)}
def cycle (a b : Dir) := insert s(0,edge a) (ringSet a b)
def sites (a b : Dir) : Finset Point := {0,edge a,edge b,corner a b}

variable {a b c d : Dir}

theorem card_cross (a : Dir) : (cross a).card = 18 := by
  have he : cross a = (univ.erase a).erase (rev a) := by
    ext ⟨b,j⟩
    rcases a with ⟨u,i⟩
    cases u <;> cases b <;> simp [cross,rev,ne_comm]
  have hn : rev a ≠ a := by rcases a with ⟨b,i⟩; cases b <;> simp [rev]
  rw [he,card_erase_of_mem (mem_erase.mpr ⟨hn,mem_univ _⟩),card_erase_of_mem (mem_univ _)]
  rfl

theorem ne_zero (a : Dir) : edge a ≠ 0 := fun he => nn.nonzero (he ▸ edge_mem a)
theorem coord (a : Dir) : edge a a.2 ≠ 0 := by simp [edge]; split <;> decide
theorem away (h : a.2 ≠ b.2) : edge a b.2 = 0 := Pi.single_eq_of_ne h.symm _
theorem axes (h : b ∈ cross a) : a.2 ≠ b.2 := (mem_filter.mp h).2
theorem swap (h : b ∈ cross a) : a ∈ cross b := mem_filter.mpr ⟨mem_univ _,(axes h).symm⟩
theorem diff (h : b ∈ cross a) : edge a ≠ edge b :=
  fun e => axes h (congrArg Prod.snd (edge_inj e))
theorem on_axis (h : b ∈ cross a) : corner a b a.2 = edge a a.2 := by
  simp only [corner,Pi.add_apply,away (axes h).symm,add_zero]

theorem corner_ne (h : b ∈ cross a) : corner a b ≠ 0 := by
  intro he
  exact coord a ((on_axis h).symm.trans (congrFun he _))

theorem corner_edge (h : b ∈ cross a) (c : Dir) : corner a b ≠ edge c := by
  intro he
  have ha : c.2 = a.2 := by
    by_contra hn
    exact coord a ((on_axis h).symm.trans ((congrFun he _).trans (away hn)))
  rw [corner,add_comm] at he
  exact coord b ((on_axis (swap h)).symm.trans ((congrFun he _).trans (away (ha ▸ axes h))))

theorem corner_eq (h : b ∈ cross a) (k : d ∈ cross c) (he : corner a b = corner c d) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  have main (i l : Dir) (hl : l ∈ cross i) (hai : i.2 = a.2)
      (hh : corner a b = corner i l) : a = i ∧ b = l := by
    have e : edge a = edge i := by
      ext u
      by_cases hu : u = a.2
      · rw [hu,← on_axis h,hh,← hai,on_axis hl]
      simp [edge,hu,hai]
    exact ⟨edge_inj e,edge_inj (add_left_cancel (e ▸ (show edge a + edge b = edge i + edge l from hh)))⟩
  by_cases ha : c.2 = a.2
  · exact .inl (main c d k ha he)
  have hb : d.2 = a.2 := by
    by_contra hn
    have hh := congrFun he a.2
    rw [on_axis h,corner,Pi.add_apply,away ha,away hn,zero_add] at hh
    exact coord a hh
  exact .inr (main d c (swap k) hb (he.trans (add_comm _ _)))

theorem near (a : Dir) (x : Point) : s(x,x+edge a) ∈ (graph nnSteps).edgeSet := by
  simpa [next] using neighbor (rev a) x

theorem valid (a b : Dir) : (cycle a b : Config) ⊆ (graph nnSteps).edgeSet := by
  intro e he
  simp only [mem_coe,cycle,ringSet,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · simpa using near a 0
  · simpa using near b 0
  · simpa [corner,add_comm] using near a (edge b)
  rw [Sym2.eq_swap]
  exact near b (edge a)

theorem vertices (a b : Dir) : ∀ e ∈ cycle a b, ∀ x ∈ e, x ∈ sites a b := by
  intro e he x hx
  simp only [cycle,ringSet,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl <;> rcases Sym2.mem_iff.mp hx with rfl|rfl <;> simp [sites]

theorem fresh (h : b ∈ cross a) : s(0,edge a) ∉ ringSet a b := by
  simp [ringSet,diff h,ne_zero,(ne_zero _).symm,(corner_ne h).symm]

theorem three (h : b ∈ cross a) : (ringSet a b).card = 3 := by
  simp [ringSet,card_insert_of_notMem,(diff h).symm,
    (ne_zero _).symm,corner_edge h,(corner_edge h _).symm,(corner_ne h).symm]

theorem four (h : b ∈ cross a) : (cycle a b).card = 4 := by
  rw [cycle,card_insert_of_notMem (fresh h),three h]

theorem distinct (h : b ∈ cross a) (k : c ∈ cross a) (hne : b ≠ c) :
    Disjoint (ringSet a b) (ringSet a c) := by
  have hd : edge b ≠ edge c := edge_inj.ne hne
  have he : corner a b ≠ corner a c := fun e => hd (add_left_cancel e)
  apply Finset.disjoint_left.mpr
  intro e h₁ h₂
  simp only [ringSet,mem_insert,mem_singleton] at h₁ h₂
  rcases h₁ with rfl|rfl|rfl <;> rcases h₂ with H|H|H <;>
    simp [hd,he,ne_zero,(ne_zero _).symm,corner_ne h,(corner_ne k).symm,
      corner_edge h,(corner_edge k _).symm,diff k,(diff h).symm] at H

theorem seven (h : b ∈ cross a) (k : c ∈ cross a) (hn : b ≠ c) :
    (cycle a b ∪ cycle a c).card = 7 := by
  rw [cycle,cycle,insert_union,union_insert,insert_idem,card_insert_of_notMem,
    card_union_of_disjoint (distinct h k hn),three h,three k]
  simp [fresh h,fresh k]

theorem resilient {w : Config} {y : Point} (hc : Conn w 0 y)
    (ha : ∀ u v, Conn (drop w u v) 0 y) : Early w {0} 0 y :=
  ⟨⟨hc,.inl rfl⟩,fun u v g => g.cuts (ha u v)⟩

theorem early_edge (h : b ∈ cross a) {w : Config} (hw : w ∈ opened (cycle a b)) :
    Early w {0} 0 (edge a) := by
  have he : s(0,edge a) ∈ w := hw (mem_insert_self _ _)
  apply resilient (link he)
  intro u v
  by_cases hu : s(0,edge a) = s(u,v)
  · have H {x y : Point} (e : s(x,y) ∈ ringSet a b) : Conn (drop w u v) x y :=
      link ⟨hw (mem_insert_of_mem e),fun f => fresh h ((hu.trans (Set.mem_singleton_iff.mp f).symm) ▸ e)⟩
    exact (H (x:=0) (y:=edge b) (by simp [ringSet])).trans
      ((H (y:=corner a b) (by simp [ringSet])).trans (H (by simp [ringSet])))
  exact link ⟨he,hu⟩

theorem early_corner (h : b ∈ cross a) {w : Config} (hw : w ∈ opened (cycle a b)) :
    Early w {0} 0 (corner a b) := by
  have h₁ : s(0,edge a) ∈ w := hw (mem_insert_self _ _)
  have h₂ : s(corner a b,edge a) ∈ w := hw (by simp [cycle,ringSet])
  apply resilient ((link h₁).trans (link h₂).symm)
  intro u v
  by_cases he : s(u,v) = s(0,edge a) ∨ s(u,v) = s(corner a b,edge a)
  · have ne (x y : Point) (h₁ : x ≠ edge a) (h₂ : y ≠ edge a) : s(x,y) ≠ s(u,v) := by
      rcases he with e|e <;> rw [e] <;> simp [h₁,h₂]
    exact (link (w:=drop w u v) (x:=0) (y:=edge b) ⟨hw (by simp [cycle,ringSet]),
      ne _ _ (ne_zero _).symm (diff h).symm⟩).trans (link ⟨hw (by simp [cycle,ringSet]),
        ne _ _ (diff h).symm (corner_edge h _)⟩)
  exact (link (w:=drop w u v) (x:=0) (y:=edge a) ⟨h₁,fun e => he (.inl (Set.mem_singleton_iff.mp e).symm)⟩).trans
    (link (w:=drop w u v) ⟨h₂,fun e => he (.inr (Set.mem_singleton_iff.mp e).symm)⟩).symm

end Plaquette

end C710.NoBLE.Directed.Spatial.Cut
