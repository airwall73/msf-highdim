module

public import Insertion.CutOrder

@[expose] public section


/-! M13, line 1556. A two-path version of the edge form of Menger's
theorem. The ambient graph may be infinite. Every flow used here has
finite support, so all cut sums are finite. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Flow
open Orbit Finset SimpleGraph
open Classical

abbrev Arc := Point × Point
abbrev Arcs := Finset Arc

def bond (t : Arc) := s(t.1,t.2)
def flag (S : Vert) (x : Point) : ℤ := if x ∈ S then 1 else 0
def changeAt (S : Vert) (t : Arc) := flag S t.1 - flag S t.2
def flux (F : Arcs) (S : Vert) := ∑ t ∈ F, changeAt S t

def Oriented (F : Arcs) := ∀ t ∈ F, t.swap ∉ F

structure Route (R : Arc → Prop) (x y : Point) (F : Arcs) : Prop where
  allowed : ∀ t ∈ F, R t
  simple : Oriented F
  net : ∀ S, flux F S = flag S x - flag S y

variable {R : Arc → Prop} {x y z : Point} {A B : Arcs}

theorem empty (R : Arc → Prop) (x : Point) : Route R x x ∅ :=
  ⟨by simp,by simp [Oriented],by simp [flux]⟩

theorem Route.extend (h : Route R x y A) (e : R (y,z))
    (hn : ∀ t ∈ A, z ∉ bond t) (hne : y ≠ z) : Route R x z (insert (y,z) A) := by
  have ha : (y,z) ∉ A := fun h => hn _ h (by simp [bond])
  refine ⟨fun t ht => (mem_insert.mp ht).elim (fun he => he.symm ▸ e) (h.allowed t),?_,?_⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · simp only [Prod.swap_prod_mk,mem_insert,Prod.mk.injEq]
      exact fun h => h.elim (fun g => hne g.2) (fun g => hn _ g (by simp [bond]))
    refine fun a => (mem_insert.mp a).elim ?_ (h.simple _ ht)
    intro he
    apply hn t ht
    have hh := congrArg Prod.snd he
    simp only [Prod.snd_swap] at hh
    simp [bond,hh]
  intro S
  rw [flux,sum_insert ha,← flux,h.net]
  simp only [changeAt]
  ring

/-- The reachable side of a directed cut. -/
inductive Visit (R : Arc → Prop) (x : Point) : Point → Prop where
  | arrive {y : Point} (F : Arcs) (walk : Route R x y F)
      (earlier : ∀ t ∈ F, ∀ z ∈ bond t, z ≠ y → Visit R x z) : Visit R x y

def region (R : Arc → Prop) (x : Point) : Vert := {y | Visit R x y}

theorem self_mem (R : Arc → Prop) (x : Point) : x ∈ region R x :=
  Visit.arrive ∅ (empty R x) (by simp)

theorem step (hy : y ∈ region R x) (e : R (y,z)) : z ∈ region R x := by
  by_cases he : y = z
  · exact he ▸ hy
  obtain ⟨F,hF,hs⟩ := (show Visit R x y from hy)
  have H (t) (ht : t ∈ F) (v) (hv : v ∈ bond t) : Visit R x v := by
    by_cases h : v = y
    · exact h.symm ▸ hy
    exact hs t ht v hv h
  by_cases hn : ∃ t ∈ F, z ∈ bond t
  · obtain ⟨t,ht,hz⟩ := hn
    exact H t ht _ hz
  push Not at hn
  apply Visit.arrive _ (hF.extend e hn he)
  intro t ht v hv hne
  rcases mem_insert.mp ht with rfl|ht
  · rcases Sym2.mem_iff.mp hv with rfl|rfl
    · exact hy
    exact (hne rfl).elim
  exact H t ht v hv

theorem route_of_crossing (h : ∀ S : Vert, x ∈ S → y ∉ S →
    ∃ a b, a ∈ S ∧ b ∉ S ∧ R (a,b)) : ∃ F, Route R x y F := by
  have hy : y ∈ region R x := by
    by_contra hn
    obtain ⟨a,b,ha,hb,e⟩ := h _ (self_mem R x) hn
    exact hb (step ha e)
  obtain ⟨F,hF,_⟩ := (show Visit R x y from hy)
  exact ⟨F,hF⟩

end C710.NoBLE.Directed.Spatial.Cut.Flow
