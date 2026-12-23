module

public import Insertion.SpatialExpansion

@[expose] public section


/-! N29, line 749, FH §3. A path crossing a single open boundary bond. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

abbrev Config := Configuration 10
abbrev Vert := Set Point
abbrev Bond := Sym2 Point
abbrev Conn (w : Config) (x y : Point) := (openGraph w).Reachable x y

def touch (A : Vert) : Config := {e | ∃ t ∈ A, t ∈ e}
def off (w : Config) (A : Vert) := w \ touch A
def drop (w : Config) (u v : Point) := w \ {s(u,v)}
def side (w : Config) (x u v : Point) := openCluster (drop w u v) x

variable {w r : Config} {x y z u v : Point} {A : Vert}

theorem extend (h : r ⊆ w) (a : Conn r x y) : Conn w x y :=
  isUpperSet_openConn x y h a

theorem link (h : s(x,y) ∈ w) : Conn w x y := by
  by_cases he : x = y
  · subst y
    exact .rfl
  exact Adj.reachable ((openGraph_adj w x y).mpr ⟨h,he⟩)

theorem follow {P : Point → Prop} (a : Conn w x y) (start : P x)
    (step : ∀ i j, P i → s(i,j) ∈ w → P j) : P y := by
  obtain ⟨walk⟩ := a.symm
  clear a
  induction walk with
  | nil => exact start
  | @cons i j _ hij _ ih => exact step j i (ih start) ((openGraph_adj w j i).mp hij.symm).1

theorem off_step (h : s(x,y) ∈ off w A) : x ∉ A ∧ y ∉ A :=
  ⟨fun a => h.2 ⟨x,a,by simp⟩, fun a => h.2 ⟨y,a,by simp⟩⟩

theorem stays (h : Conn (off w A) x y) (hx : x ∉ A) : y ∉ A :=
  follow (P := fun j => j ∉ A) h hx fun _ _ _ e => (off_step e).2

theorem split (hu : u ∈ side w x u v) (hv : v ∉ side w x u v)
    (hr : r ⊆ w) (a : Conn r x y) :
    Conn (drop r u v) x y ∨
    (y ∉ side w x u v ∧ s(u,v) ∈ r ∧ Conn (drop r u v) x u ∧
      Conn (off r (side w x u v)) v y) := by
  have sub : drop r u v ⊆ drop w u v := fun _ h => ⟨hr h.1,h.2⟩
  refine follow (P := fun j => Conn (drop r u v) x j ∨
    (j ∉ side w x u v ∧ s(u,v) ∈ r ∧ Conn (drop r u v) x u ∧
      Conn (off r (side w x u v)) v j)) a (.inl .rfl) ?_
  intro i j h e
  by_cases he : s(i,j) = s(u,v)
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr ⟨hv,e,h.resolve_right (fun b => b.1 hu),.rfl⟩
    · exact .inl (h.resolve_left (fun b => hv (extend sub b))).2.2.1
  have hstep : s(i,j) ∈ drop r u v := ⟨e,he⟩
  rcases h with h|⟨hi,he',hx,h⟩
  · exact .inl (h.trans (link hstep))
  have hj : j ∉ side w x u v := fun b =>
    hi (Reachable.trans b (extend sub (link hstep)).symm)
  refine .inr ⟨hj,he',hx,h.trans (link ⟨e,?_⟩)⟩
  rintro ⟨t,ht,ht'⟩
  rcases Sym2.mem_iff.mp ht' with rfl|rfl
  · exact hi ht
  · exact hj ht

theorem inside (hu : u ∈ side w x u v) (hv : v ∉ side w x u v)
    (hr : r ⊆ w) (hy : y ∈ side w x u v) : Conn (drop r u v) x y ↔ Conn r x y :=
  ⟨extend Set.sdiff_subset, fun a => (split hu hv hr a).resolve_right (fun b => b.1 hy)⟩

theorem outside (hu : u ∈ side w x u v) (hv : v ∉ side w x u v)
    (hr : r ⊆ w) (hy : y ∉ side w x u v) (a : Conn r x y) :
    s(u,v) ∈ r ∧ Conn (drop r u v) x u ∧ Conn (off r (side w x u v)) v y :=
  ((split hu hv hr a).resolve_left (fun h => hy
    (extend (show drop r u v ⊆ drop w u v from fun _ g => ⟨hr g.1,g.2⟩) h))).2

end Cut

end C710.NoBLE.Directed.Spatial
