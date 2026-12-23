module

public import Insertion.CutTranslate
public import Insertion.CutMu

@[expose] public section


/-! N29, line 749, FH (3.19)–(3.25). Keep the previous deleted vertex in the next through set. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

structure Node where
  origin : Point
  block : Config
  old : Vert
  via : Vert
  includes : touch old ⊆ block
  extra : block ⊆ touch old ∪ touch {origin}

def root : Node := ⟨0,∅,∅,{0},by simp [touch],Set.empty_subset _⟩

def start (i : Dir) : Node := ⟨0,{s(0,edge i)},∅,{edge i},by simp [touch],
  Set.singleton_subset_iff.mpr (.inr ⟨0,rfl,by simp⟩)⟩

def after (q : Node) (k : Index) : Node where
  origin := next k.1 k.2.1
  block := touch {k.2.1}
  old := {k.2.1}
  via := (k.2.2 : Vert) ∪ q.old
  includes := Set.Subset.refl _
  extra := Set.subset_union_left

def G (p : unitInterval) (q : Node) (y : Point) :=
  (law p).real (traverse q.block q.via q.origin y)

def X (p : unitInterval) (q : Node) (y : Point) :=
  (law p).real (stop q.block q.via q.origin y)

def P (p : unitInterval) (q : Node) := weight q.block q.via q.origin p

theorem off_ident {q : Node} {u : Point} {C : Cluster}
    (hx : q.origin ∈ (C : Vert)) (hu : u ∈ (C : Vert)) (w : Config) :
    off (w \ q.block) C = off (off w {u}) ((C : Vert) ∪ q.old) := by
  have hsub : q.block ⊆ touch ((C : Vert) ∪ q.old) := by
    intro e h
    rcases q.extra h with ⟨j,hj,b⟩|h'
    · exact ⟨j,.inr hj,b⟩
    · exact ⟨q.origin,.inl hx,(touch_one _ _).mp h'⟩
  ext e
  simp only [off, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨hw,hb⟩,hn⟩
    refine ⟨⟨hw,fun h => hn ⟨u,hu,(touch_one _ _).mp h⟩⟩,?_⟩
    rintro ⟨j,hj,h⟩
    exact hj.elim (fun b => hn ⟨j,b,h⟩) (fun b => hb (q.includes ⟨j,b,h⟩))
  · rintro ⟨⟨hw,_⟩,hn⟩
    exact ⟨⟨hw,fun h => hn (hsub h)⟩,fun ⟨j,hj,h⟩ => hn ⟨j,.inl hj,h⟩⟩

variable {p : unitInterval}

def tail (hp : p < pc nnSteps) (y : Point) (k : Index) :=
  (shifted hp k.1).fn (y-k.2.1)

theorem tail_eq (hp : p < pc nnSteps) (q : Node) (y : Point) (k : Index)
    (hn : P p q k ≠ 0) :
    (law p).real (far q.block k.2.2 (next k.1 k.2.1) y) =
      tail hp y k - G p (after q k) y := by
  rcases k with ⟨i,u,C⟩
  let v := next i u
  have hn' : (closed q.block q.via q.origin u v C).Nonempty := by
    by_contra h
    have h' := Set.not_nonempty_iff_eq_empty.mp h
    apply hn
    change (p:ℝ) * (law p).real (closed q.block q.via q.origin u v C) = _
    rw [h',measureReal_empty,mul_zero]
  obtain ⟨w,hb,hu,hv,hc,_⟩ := hn'
  have hx : q.origin ∈ (C : Vert) := by rw [← hc]; exact mem_openCluster_self _ _
  have hv' : v ∉ (C : Vert) ∪ q.old := fun h =>
    h.elim hv (fun b => hb (q.includes ⟨v,b,by simp⟩))
  have he : traverse (touch {u}) ((C : Vert) ∪ q.old) v y =
      removed v u y \ far q.block C v y := by
    ext r
    change (Conn (off r {u}) v y ∧ (v ∈ (C : Vert) ∪ q.old ∨
      ¬Conn (off (off r {u}) ((C : Vert) ∪ q.old)) v y)) ↔
      (Conn (off r {u}) v y ∧ ¬Conn (off (r \ q.block) C) v y)
    rw [off_ident hx hu,or_iff_right hv']
  have hsub : far q.block C v y ⊆ removed v u y := by
    intro r hr
    change Conn (off (r \ q.block) C) v y at hr
    rw [off_ident hx hu] at hr
    exact extend Set.sdiff_subset hr
  change (law p).real (far q.block C v y) = (shifted hp i).fn (y-u) -
    (law p).real (traverse (touch {u}) ((C : Vert) ∪ q.old) v y)
  rw [he,measureReal_sdiff hsub (far_meas _ _ _ _),removed_next hp i u y]
  ring

theorem one_step (hp : p < pc nnSteps) (q : Node) (y : Point) :
    HasSum (fun k => P p q k * (tail hp y k - G p (after q k) y))
      (G p q y - X p q y) := by
  refine (factor q.block q.via q.origin y hp).congr_fun fun k => ?_
  by_cases h : P p q k = 0
  · rw [h,zero_mul]
    exact (mul_eq_zero_of_left h _).symm
  rw [tail_eq hp q y k h]
  rfl

end Cut

end C710.NoBLE.Directed.Spatial
