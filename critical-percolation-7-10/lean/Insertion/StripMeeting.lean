module

public import Insertion.StripInside
public import Insertion.StripWindow

@[expose] public section


/-! M14–M17, lines 1159–1173 and 1558–1575. Split the two terminal
paths at their visits to the through set. A common visit can be
charged to a connection followed by an independent double event. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

def reach (B : Config) (x a : Point) : Witness.Family :=
  {D | (D:Config) ⊆ Bᶜ ∧ Conn ↑D x a}
def twin (a y : Point) : Witness.Family :=
  {D | Early ↑D {a} a y}
def meeting (q : Node) (a y : Point) := Witness.join (reach q.block q.origin a) (twin a y)

def shared (q : Node) (y : Point) : Event := ⋃ a ∈ q.via, occurs (meeting q a y)
def remainder (q : Node) (y : Point) : Event := stop q.block q.via q.origin y \ shared q y

theorem common_price (hp : (p:ℝ) ≤ 1/2) (q : Node) (a y : Point) :
    (law p).real (occurs (meeting q a y)) ≤
      (law p).real {w | Conn (w \ q.block) q.origin a} * X p root (y-a) := by
  rw [← Gate.recenter]
  apply (bk hp _ _).trans
  refine mul_le_mul (measureReal_mono ?_) (measureReal_mono ?_) measureReal_nonneg measureReal_nonneg
  · rintro w ⟨D,⟨hd,h⟩,ht⟩
    exact extend (fun _ hh => ⟨(ht hh).1,hd hh⟩) h
  rintro w ⟨D,h,ht⟩
  exact Gate.monotone h (fun _ hh => (ht hh).1)


theorem joined_end {q : Node} {y : Point} {w : Config}
    (h : w ∈ stop q.block q.via q.origin y) (hy : y ∈ q.via) : w ∈ shared q y := by
  obtain ⟨a⟩ := h.1.1
  obtain ⟨hh,hc⟩ := Tails.witness a
  refine Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨hy,joined_mem.mpr
    ⟨_,⟨fun _ h => (hh h).2,hc⟩,∅,?_,by simp,fun _ h => (hh h).1,by simp⟩⟩⟩
  exact ⟨⟨.rfl,.inl rfl⟩,fun _ _ h => h.cuts (mem_openCluster_self _ _)⟩

theorem two_paths {a y : Point} {B D : Finset Bond}
    (hd : Disjoint B D) (hb : Conn ↑B a y) (ht : Conn ↑D a y) :
    B ∪ D ∈ twin a y := by
  have h₁ : (B:Config) ⊆ ↑(B ∪ D) := fun _ h => mem_union_left _ h
  have h₂ : (D:Config) ⊆ ↑(B ∪ D) := fun _ h => mem_union_right _ h
  refine ⟨⟨extend h₁ hb,.inl rfl⟩,fun u v g => ?_⟩
  apply g.cuts
  by_cases he : s(u,v) ∈ B
  · exact extend (r:=(D:Config)) (fun e h => ⟨h₂ h,fun eq =>
      Finset.disjoint_left.mp hd he (Set.mem_singleton_iff.mp eq ▸ h)⟩) ht
  exact extend (r:=(B:Config)) (fun e h => ⟨h₁ h,fun eq =>
    he (Set.mem_singleton_iff.mp eq ▸ h)⟩) hb

theorem shared_hits {q : Node} {w : Config} {a v y : Point} {E F G : Finset Bond}
    (ha : a ∈ q.via) (he : (E:Config) ⊆ w \ q.block)
    (hf : (F:Config) ⊆ (w \ q.block) \ E) (hg : (G:Config) ⊆ (w \ q.block) \ E)
    (hd : Disjoint F G) (hc : Conn ↑E q.origin v)
    (hx : (F:Config) ∈ Tails.separated v a a y)
    (hy : (G:Config) ∈ Tails.separated v a a y) : w ∈ shared q y := by
  obtain ⟨A,B,hab,hA,hB,hv,hb⟩ := hx
  obtain ⟨_,D,_,_,hD,_,ht⟩ := hy
  have haa : (A:Config) ⊆ w \ q.block := fun _ hh => (hf (hA hh)).1
  have heA : (↑(E ∪ A):Config) ⊆ w \ q.block := by
    rw [coe_union]; exact Set.union_subset he haa
  have hi : Disjoint (E ∪ A) (B ∪ D) := by
    rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
    exact ⟨⟨Finset.disjoint_left.mpr fun _ u t => (hf (hB t)).2 u,
      Finset.disjoint_left.mpr fun _ u t => (hg (hD t)).2 u⟩,
      hab,Finset.disjoint_left.mpr fun _ u t => Finset.disjoint_left.mp hd (hA u) (hD t)⟩
  have hbd : Disjoint B D := Finset.disjoint_left.mpr fun _ u t =>
    Finset.disjoint_left.mp hd (hB u) (hD t)
  refine Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,joined_mem.mpr ⟨E ∪ A,
    ⟨fun _ h => (heA h).2,?_⟩,_,two_paths hbd hb ht,hi,fun _ h => (heA h).1,?_⟩⟩⟩
  · exact (extend (fun _ h => mem_union_left _ h) hc).trans
      (extend (fun _ h => mem_union_right _ h) hv)
  exact fun _ h => (mem_union.mp h).elim (fun t => (hf (hB t)).1.1) fun t => (hg (hD t)).1.1
end C710.NoBLE.Directed.Spatial.Cut.Strip
