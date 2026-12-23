module

public import Insertion.StripDistinct

@[expose] public section


/-! C21 and M14–M17 (1159–1173 and 1558–1575). Without a common
visit we can mark a vertex on either arm, and the marks differ.
Keep all deleted bonds on all four disjoint pieces. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness
open scoped Classical

def fork (q : Node) (y a v : Point) := Witness.join (reach q.block q.origin v)
  (Witness.join (Witness.join (reach q.block v a) (reach q.block a y)) (reach q.block v y))

def markedEvent (q : Node) (y a v : Point) : Event :=
  if y ∉ q.via ∧ v ∉ q.via ∧ v ≠ y then occurs (fork q y a v) else ∅

def markedAt (q : Node) (y a : Point) := ⋃ v, markedEvent q y a v

variable {q : Node} {w : Config} {a b v y : Point} {E F G : Finset Bond}

theorem witness_fork (he : (E:Config) ⊆ w \ q.block)
    (hf : (F:Config) ⊆ (w \ q.block) \ E) (hg : (G:Config) ⊆ (w \ q.block) \ E)
    (hd : Disjoint F G) (hc : Conn ↑E q.origin v)
    (hx : (F:Config) ∈ Tails.separated v a a y) (hy : Conn ↑G v y) :
    w ∈ occurs (fork q y a v) := by
  obtain ⟨A,B,hab,hA,hB,hv,hb⟩ := hx
  have hu : (↑(A ∪ B):Config) ⊆ F := by rw [coe_union]; exact Set.union_subset hA hB
  have ht : (↑(A ∪ B ∪ G):Config) ⊆ (w \ q.block) \ E := by
    rw [coe_union]; exact Set.union_subset (hu.trans hf) hg
  exact joined_mem.mpr ⟨E,⟨fun _ h => (he h).2,hc⟩,A ∪ B ∪ G,
    ⟨A ∪ B,⟨A,⟨fun _ h => (hf (hA h)).1.2,hv⟩,B,⟨fun _ h => (hf (hB h)).1.2,hb⟩,hab,rfl⟩,
      G,⟨fun _ h => (hg h).1.2,hy⟩,hd.mono_left (fun _ h => hu h),rfl⟩,
    Finset.disjoint_left.mpr (fun _ u t => (ht t).2 u),
    fun _ h => (he h).1,fun _ h => (ht h).1.1⟩

theorem at_fork (ha : v ∈ q.via) (he : (E:Config) ⊆ w \ q.block)
    (hf : (F:Config) ⊆ (w \ q.block) \ E) (hg : (G:Config) ⊆ (w \ q.block) \ E)
    (hd : Disjoint F G) (hc : Conn ↑E q.origin v)
    (hx : Conn ↑F v y) (hy : Conn ↑G v y) : w ∈ shared q y := by
  have ht : (↑(F ∪ G):Config) ⊆ (w \ q.block) \ E := by
    rw [coe_union]; exact Set.union_subset hf hg
  exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨ha,joined_mem.mpr
    ⟨E,⟨fun _ h => (he h).2,hc⟩,_,two_paths hd hx hy,
      Finset.disjoint_left.mpr (fun _ u t => (ht t).2 u),
      fun _ h => (he h).1,fun _ h => (ht h).1.1⟩⟩⟩

theorem marks (hp : p < pc nnSteps) (q : Node) (y : Point) :
    ∀ᵐ w ∂law p, w ∈ remainder q y →
      ∃ a ∈ q.via, ∃ b ∈ q.via, a ≠ b ∧ w ∈ markedAt q y a ∧ w ∈ markedAt q y b := by
  filter_upwards [ae_finite hp y] with w hw
  rintro ⟨h,hn⟩
  obtain ⟨v,E,F,G,he,hf,hg,hd,hc,hx,hy⟩ :=
    Last.paths_of_early (hw.subset fun _ t => extend Set.sdiff_subset t)
      (show Early (w \ q.block) q.via q.origin y from h)
  obtain ⟨a,ha,hu⟩ := Last.split_arm hx
  obtain ⟨b,hb,ht⟩ := Last.split_arm hy
  have hv : v ∉ q.via := fun hh => hn (at_fork hh he hf hg hd hc hx.1 hy.1)
  have hr : v ≠ y := by
    rintro rfl
    exact (hx.2.resolve_left hv) .rfl
  have hd' : a ≠ b := by
    rintro rfl
    exact hn (shared_hits ha he hf hg hd hc hu ht)
  have hi : y ∉ q.via ∧ v ∉ q.via ∧ v ≠ y := ⟨fun hh => hn (joined_end h hh),hv,hr⟩
  refine ⟨a,ha,b,hb,hd',Set.mem_iUnion.mpr ⟨v,?_⟩,Set.mem_iUnion.mpr ⟨v,?_⟩⟩
  · rw [markedEvent,ite_eq_left hi]
    exact witness_fork he hf hg hd hc hu hy.1
  rw [markedEvent,ite_eq_left hi]
  exact witness_fork he hg hf hd.symm hc ht hx.1
end C710.NoBLE.Directed.Spatial.Cut.Strip
