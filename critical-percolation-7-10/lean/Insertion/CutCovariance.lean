module

public import Insertion.CutMotion

@[expose] public section


/-! N29, line 749. Transport of the stopped event and transition weight under rotations. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

namespace Motion

variable (g : Motion)

def clusters := g.a.toEquiv.finsetCongr
def index := Equiv.prodCongr g.dir (Equiv.prodCongr g.a.toEquiv g.clusters)

structure Nodes (q r : Node) : Prop where
  atSite : r.origin = g.a q.origin
  old : g.VRel q.old r.old
  via : g.VRel q.via r.via
  block : g.Rel q.block r.block

theorem one (x : Point) : g.VRel {x} {g.a x} :=
  fun _ => g.a.injective.eq_iff

theorem cluster (C : Cluster) : g.VRel C (g.clusters C) := by
  intro x
  change g.a.toEquiv x ∈ g.a.toEquiv.finsetCongr C ↔ x ∈ C
  rw [Equiv.finsetCongr_apply]
  exact mem_map' g.a.toEquiv.toEmbedding

theorem root_node : g.Nodes root root :=
  ⟨(map_zero _).symm,fun _ => Iff.rfl,by rw [show root.via = {0} by rfl]; simpa only [map_zero] using g.one 0,
    fun _ _ => Iff.rfl⟩

theorem start_node (i : Dir) : g.Nodes (start i) (start (g.dir i)) := by
  refine ⟨(map_zero _).symm,fun _ => Iff.rfl,?_,?_⟩
  · simp only [start,g.aligned]
    exact g.one _
  intro x y
  simp only [start,Set.mem_singleton_iff,Sym2.eq_iff,g.aligned,g.a.injective.eq_iff,
    map_eq_zero_iff _ g.a.injective]

variable {g} {q r : Node}

theorem Nodes.after (h : g.Nodes q r) (k : Index) :
    g.Nodes (Cut.after q k) (Cut.after r (g.index k)) := by
  refine ⟨g.aligned_next k.1 k.2.1,g.one k.2.1,?_,(g.one k.2.1).incident⟩
  exact fun x => or_congr (g.cluster k.2.2 x) (h.old x)

theorem Nodes.stopped (h : g.Nodes q r) (p : unitInterval) (y : Point) :
    X p r (g.a y) = X p q y := by
  apply g.prob
  intro w
  simp only [stop,Set.mem_ofPred_eq,h.atSite]
  exact ((g.rel w).diff h.block).early h.via _ _

theorem Nodes.transition (h : g.Nodes q r) (p : unitInterval) (k : Index) :
    P p r (g.index k) = P p q k := by
  rcases k with ⟨i,u,C⟩
  unfold P weight
  apply congrArg ((p:ℝ) * ·)
  apply g.prob
  intro w
  change g.relabel w ∈ closed r.block r.via r.origin (g.a u)
    (next (g.dir i) (g.a u)) (g.clusters C) ↔ _
  rw [g.aligned_next,h.atSite]
  let v := next i u
  have he := ((g.rel w).diff h.block).erase u v
  have hc : side (g.relabel w \ r.block) (g.a q.origin) (g.a u) (g.a v) =
      (g.clusters C : Vert) ↔ side (w \ q.block) q.origin u v = (C : Vert) := by
    rw [Set.ext_iff,Set.ext_iff,g.a.surjective.forall]
    exact forall_congr' fun z => iff_congr (he.conn q.origin z) (g.cluster C z)
  exact and_congr (not_congr (h.block u v)) (and_congr (g.cluster C u)
    (and_congr (not_congr (g.cluster C v)) (and_congr hc (he.early h.via q.origin u))))

end Motion

end Cut

end C710.NoBLE.Directed.Spatial
