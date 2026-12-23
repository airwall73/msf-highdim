module

public import Insertion.CutNode

@[expose] public section


/-! N29, lines 749 and 1577–1584. Lattice symmetries act on both directions and deleted bond configurations. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

structure Motion where
  a : Point ≃+ Point
  preserves : ∀ z, a z ∈ nnSteps ↔ z ∈ nnSteps

namespace Motion
variable (g : Motion)

theorem edge_range {z : Point} (h : z ∈ nnSteps) : ∃ i, edge i = z := by
  rw [nnSteps,← Returns.step_image] at h
  obtain ⟨⟨j,b⟩,_,hj⟩ := h
  exact ⟨(!b,j),by cases b <;> simpa [edge,Returns.step] using hj⟩

theorem image (i : Dir) : ∃ j, edge j = g.a (edge i) :=
  edge_range ((g.preserves _).mpr (edge_mem i))

def dir : Dir ≃ Dir := Equiv.ofBijective (fun i => (g.image i).choose) (by
  constructor
  · intro i j h
    apply edge_inj
    apply g.a.injective
    exact (g.image i).choose_spec.symm.trans ((congrArg edge h).trans (g.image j).choose_spec)
  · intro i
    obtain ⟨j,hj⟩ := edge_range ((g.preserves (g.a.symm (edge i))).mp
      (by rw [g.a.apply_symm_apply]; exact edge_mem i))
    refine ⟨j,edge_inj ?_⟩
    exact (g.image j).choose_spec.trans (by rw [hj,g.a.apply_symm_apply]))

theorem aligned (i : Dir) : edge (g.dir i) = g.a (edge i) := (g.image i).choose_spec

theorem reverse (i : Dir) : g.dir (rev i) = rev (g.dir i) := by
  apply edge_inj
  rw [g.aligned,opposite,opposite,g.aligned,map_neg]

theorem aligned_next (i : Dir) (u : Point) :
    next (g.dir i) (g.a u) = g.a (next i u) := by rw [next,g.aligned,next,map_sub]

def lattice : graph nnSteps ≃g graph nnSteps where
  toEquiv := g.a.toEquiv
  map_rel_iff' := by
    intro i j
    rw [graph_adj nn.nonzero nn.symmetric,graph_adj nn.nonzero nn.symmetric]
    change g.a j - g.a i ∈ nnSteps ↔ _
    rw [← map_sub,g.preserves]

def VRel (A D : Vert) := ∀ i, g.a i ∈ D ↔ i ∈ A
def Rel (w r : Config) := ∀ u v, s(g.a u,g.a v) ∈ r ↔ s(u,v) ∈ w

def relabel := BondConfig.relabel (sym2Equiv g.a.toEquiv)

theorem prob (p : unitInterval) (E F : Event) (h : ∀ w, g.relabel w ∈ F ↔ w ∈ E) :
    (law p).real F = (law p).real E := by
  have he : g.relabel ⁻¹' F = E := Set.ext h
  rw [← he]
  exact (bondPercolation_real_preimage_relabel_iso g.lattice p F).symm

theorem rel (w : Config) : g.Rel w (g.relabel w) := by
  intro u v
  change s(g.a.toEquiv u,g.a.toEquiv v) ∈ BondConfig.relabel (sym2Equiv g.a.toEquiv) w ↔ _
  rw [BondConfig.mem_relabel_iff,sym2Equiv_symm,sym2Equiv_mk,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply]

variable {g} {w r B D : Config} {A T : Vert}

theorem Rel.conn (h : g.Rel w r) (x y : Point) :
    Conn r (g.a x) (g.a y) ↔ Conn w x y := by
  let a : openGraph w ≃g openGraph r :=
    { toEquiv := g.a.toEquiv
      map_rel_iff' := by
        intro u v
        rw [openGraph_adj,openGraph_adj]
        exact and_congr (h u v) g.a.injective.ne_iff }
  exact SimpleGraph.Iso.reachable_iff (φ:=a)

theorem Rel.diff (h : g.Rel w r) (b : g.Rel B D) : g.Rel (w \ B) (r \ D) :=
  fun u v => and_congr (h u v) (not_congr (b u v))

theorem Rel.erase (h : g.Rel w r) (u v : Point) :
    g.Rel (drop w u v) (drop r (g.a u) (g.a v)) := by
  apply h.diff
  intro i j
  simp only [Set.mem_singleton_iff,Sym2.eq_iff,g.a.injective.eq_iff]

theorem VRel.incident (h : g.VRel A T) : g.Rel (touch A) (touch T) := by
  intro i j
  have he (x y : Point) (S : Vert) : s(x,y) ∈ touch S ↔ x ∈ S ∨ y ∈ S := by
    simp [touch,Sym2.mem_iff,and_or_left,exists_or]
  rw [he,he,h i,h j]

theorem Rel.through (h : g.Rel w r) (ht : g.VRel A T) (x y : Point) :
    Through r T (g.a x) (g.a y) ↔ Through w A x y :=
  and_congr (h.conn x y) (or_congr (ht x) (not_congr ((h.diff ht.incident).conn x y)))

theorem Rel.hit (h : g.Rel w r) (ht : g.VRel A T) (x y u v : Point) :
    Hit r T (g.a x) (g.a y) (g.a u) (g.a v) ↔ Hit w A x y u v := by
  have e := (h.erase u v).conn x
  exact ⟨fun b => ⟨(h u v).mp b.occ,(e u).mp b.left,mt (e v).mpr b.right,
    mt (e y).mpr b.cuts,(h.through ht x u).mp b.good⟩,
    fun b => ⟨(h u v).mpr b.occ,(e u).mpr b.left,mt (e v).mp b.right,
      mt (e y).mp b.cuts,(h.through ht x u).mpr b.good⟩⟩

theorem Rel.early (h : g.Rel w r) (ht : g.VRel A T) (x y : Point) :
    Early r T (g.a x) (g.a y) ↔ Early w A x y := by
  refine and_congr (h.through ht x y) ⟨fun a u v b => a _ _ ((h.hit ht x y u v).mpr b),?_⟩
  intro a u v
  obtain ⟨i,rfl⟩ := g.a.surjective u
  obtain ⟨j,rfl⟩ := g.a.surjective v
  exact mt (h.hit ht x y i j).mp (a i j)

end Motion

end Cut

end C710.NoBLE.Directed.Spatial
