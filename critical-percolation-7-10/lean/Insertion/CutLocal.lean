module

public import Insertion.CutOrder

@[expose] public section


/-! N29, line 749, FH (3.13)–(3.18). Locality of the event before the cut. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

variable {w r : Config} {x y u v t z : Point} {A : Vert}

theorem early_restrict (hr : r ⊆ w) (hy : Conn r x y)
    (hf : ∀ j, Conn r x j → ∀ B : Config, Conn (w \ B) x j → Conn (r \ B) x j) :
    Early r A x y ↔ Early w A x y := by
  have good (j) (hj : Conn r x j) : Through r A x j ↔ Through w A x j :=
    ⟨fun h => ⟨extend hr hj,h.2.imp_right fun hn b => hn (hf j hj _ b)⟩,
     fun h => ⟨hj,h.2.imp_right fun hn b => hn (extend (show off r A ⊆ off w A from fun _ e => ⟨hr e.1,e.2⟩) b)⟩⟩
  refine and_congr (good y hy) ⟨fun h t z g => h t z ?_,fun h t z g => h t z ?_⟩
  · obtain ⟨he,ht,_⟩ := outside g.left g.right hr g.cuts hy
    have sub : drop r t z ⊆ drop w t z := fun _ a => ⟨hr a.1,a.2⟩
    exact ⟨he,ht,fun b => g.right (extend sub b),fun b => g.cuts (extend sub b),
      (good t (extend Set.sdiff_subset ht)).mpr g.good⟩
  · have sub : drop r t z ⊆ drop w t z := fun _ a => ⟨hr a.1,a.2⟩
    have hz := g.good.1.trans (link g.occ)
    exact ⟨hr g.occ,extend sub g.left,fun b => g.right (hf z hz _ b),
      fun b => g.cuts (hf y hy _ b),(good t g.good.1).mp g.good⟩

theorem early_drop (hu : u ∈ side w x u v) (hv : v ∉ side w x u v) :
    Early (drop w u v) A x u ↔ Early w A x u := by
  apply early_restrict Set.sdiff_subset hu
  intro j hj B h
  change Conn (drop w u v \ B) x j
  rw [show drop w u v \ B = drop (w \ B) u v by ext; simp [drop,and_right_comm]]
  exact (inside hu hv Set.sdiff_subset hj).mpr h

theorem traced (ha : openCluster w x ⊆ A) {B : Config} (h : Conn (w \ B) x y) :
    Conn ((w ∩ touch A) \ B) x y := by
  have sub : (w ∩ touch A) \ B ⊆ w := fun _ b => b.1.1
  refine follow (P := fun i => Conn ((w ∩ touch A) \ B) x i) h .rfl ?_
  intro i j hi e
  exact hi.trans (link ⟨⟨e.1,i,ha (extend sub hi),by simp⟩,e.2⟩)

theorem local_cluster (ha : openCluster w x ⊆ A) :
    openCluster (w ∩ touch A) x = openCluster w x := by
  refine Set.Subset.antisymm (fun _ h => extend Set.inter_subset_left h) ?_
  intro j hj
  have h := traced (B:=∅) ha (show Conn (w \ ∅) x j from by rw [Set.sdiff_empty]; exact hj)
  rw [Set.sdiff_empty] at h
  exact h

theorem closed_of_trace (h : openCluster (w ∩ touch A) x ⊆ A) :
    openCluster w x ⊆ A := by
  intro j hj
  apply h
  refine follow (P := fun i => Conn (w ∩ touch A) x i) hj .rfl ?_
  intro a b ha he
  exact ha.trans (link ⟨he,a,h ha,by simp⟩)

theorem local_early (ha : openCluster w x ⊆ A) (hy : Conn w x y) (D : Vert) :
    Early (w ∩ touch A) D x y ↔ Early w D x y := by
  have hy' : y ∈ openCluster (w ∩ touch A) x := by rw [local_cluster ha]; exact hy
  exact early_restrict Set.inter_subset_left hy' fun _ _ _ b => traced ha b

end Cut

end C710.NoBLE.Directed.Spatial
