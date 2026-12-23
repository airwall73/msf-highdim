module

public import Insertion.CutCount

@[expose] public section


/-! N29, line 749. Partition the through event and price each summand, FH (3.16)–(3.21). -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

variable (B : Config) (A : Vert) (x y : Point)

def part (k : Index) : Event := piece B A x y k.2.1 (next k.1 k.2.1) k.2.2

theorem parts_disjoint : Pairwise fun i j => Disjoint (part B A x y i) (part B A x y j) := by
  rintro ⟨i,u,C⟩ ⟨j,t,D⟩ h
  apply Set.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨a,g,gu,hu⟩ := (mem_piece (A:=A) (B:=B) (x:=x) (y:=y) (u:=u) (v:=next i u) (C:=C)).mp hw
  obtain ⟨_,f,ft,ht⟩ := (mem_piece (A:=A) (B:=B) (x:=x) (y:=y) (u:=t) (v:=next j t) (C:=D)).mp hw'
  obtain ⟨rfl,he⟩ := g.unique a f gu ft
  have hij := edge_inj (sub_right_inj.mp he)
  subst j
  have hCD := Finset.coe_injective (hu.symm.trans ht)
  exact h (by rw [hCD])

def traverse : Event := {w | Through (w \ B) A x y}
def stop : Event := {w | Early (w \ B) A x y}

theorem stop_sub : stop B A x y ⊆ traverse B A x y := fun _ h => h.1

theorem partition {p : unitInterval} (hp : p < pc nnSteps) :
    (⋃ k, part B A x y k) =ᵐ[law p] traverse B A x y \ stop B A x y := by
  filter_upwards [ae_finite hp x,ae_edges p] with w hf he
  apply propext
  change w ∈ (⋃ k, part B A x y k) ↔ Through (w \ B) A x y ∧ ¬Early (w \ B) A x y
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨a,g,_⟩ := mem_piece.mp (show w ∈ piece B A x y _ _ _ from h)
    exact ⟨g.through a,fun b => b.2 _ _ g⟩
  · rintro ⟨a,h⟩
    obtain ⟨u,v,g⟩ : ∃ u v, Hit (w \ B) A x y u v := by
      by_contra! H
      exact h ⟨a,H⟩
    have hf' : (openCluster (w \ B) x).Finite := hf.subset fun _ b => extend Set.sdiff_subset b
    obtain ⟨t,z,f,ht⟩ := first hf' a.1 g
    obtain ⟨i,rfl⟩ := choose_dir (he f.occ.1)
    have hc : (side (w \ B) x t (next i t)).Finite := hf'.subset fun _ b => extend Set.sdiff_subset b
    refine ⟨(i,t,hc.toFinset),?_⟩
    exact mem_piece.mpr ⟨a.1,f,ht,hc.coe_toFinset.symm⟩

def weight (p : unitInterval) (k : Index) : ℝ :=
  (p:ℝ) * (law p).real (closed B A x k.2.1 (next k.1 k.2.1) k.2.2)

theorem factor {p : unitInterval} (hp : p < pc nnSteps) :
    HasSum (fun k : Index => weight B A x p k *
      (law p).real (far B k.2.2 (next k.1 k.2.1) y))
      ((law p).real (traverse B A x y) - (law p).real (stop B A x y)) := by
  have hm (k) : MeasurableSet (part B A x y k) := piece_meas _ _ _ _ _ _ _
  have h := disjoint_sum p hm (parts_disjoint B A x y)
  have hs : MeasurableSet (stop B A x y) := ((early_meas A x y).comp (mask_meas B)).setOf
  rw [measureReal_congr (partition B A x y hp),measureReal_sdiff (stop_sub B A x y) hs] at h
  apply h.congr_fun
  intro k
  exact (prob_piece p B A x y _ _ k.2.2 (neighbor k.1 k.2.1)).symm

end Cut

end C710.NoBLE.Directed.Spatial
