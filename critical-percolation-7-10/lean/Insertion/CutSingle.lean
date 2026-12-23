module

public import Insertion.CutWeight

@[expose] public section


/-! N29, lines 543 and 749. Extract a prescribed pivot at the origin, FH (3.46)–(3.49). -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

variable {p : unitInterval} {w : Config} {y v : Point}

abbrev zeroCut (p : unitInterval) (i : Dir) (C : Cluster) :=
  weight ∅ {0} 0 p (i,0,C)

theorem early_self (w : Config) : Early w {0} 0 0 :=
  ⟨⟨.rfl,Or.inl rfl⟩, fun _ _ h => h.cuts (mem_openCluster_self _ _)⟩

theorem connected_drop (hv : v ∈ side w 0 0 v) (h : Conn w 0 y) : y ∈ side w 0 0 v := by
  refine follow (P := fun j => j ∈ side w 0 0 v) h (mem_openCluster_self _ _) ?_
  intro i j hi e
  by_cases he : s(i,j) = s(0,v)
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hv
    · exact mem_openCluster_self _ _
  · exact Reachable.trans hi (link (w:=drop w 0 v) ⟨e,he⟩)

theorem single_iff (y v : Point) (hf : (openCluster w 0).Finite) :
    (∃ C, w ∈ piece ∅ {0} 0 y 0 v C) ↔ Conn w 0 y ∧ ¬Conn (drop w 0 v) 0 y := by
  simp only [mem_piece,Set.sdiff_empty]
  constructor
  · rintro ⟨C,a,h,_⟩
    exact ⟨a,h.cuts⟩
  · rintro ⟨a,hn⟩
    have hv : v ∉ side w 0 0 v := fun b => hn (connected_drop b a)
    have hx : 0 ∈ side w 0 0 v := mem_openCluster_self _ _
    have he := (outside hx hv (Set.Subset.refl _) hn a).1
    have hc : (side w 0 0 v).Finite := hf.subset fun _ b => extend Set.sdiff_subset b
    exact ⟨hc.toFinset,a,⟨he,hx,hv,hn,(early_self w).1⟩,early_self w,hc.coe_toFinset.symm⟩

def noBond (v y : Point) : Event := {w | Conn (drop w 0 v) 0 y}

theorem single_sum (hp : p < pc nnSteps) (i : Dir) (y : Point) :
    HasSum (fun C => zeroCut p i C * (law p).real (far ∅ C (next i 0) y))
      (tau nnSteps p y - (law p).real (noBond (next i 0) y)) := by
  let v := next i 0
  let f := piece ∅ {0} 0 y 0 v
  have hd : Pairwise fun C D => Disjoint (f C) (f D) :=
    fun _ _ h => (closed_disjoint ∅ {0} 0 0 v h).mono Set.inter_subset_left Set.inter_subset_left
  have hs := disjoint_sum p (f:=f) (piece_meas ∅ {0} 0 y 0 v) hd
  have he : (⋃ C, f C) =ᵐ[law p] connection 0 y \ noBond v y := by
    filter_upwards [ae_finite hp 0] with w hw
    exact propext (Set.mem_iUnion.trans (single_iff y v hw))
  have hm : MeasurableSet (noBond v y) :=
    ((conn_meas 0 y).comp (mask_meas {s(0,v)})).setOf
  have hb : noBond v y ⊆ connection 0 y := fun _ h => extend Set.sdiff_subset h
  rw [measureReal_congr he,measureReal_sdiff hb hm] at hs
  refine hs.congr_fun fun C => ?_
  exact (prob_piece p ∅ {0} 0 y 0 v C (neighbor i 0)).symm

theorem raw_mass (hp : p < pc nnSteps) (i : Dir) :
    HasSum (zeroCut p i) ((p:ℝ) * (1 - (law p).real (noBond (next i 0) (next i 0)))) := by
  let v := next i 0
  have he : (⋃ C, closed ∅ {0} 0 0 v C) =ᵐ[law p] (noBond v v)ᶜ := by
    filter_upwards [ae_finite hp 0] with w hf
    apply propext
    change w ∈ (⋃ C, closed ∅ {0} 0 0 v C) ↔ v ∉ side w 0 0 v
    simp only [Set.mem_iUnion,closed,Set.mem_ofPred_eq,Set.sdiff_empty]
    constructor
    · rintro ⟨C,_,_,hv,hc,_⟩
      rw [hc]; exact hv
    · intro h
      have hc : (side w 0 0 v).Finite := hf.subset fun _ b => extend Set.sdiff_subset b
      exact ⟨hc.toFinset,by simp,by rw [hc.coe_toFinset]; exact mem_openCluster_self _ _,
        by rw [hc.coe_toFinset]; exact h,hc.coe_toFinset.symm,early_self _⟩
  have hm : MeasurableSet (noBond v v) :=
    ((conn_meas 0 v).comp (mask_meas {s(0,v)})).setOf
  rw [← probReal_univ (μ:=law p),← measureReal_compl hm,← measureReal_congr he]
  exact mass_sum ∅ {0} 0 0 p i

end Cut

end C710.NoBLE.Directed.Spatial
