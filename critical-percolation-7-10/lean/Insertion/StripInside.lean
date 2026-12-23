module

public import Insertion.StripBridge

@[expose] public section


/-! M14 (1558–1569). Separate the part of the root history with
cut source zero and final vertex in the very first cluster. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

def inside (p : unitInterval) (i : Dir) (y : Point) :=
  ∑' C : Cluster, if y ∈ C then zeroCut p (rev i) C * X p (after root (rev i,0,C)) y else 0

theorem inside_nn (p : unitInterval) (i : Dir) : 0 ≤ inside p i := by
  intro y
  apply tsum_nonneg
  intro C
  split
  · exact mul_nonneg (weight_nonneg _ _ _ _ _) measureReal_nonneg
  exact le_rfl

theorem first_removed {i : Dir} {C : Cluster} {w : Config}
    (hw : w ∈ closed ∅ {0} 0 0 (next (rev i) 0) C) {y : Point} (hy : y ∈ C) :
    w ∈ removed 0 (edge i) y := by
  obtain ⟨_,_,hv,hc,_⟩ := hw
  simp only [next,opposite,sub_neg_eq_add,zero_add,Set.sdiff_empty] at hc hv
  have hr : Conn (drop w 0 (edge i)) 0 y := by
    change y ∈ side w 0 0 (edge i)
    rw [hc]; exact hy
  have hn (x : Point) (h : x ∈ C) : edge i ≠ x := fun he => hv (he.symm ▸ h)
  refine follow (P:=fun x => x ∈ C ∧ Conn (off w {edge i}) 0 x) hr
    ⟨by change (0:Point) ∈ (C:Vert); rw [← hc]; exact mem_openCluster_self _ _,.rfl⟩ ?_ |>.2
  rintro x z ⟨hx,h⟩ he
  have hz : z ∈ C := by
    have hh : x ∈ side w 0 0 (edge i) := by rw [hc]; exact hx
    change z ∈ (C:Vert)
    rw [← hc]
    exact Reachable.trans hh (link he)
  exact ⟨hz,h.trans (link ⟨he.1,by simp [touch_one,Sym2.mem_iff,hn _ hx,hn _ hz]⟩)⟩

theorem inside_le (p : unitInterval) (i : Dir) (y : Point) :
    inside p i y ≤ bridge p i y := by
  let f (C : Cluster) := if y ∈ C then closed ∅ {0} 0 0 (next (rev i) 0) C else ∅
  have hs (C) : f C ⊆ closed ∅ {0} 0 0 (next (rev i) 0) C := by
    unfold f; split; exact Set.Subset.rfl; exact Set.empty_subset _
  have hd : Pairwise (fun C D => Disjoint (f C) (f D)) := fun C D h =>
    (closed_disjoint _ _ _ _ _ h).mono (hs _) (hs _)
  have hm (C) : MeasurableSet (f C) := by
    unfold f; split; exact closed_meas _ _ _ _ _ _; exact MeasurableSet.empty
  have hu : (⋃ C, f C) ⊆ removed 0 (edge i) y := by
    intro w hw
    obtain ⟨C,h⟩ := Set.mem_iUnion.mp hw
    unfold f at h
    split at h
    · exact first_removed h (by assumption)
    contradiction
  have ht := (disjoint_sum p hm hd).mul_left ((p:ℝ)*right p i y)
  have hv (C) : X p (after root (rev i,0,C)) y ≤ right p i y := by
    rw [Plaquette.via]
    exact measureReal_mono fun _ h => h.1.1
  apply le_trans _ (show (p:ℝ)*right p i y * (law p).real (⋃ C, f C) ≤ bridge p i y from
    mul_le_mul_of_nonneg_left (measureReal_mono hu) (mul_nonneg p.property.1 measureReal_nonneg))
  rw [← ht.tsum_eq]
  have h (C : Cluster) :
      (if y ∈ C then zeroCut p (rev i) C * X p (after root (rev i,0,C)) y else 0) ≤
        (p:ℝ)*right p i y * (law p).real (f C) := by
    unfold f
    split
    · exact (mul_le_mul_of_nonneg_left (hv C)
        (show 0 ≤ zeroCut p (rev i) C from weight_nonneg _ _ _ _ _)).trans_eq
        (by unfold zeroCut Cut.weight; ring)
    simp
  exact (ht.summable.of_nonneg_of_le (fun C => by
    split
    · exact mul_nonneg (weight_nonneg _ _ _ _ _) measureReal_nonneg
    exact le_rfl) h).tsum_le_tsum h ht.summable
end C710.NoBLE.Directed.Spatial.Cut.Strip
