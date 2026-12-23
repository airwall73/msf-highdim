module

public import Insertion.CutNode

@[expose] public section


/-! N29, line 749, FH (3.46)–(3.57). Root and deleted-edge initial conditions. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

variable {p : unitInterval}

theorem g_root (p : unitInterval) (y : Point) : G p root y = tau nnSteps p y := by
  have he : traverse ∅ {0} 0 y = connection 0 y := by
    ext w
    simp only [traverse,Through,Set.mem_ofPred_eq,Set.sdiff_empty,Set.mem_singleton_iff,
      true_or,and_true]
    rfl
  change (law p).real (traverse ∅ {0} 0 y) = _
  rw [he]
  rfl

theorem x_zero (p : unitInterval) : X p root 0 = 1 := by
  have he : stop ∅ {0} 0 0 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    exact early_self _
  change (law p).real (stop ∅ {0} 0 0) = _
  rw [he,probReal_univ]

theorem g_start (p : unitInterval) (i : Dir) (y : Point) :
    G p (start i) y = (law p).real (noBond (edge i) y) - restricted p i y := by
  have hz : 0 ∉ ({edge i} : Vert) := fun h => nn.nonzero
    ((Set.mem_singleton_iff.mp h).symm ▸ edge_mem i)
  have he (w : Config) : off (drop w 0 (edge i)) {edge i} = off w {edge i} := by
    ext e
    simp only [off,drop,Set.mem_sdiff,Set.mem_singleton_iff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rintro rfl; exact h.2 ⟨_,rfl,by simp⟩⟩,h.2⟩⟩
  have hs : traverse (start i).block (start i).via (start i).origin y =
      noBond (edge i) y \ removed 0 (edge i) y := by
    ext w
    change (Conn (drop w 0 (edge i)) 0 y ∧ (0 ∈ ({edge i} : Vert) ∨
      ¬Conn (off (drop w 0 (edge i)) {edge i}) 0 y)) ↔ _
    rw [he,or_iff_right hz]
    rfl
  have hsub : removed 0 (edge i) y ⊆ noBond (edge i) y := by
    intro w hw
    change Conn (off w {edge i}) 0 y at hw
    rw [← he] at hw
    exact extend Set.sdiff_subset hw
  have hm : MeasurableSet (removed 0 (edge i) y) :=
    ((conn_meas 0 y).comp (mask_meas _)).setOf
  rw [G,hs,measureReal_sdiff hsub hm,removed_zero]

theorem g_le (p : unitInterval) (q : Node) (y : Point) :
    G p q y ≤ (law p).real (connection q.origin y) :=
  measureReal_mono fun _ h => extend Set.sdiff_subset h.1

theorem g_tail (hp : p < pc nnSteps) (q : Node) (y : Point) (k : Index) :
    G p (after q k) y ≤ tail hp y k := by
  unfold tail
  rw [← removed_next hp]
  exact measureReal_mono fun _ h => h.1

theorem tail_le (hp : p < pc nnSteps) (y : Point) (k : Index) : tail hp y k ≤ 1 := by
  unfold tail
  rw [← removed_next hp]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem extra_sum (hp : p < pc nnSteps) (i : Dir) (y : Point) :
    HasSum (fun C => zeroCut p (rev i) C * G p (after root (rev i,0,C)) y)
      ((freeTerm hp i).fn y + G p (start i) y - tau nnSteps p y) := by
  have hn : next (rev i) 0 = edge i := by simp [next]
  have h := ((zero_sum hp (rev i)).mul_right (tail hp y (rev i,0,∅))).sub
    (single_sum hp (rev i) y)
  have he : (freeTerm hp i).fn y = restricted p i y + mu p * tail hp y (rev i,0,∅) := by
    change restricted p i (y - edge i - edge (rev i)) + _ = _
    rw [opposite,sub_neg_eq_add,sub_add_cancel]
    simp [K.scale,tail]
  rw [he,g_start,← hn]
  rw [show (restricted p i y + mu p * tail hp y (rev i,0,∅)) +
        ((law p).real (noBond (next (rev i) 0) y) - restricted p i y) - tau nnSteps p y =
      mu p * tail hp y (rev i,0,∅) - (tau nnSteps p y -
        (law p).real (noBond (next (rev i) 0) y)) by ring]
  refine h.congr_fun fun C => ?_
  change _ = _ * _ - _ * (law p).real (far root.block C (next (rev i) 0) y)
  by_cases h0 : zeroCut p (rev i) C = 0
  · simp [h0]
  have hf := tail_eq hp root y (rev i,0,C) h0
  change (law p).real (far root.block C (next (rev i) 0) y) =
    tail hp y (rev i,0,∅) - G p (after root (rev i,0,C)) y at hf
  rw [hf]
  ring

end Cut

end C710.NoBLE.Directed.Spatial
