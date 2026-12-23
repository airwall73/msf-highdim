module

public import Insertion.StripRoll
public import Insertion.StripShortcut

@[expose] public section


/-! M14–M16 (1558–1569). The initial cut at zero, with endpoint
in the cut cluster. The two factors come from different configurations.
The left connection avoids the new vertex, the right avoids zero. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

def left (p : unitInterval) (i : Dir) (x : Point) := (law p).real (removed 0 (edge i) x)
def right (p : unitInterval) (i : Dir) (x : Point) := (law p).real (removed (edge i) 0 x)
def bridge (p : unitInterval) (i : Dir) (x : Point) := (p:ℝ)*right p i x * left p i x

theorem bridge_nn (p : unitInterval) (i : Dir) : 0 ≤ bridge p i := fun _ =>
  mul_nonneg (mul_nonneg p.property.1 measureReal_nonneg) measureReal_nonneg

theorem at_zero (p : unitInterval) (i : Dir) : bridge p i 0 = 0 := by
  have he : removed (edge i) 0 0 = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h =>
      stays h (by simpa using Plaquette.ne_zero i) (Set.mem_singleton _)
  simp [bridge,right,he]

theorem at_edge (p : unitInterval) (i : Dir) : bridge p i (edge i) = 0 := by
  have he : removed 0 (edge i) (edge i) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h =>
      stays h (by simpa using (Plaquette.ne_zero i).symm) (Set.mem_singleton _)
  simp [bridge,left,he]

theorem at_reverse (p : unitInterval) (i : Dir) (x : Point) :
    bridge p (rev i) (x-edge i) = bridge p i x := by
  have he := translation p (edge i) (edge (rev i)) x
  rw [opposite,add_neg_cancel] at he
  have ht := translation p (edge (rev i)) (edge i) (x-edge i)
  rw [opposite,neg_add_cancel,sub_neg_eq_add,sub_add_cancel] at ht
  unfold bridge left right
  rw [opposite,ht,← he]
  ring

theorem left_detour (p : unitInterval) (i k : Dir) (x : Point) :
    left p i x ≤ hit p (avoidPair i k x) := by
  refine measureReal_mono ?_
  rintro w ⟨q⟩
  obtain ⟨ha,hc⟩ := Tails.witness q
  refine ⟨_,⟨Finset.disjoint_left.mpr ?_,hc⟩,fun _ h => ⟨(ha h).1,Set.mem_univ _⟩⟩
  intro b hb hh
  apply (ha hh).2
  rw [touch_one]
  rcases mem_insert.mp hb with rfl|h
  · simp
  rw [mem_singleton.mp h]
  simp

theorem right_leg (p : unitInterval) (i : Dir) (x : Point) :
    right p i x ≤ hit p (startLeg x i) := by
  refine measureReal_mono ?_
  rintro w ⟨q⟩
  obtain ⟨ha,hc⟩ := Tails.witness q
  refine ⟨_,⟨?_,hc⟩,fun _ h => ⟨(ha h).1,Set.mem_univ _⟩⟩
  rw [sub_self]
  exact fun h => (ha h).2 (by simp [touch_one])

theorem left_fan (hp : (p:ℝ) ≤ 1/2) (i : Dir) {x : Point} (hx : x ≠ 0) :
    left p i x ≤ (p:ℝ)*∑ k ∈ univ.erase i, hit p (startLeg x k) := by
  let F : Witness.Family := {∅}
  have ht : left p i x ≤ cost p (leg 0 (rev i) x) F := by
    refine measureReal_mono ?_
    rintro w ⟨q⟩
    obtain ⟨ha,hc⟩ := Tails.witness q
    refine joined_mem.mpr ⟨_,⟨?_,hc⟩,∅,rfl,by simp,fun _ h => (ha h).1,by simp⟩
    rw [opposite,sub_neg_eq_add,zero_add]
    exact fun h => (ha h).2 (by simp [touch_one])
  apply (ht.trans (advance hp hx.symm _ F)).trans
  rw [twice]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) p.property.1
  rw [zero_add]
  apply (bk hp _ _).trans
  exact mul_le_of_le_one_right measureReal_nonneg
    ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
end C710.NoBLE.Directed.Spatial.Cut.Strip
