module

public import Insertion.StripDistinct

@[expose] public section


/-! M14–M16, lines 1558–1569. Exchange the finite cluster sum
and the sum over a common visit. Retain the two deleted vertices. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

theorem marked_visit (p : unitInterval) (i : Dir) (I : Finset Cluster) (a : Point) :
    ∑ C ∈ I, (if a ∈ C then zeroCut p (rev i) C else 0) ≤ (p:ℝ) * left p i a := by
  let f (C : Cluster) := if a ∈ C then closed ∅ {0} 0 0 (next (rev i) 0) C else ∅
  have hs (C) : f C ⊆ closed ∅ {0} 0 0 (next (rev i) 0) C := by
    unfold f; split; exact Set.Subset.rfl; exact Set.empty_subset _
  have hd : Pairwise (fun C D => Disjoint (f C) (f D)) := fun C D h =>
    (closed_disjoint _ _ _ _ _ h).mono (hs _) (hs _)
  have hm (C) : MeasurableSet (f C) := by
    unfold f; split; exact closed_meas _ _ _ _ _ _; exact MeasurableSet.empty
  have hu : (⋃ C, f C) ⊆ removed 0 (edge i) a := by
    intro w hw
    obtain ⟨C,h⟩ := Set.mem_iUnion.mp hw
    unfold f at h
    split at h
    · exact first_removed h (by assumption)
    contradiction
  have ht := (disjoint_sum p hm hd).mul_left (p:ℝ)
  apply le_trans _ (mul_le_mul_of_nonneg_left (measureReal_mono hu) p.property.1)
  have he (C) : (if a ∈ C then zeroCut p (rev i) C else 0) = (p:ℝ)*(law p).real (f C) := by
    unfold f; split; rfl; simp
  simp only [he]
  exact (ht.summable.sum_le_tsum _ fun _ _ => mul_nonneg p.property.1 measureReal_nonneg).trans_eq
    ht.tsum_eq

def sharedPart (p : unitInterval) (i : Dir) (y : Point) :=
  ∑' C, zeroCut p (rev i) C * (law p).real (shared (cut i C) y)

theorem shared_finite (hb : (p:ℝ) ≤ 1/2) (i : Dir) (y : Point) (I : Finset Cluster) :
    (∑ C ∈ I, zeroCut p (rev i) C * (law p).real (shared (cut i C) y)) ≤
      ∑ a ∈ I.biUnion id, bridge p i a * X p root (y-a) := by
  let H (a) := right p i a * X p root (y-a)
  let V := I.biUnion id
  calc
    _ ≤ ∑ C ∈ I, ∑ a ∈ V, (if a ∈ C then zeroCut p (rev i) C else 0)*H a := by
      refine sum_le_sum fun C hC => ?_
      apply (mul_le_mul_of_nonneg_left (common_first hb i C y)
        (show 0 ≤ zeroCut p (rev i) C from weight_nonneg _ _ _ _ _)).trans_eq
      rw [mul_sum]
      refine (sum_congr rfl (s₁:=C) (g:=fun a => (if a ∈ C then zeroCut p (rev i) C else 0)*H a)
        (fun a ha => by rw [ite_eq_left ha])).trans ?_
      exact sum_subset (show C ⊆ V from subset_biUnion_of_mem id hC)
        (fun a _ ha => by simp [ha])
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (marked_visit p i I a)
        (show 0 ≤ H a from mul_nonneg measureReal_nonneg measureReal_nonneg)).trans_eq
          (by unfold H bridge; ring)

theorem any_sum (hp : p < pc nnSteps) (F : Cluster → Event) (i : Dir) :
    Summable fun C => zeroCut p (rev i) C * (law p).real (F C) :=
  (Batch.extra hp i).bounded (f:=fun C => (law p).real (F C))
    (fun _ => measureReal_nonneg) (fun _ =>
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

theorem bridge_sum (hp : p < pc nnSteps) (i : Dir) : Summable (bridge p i) := by
  apply (Bootstrap.nn_sum hp).of_nonneg_of_le (bridge_nn p i)
  intro x
  have hh : (p:ℝ)*right p i x ≤ 1 := (mul_le_of_le_one_right p.property.1
    ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)).trans p.property.2
  exact (mul_le_of_le_one_left measureReal_nonneg hh).trans
    (measureReal_mono fun _ h => extend Set.sdiff_subset h)

theorem shared_le (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2) (i : Dir) (y : Point) :
    sharedPart p i y ≤ ∑' a, bridge p i a * X p root (y-a) := by
  have hs : Summable (fun a => bridge p i a * X p root (y-a)) :=
    (bridge_sum hp i).of_nonneg_of_le (fun _ => mul_nonneg (bridge_nn p i _) measureReal_nonneg)
      (fun _ => mul_le_of_le_one_right (bridge_nn p i _)
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))
  apply (any_sum hp (fun C => shared (cut i C) y) i).tsum_le_of_sum_le
  exact fun I => (shared_finite hb i y I).trans
    (hs.sum_le_tsum _ fun _ _ => mul_nonneg (bridge_nn p i _) measureReal_nonneg)
end C710.NoBLE.Directed.Spatial.Cut.Strip
