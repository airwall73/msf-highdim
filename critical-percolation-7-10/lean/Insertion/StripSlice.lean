module

public import Insertion.StripHistory

@[expose] public section


/-! M14–M19, lines 1558–1575. At any positive order the extra
directed history is a slice of the root coefficient. All directions
can be summed without paying the root coefficient twice. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

theorem future_origin (hp : p < pc nnSteps) (n : ℕ) (y : Point) :
    |(actual hp (n+1)).xi.fn y| = future p (n+1) root y := by
  have he (m : ℕ) : tree hp none m = descendants hp m (Batch.singleton p root) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [tree] <;> simp [ih,descendants,Function.iterate_succ_apply']
  rw [abs_xi,he,future_state,show (unitAt (n+1)).fn y = 0 by simp [unitAt,K.delta,NoBLE.atom],sub_zero]

def slice (hp : p < pc nnSteps) (n : ℕ) (i : Dir) :=
  (descendants hp n (Batch.extra hp i)).stopAt

theorem slice_eq (hp : p < pc nnSteps) (n : ℕ) (i : Dir) (y : Point) :
    slice hp n i y = ∑' C, zeroCut p (rev i) C * future p n (after root (rev i,0,C)) y :=
  (history_sum hp n (Batch.extra hp i) y).tsum_eq.symm

theorem future_directed (hp : p < pc nnSteps) (n : ℕ) (i : Dir) (y : Point) :
    |((actual hp (n+1)).directed i).fn y| = future p (n+1) (start i) y + slice hp n i y := by
  let b := Batch.singleton p (start i)
  have he : tree hp (some i) (n+1) =
      descendants hp n ((b.grow hp).together (Batch.extra hp i)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [grow_succ,ih]
      simp only [descendants,Function.iterate_succ_apply']
  rw [abs_directed,he,future_add,← future_state hp (n+1)]
  rfl

theorem slice_nn (hp : p < pc nnSteps) (n : ℕ) (i : Dir) : 0 ≤ slice hp n i :=
  Batch.stop_nn _

theorem sum_slice (hp : p < pc nnSteps) (n : ℕ) (y : Point) :
    ∑ i, slice hp n i y ≤ |(actual hp (n+1)).xi.fn y| := by
  have hs := future_sum hp n root y
  rw [future_origin,future,hs.tsum_prod,tsum_fintype,
    ← Equiv.sum_comp flip (fun i => ∑' t : Point × Cluster,
      P p root (i,t) * future p n (after root (i,t)) y)]
  refine sum_le_sum fun i _ => ?_
  have hi := hs.prod_factor (rev i)
  rw [slice_eq,show flip i = rev i from rfl,hi.tsum_prod]
  exact hi.prod.le_tsum 0 (fun _ _ => tsum_nonneg fun _ =>
    mul_nonneg (weight_nonneg _ _ _ _ _) (future_nn _ _ _ _))

theorem slice_rotate (hp : p < pc nnSteps) (n : ℕ) (i : Dir) (x : Point) :
    slice hp n i ((align i).a x) = slice hp n firstDir x := by
  have hr : (align i).Related (descendants hp n (Batch.extra hp firstDir))
      (descendants hp n (Batch.extra hp i)) := by
    induction n with
    | zero =>
      have hh := (align i).extra hp firstDir
      rw [maps_first] at hh
      exact hh
    | succ n ih =>
      simp only [descendants,Function.iterate_succ_apply']
      exact ih.grow hp
  exact hr.stop _

theorem slice_total (hp : p < pc nnSteps) (n : ℕ) (s : Finset Point) :
    ∃ t : Finset Point, 20 * (∑ x ∈ s, slice hp n firstDir x) ≤
      ∑ x ∈ t, |(actual hp (n+1)).xi.fn x| := by
  obtain ⟨t,ht⟩ := averaged s _ (slice_nn hp n) (slice_rotate hp n)
  exact ⟨t,ht.trans (sum_le_sum fun x _ => sum_slice hp n x)⟩

theorem slice_moment (hp : p < pc nnSteps) (n : ℕ) (s : Finset Point) :
    ∃ t : Finset Point, 20 * (∑ x ∈ s, slice hp n firstDir x * R x) ≤
      ∑ x ∈ t, |(actual hp (n+1)).xi.fn x| * R x := by
  obtain ⟨t,ht⟩ := averaged s (fun i x => slice hp n i x * R x)
    (fun i x => mul_nonneg (slice_nn _ _ _ _) (sq_nonneg _)) (by
      intro i x; rw [slice_rotate,R,R,rotation_length])
  refine ⟨t,ht.trans (sum_le_sum fun x _ => ?_)⟩
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_slice hp n x) (sq_nonneg _)
end C710.NoBLE.Directed.Spatial.Cut.Strip
