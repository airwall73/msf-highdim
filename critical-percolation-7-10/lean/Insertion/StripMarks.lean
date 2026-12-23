module

public import Insertion.StripCrossing

@[expose] public section


/-! C21, M14–M17 (1159–1173 and 1558–1575). Each unshared
terminal configuration occurs at least twice in the marked sum. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

theorem marked_meas (q : Node) (y a : Point) : MeasurableSet (markedAt q y a) := by
  refine MeasurableSet.iUnion fun v => ?_
  unfold markedEvent
  split
  · exact Witness.measurable _
  exact MeasurableSet.empty

theorem rest_meas (q : Node) (y : Point) : MeasurableSet (remainder q y) := by
  have hs : MeasurableSet (stop q.block q.via q.origin y) :=
    ((early_meas _ _ _).comp (mask_meas _)).setOf
  exact hs.diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => Witness.measurable _)

theorem marked_twice (hp : p < pc nnSteps) (q : Node) (y : Point)
    {A : Finset Point} (hA : q.via = (A:Vert)) :
    2*(law p).real (remainder q y) ≤ ∑ a ∈ A, (law p).real (markedAt q y a) := by
  let F := markedAt q y
  let G := remainder q y
  have ha : MeasurableSet G := rest_meas q y
  have hb (a) : MeasurableSet (F a) := marked_meas q y a
  have hi (a) : Integrable (ind (F a)) (law p) := (integrable_const _).indicator (hb a)
  have hx : ∀ᵐ w ∂law p, 2*ind G w ≤ ∑ a ∈ A, ind (F a) w := by
    filter_upwards [marks hp q y] with w hw
    have hn (a) : 0 ≤ ind (F a) w := Set.indicator_nonneg (fun _ _ => zero_le_one) w
    by_cases hh : w ∈ G
    · obtain ⟨a,ha,b,hb,hd,hu,hv⟩ := hw hh
      rw [hA] at ha hb
      have hs : ({a,b} : Finset Point) ⊆ A :=
        insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun a => ind (F a) w)
        hs (fun a _ _ => hn a))
      norm_num [sum_pair hd,ind,hh,F,hu,hv]
    simpa [ind,hh] using (sum_nonneg (s:=A) fun i _ => hn i)
  have he := integral_mono_ae (((integrable_const _).indicator ha).const_mul 2)
    (integrable_finsetSum A (fun i _ => hi i)) hx
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)] at he
  simpa only [ind,integral_indicator_const _ ha,fun i => integral_indicator_const (1:ℝ) (hb i)
    (μ:=law p),smul_eq_mul,mul_one] using! he
end C710.NoBLE.Directed.Spatial.Cut.Strip
