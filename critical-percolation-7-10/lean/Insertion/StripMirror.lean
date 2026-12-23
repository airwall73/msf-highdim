module

public import Insertion.StripTriangle

@[expose] public section


/-! M15–M16, 1569. Average over the two terminal displacements
and reflect the two earlier marks. The mixed term is nonpositive
because the external edge has squared length one. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

def mirror (s : Finset Point) (d : Point) := s ∪ s.map (Equiv.subLeft d).toEmbedding

theorem mirror_mem (s : Finset Point) (d x : Point) :
    x ∈ mirror s d ↔ x ∈ s ∨ d-x ∈ s := by
  simp [mirror,show -x + d = d - x by abel]

theorem reflect_sum (s : Finset Point) (d : Point) (F : Point → ℝ) :
    ∑ t ∈ mirror s d, F (d-t) = ∑ t ∈ mirror s d, F t := by
  have he : (mirror s d).map (Equiv.subLeft d).toEmbedding = mirror s d := by
    ext x
    simp [mirror_mem,show -x + d = d - x by abel,or_comm]
  exact (sum_map _ (Equiv.subLeft d).toEmbedding F).symm.trans
    (congrArg (fun S => ∑ t ∈ S, F t) he)

def mixed (a t : Point) : ℝ := R (a+t) - R a - R t

theorem mixed_zero (t : Point) : mixed 0 t = 0 := by simp [mixed,R_zero]

theorem mixed_formula (a t : Point) :
    mixed a t = ∑ j, 2*(a j:ℝ)*(t j:ℝ) := by
  simp only [mixed,R,euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Pi.add_apply,Int.cast_add,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem mixed_pair (a t d : Point) : mixed a t + mixed a (d-t) = mixed a d := by
  simp only [mixed_formula,Pi.sub_apply,Int.cast_sub,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem mixed_sign (i : Dir) (a v : Point) :
    mixed a (v-a) + mixed (edge i-v) (v-a) ≤ 0 := by
  have hh : mixed a (v-a) + mixed (edge i-v) (v-a) = mixed (edge i-(v-a)) (v-a) := by
    simp only [mixed_formula,Pi.sub_apply,Int.cast_sub,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hh,mixed,sub_add_cancel,show R (edge i) = 1 from Plaquette.unit_sq _]
  by_cases h : v-a = 0
  · simp [h,R_zero,show R (edge i) = 1 from Plaquette.unit_sq _]
  linarith only [show 1 ≤ R (v-a) from sq_lower h,show 0 ≤ R (edge i-(v-a)) from R_nn _]

def legs (p : unitInterval) (d t : Point) := puncture p t * puncture p (d-t)

theorem legs_nn (p : unitInterval) (d t : Point) : 0 ≤ legs p d t :=
  mul_nonneg (puncture_nn _ _) (puncture_nn _ _)

theorem average_mixed (p : unitInterval) (a d : Point) (s : Finset Point) :
    2 * (∑ t ∈ mirror s d, legs p d t * mixed a t) =
      (∑ t ∈ mirror s d, legs p d t) * mixed a d := by
  rw [two_mul]
  have he := reflect_sum s d (fun t => legs p d t * mixed a t)
  conv_lhs => rhs; rw [← he]
  rw [← sum_add_distrib,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [show legs p d (d-t) = legs p d t by simp [legs,mul_comm],← mul_add,mixed_pair]

end C710.NoBLE.Directed.Spatial.Cut.Strip
