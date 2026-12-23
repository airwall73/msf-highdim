module

public import Insertion.ArcTurn

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Weight the reflected pair by the actual gap price, retaining separate charges for coincident and distinct endpoints. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

namespace Arc
open Toll
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

variable (q : SpreadCost p A H k l)

def loopPrice (j : Fin 6) (k l : ℝ) (g a : Point) :=
  (k+l)*(91/1000)*R (a-g) + k*fullCap j + l*slim j

theorem rate_total (D : Finset Point) (j : Fin 6) (g a : Point) :
    ∑ y ∈ D, budget j g a y * (T p y*q.slope y) ≤ loopPrice j k l g a := by
  let U := fun y => puncture p y*q.slope y
  let F := fun y => q.slope y*atom (y-0)
  let d := 91/1000 * R (a-g)
  have he (y) : budget j g a y * (T p y*q.slope y) =
      (fullCap j + d)*F y + (slim j + d)*U y := by
    by_cases hy : y = 0
    · simp [hy,budget,F,U,d,atom,show T p 0 = 1 by simp [K_delta,atom,puncture],show puncture p 0 = 0 by simp [puncture]]
    simp [hy,budget,F,U,d,atom,K_delta]
  have hf : ∑ y ∈ D, F y ≤ k := (trace_atom q.pos D 0).trans (q.ceiling 0)
  have hu : ∑ y ∈ D, U y ≤ l := Toll.overlap q D
  have hd : 0 ≤ d := mul_nonneg (by norm_num) (R_nn _)
  simp only [he,sum_add_distrib,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hf (add_nonneg (full_nn _) hd))
    (mul_le_mul_of_nonneg_left hu (add_nonneg (slim_nn _) hd))).trans_eq
      (by unfold loopPrice d; ring)

def turn (g a u z : Point) :=
  puncture p (z-a) * T p (u-a) * T p (u-z) * (shiftFee g u z * q.slope (u-z))

theorem turn_total (h : Zone p j) (ha : avgBound p j) (Z : Finset Point) (g a : Point) :
    ∑ u ∈ A, ∑ z ∈ Z, turn q g a u z ≤ loopPrice j k l g a := by
  let D := differences A Z
  let f := fun z y => crossing p g a y z * (T p y*q.slope y)
  have hf (z y) : 0 ≤ f z y :=
    mul_nonneg (crossing_nn _ _ _ _ _) (mul_nonneg (T_nn _ _) (q.pos _))
  apply le_trans _ (rate_total q D j g a)
  have hh := sum_le_sum (s:=D) fun y _ =>
    mul_le_mul_of_nonneg_right (cross_sum h ha Z g a y) (mul_nonneg (T_nn p y) (q.pos y))
  simp only [sum_mul] at hh
  rw [sum_comm] at hh
  rw [sum_comm]
  apply le_trans _ hh
  refine sum_le_sum fun z hz => sum_difference A hz (hf z) ?_
  intro u
  unfold turn crossing
  rw [show z-(a-(u-z)) = u-a by abel,show z+(u-z)=u by abel]
  exact le_of_eq (by ring)

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
