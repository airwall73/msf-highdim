module

public import Insertion.TrackFork

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). One-step propagation of the weighted feed. Each additional term involves only unweighted output. -/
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

open Filter Topology
variable {A S : Finset Point} {n : ℕ} {s d c : ℝ}

def impulse (p : unitInterval) (A : Finset Point) (H : Feed) (g : Point)
    (K Z : Finset Point) : Feed := fun i r a =>
  if a = r then 0 else jointToll p A H g (incoming i r) r a Z +
    branchToll p A H g (incoming i r) r a K Z / 2

theorem Travel.step (ht : Travel p A S n s d c) (h : Zone p j) (g : Point) (i : Dir) (r a : Point) :
    Below (energy p A S (n+1) g i r a) (fun K Z =>
      paid p j s d c i r a + impulse p A (massAtEnd p A S n) g K Z i r a) := by
  rw [energy_step,nextFeed]
  by_cases he : a = r
  · subst a
    apply Below.of_le
    simp [body_zero h,paid,impulse]
  have ho : (incoming i r).old = {r} := rfl
  have hn : (incoming i r).old ≠ ∅ := Set.singleton_ne_empty _
  have hh := (ht.common h g ho a).add (ht.split h g ho a).half
  refine (hh.weaken ?_).trans ?_
  · rw [transfer,sum_comm]
    apply (sum_le_sum (s:=A) fun u _ => sum_le_sum (s:=univ) fun k _ =>
      sum_le_sum (s:=A) fun b _ => line_point h (moved_nn h A S n g) hn a k u b).trans
    simp only [sum_add_distrib,← sum_div]
    exact le_rfl
  intro K Z
  rw [paid,impulse,ite_eq_right he,ite_eq_right he,commonPart,legCost,totalMass,totalMarks,
    show (incoming i r).origin = next i r from rfl,
    show (incoming i r).block = touch {r} from rfl,splitBase]
  exact le_of_eq (by ring)

theorem below_arrive {H F : Feed} {w : Finset Point → Finset Point → Feed}
    (h : ∀ i u a, Below (H i u a) (fun K Z => F i u a + w K Z i u a))
    (p : unitInterval) (A : Finset Point) (B : Config) (u z : Point) (i : Dir) :
    Below (arrive p A H B u z i)
      (fun K Z => arrive p A F B u z i + arrive p A (w K Z) B u z i) := by
  simp only [leg_unfold,← sum_add_distrib,← mul_add]
  exact Below.sum fun b _ => (h i u b).mul (res_nn _ _ _ _)

theorem below_visit {H F : Feed} {w : Finset Point → Finset Point → Feed}
    (h : ∀ i u a, Below (H i u a) (fun K Z => F i u a + w K Z i u a))
    (p : unitInterval) (A : Finset Point) (B : Config) (u z : Point) :
    Below (visit p A H B u z)
      (fun K Z => visit p A F B u z + visit p A (w K Z) B u z) := by
  simp only [visit,← mul_add,← sum_add_distrib]
  exact (Below.sum fun i _ => below_arrive h p A B u z i).mul p.property.1

theorem below_previous {H F : Feed} {w : Finset Point → Finset Point → Feed}
    (h : ∀ i u a, Below (H i u a) (fun K Z => F i u a + w K Z i u a))
    (p : unitInterval) (A : Finset Point) (u z : Point) :
    Below (previous p A H u z)
      (fun K Z => previous p A F u z + previous p A (w K Z) u z) := by
  simp only [previous,← mul_add,← sum_add_distrib]
  refine Below.mul (Below.sum fun i _ => Below.sum fun b _ => ?_) p.property.1
  by_cases he : b = z ∧ b ≠ next i u
  · simp only [ite_eq_left he]
    exact h i u b
  simp only [ite_eq_right he,add_zero]
  exact Below.of_le fun _ _ => le_rfl

end C710.NoBLE.Directed.Spatial.Cut.Strip
