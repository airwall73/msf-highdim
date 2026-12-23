module

public import Insertion.TollSplit
public import Insertion.TollOuter
public import Insertion.TollInner

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Apply the exterior bound to each position of the mark before summing the internal displacements. -/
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

namespace Toll
variable {A : Finset Point} {H : Feed} {k l : ℝ}
variable (q : SpreadCost p A H k l) {r w g : Point} {I : Finset Dir}

theorem original (hv : View I r w g) (h : Zone p j) (ha : avgBound p j) (hk : 0 ≤ k)
    (S : Dir → Finset Point) (b c : Point) :
    ∑ i ∈ I, ∑ a ∈ S i, fixed p k w (next i r) g a b c ≤
      ∑ i ∈ I, k*(puncture p b*cell p w g (next i r-w) b c 0 0) := by
  simp only [fixed,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hv.pair h ha S b c c (.inl rfl) (.inl rfl))
    (mul_nonneg (mul_nonneg (mul_nonneg hk (puncture_nn _ _)) (puncture_nn _ _))
      (puncture_nn _ _))).trans_eq ?_
  simp only [cell,sub_zero,add_zero,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def extras (w g s b c v : Point) :=
  axis p w g s b c v * q.slope (c-v) + center p k w g s b c v +
    arm q w g s b c v id (fun _ => 0) + arm q w g s b c v (fun _ => 0) id

theorem inserted (hh : View I r w g) (h : Zone p j) (ha : avgBound p j)
    (S : Dir → Finset Point) (b c v : Point) :
    ∑ i ∈ I, ∑ a ∈ S i, marked q w (next i r) g a b c v ≤
      ∑ i ∈ I, extras q w g (next i r-w) b c v := by
  simp only [marked,extras,sum_add_distrib,← mul_sum,← sum_mul]
  have hk := q.k0
  have hs : 0 ≤ q.slope (c-v) := q.pos _
  have hb : 0 ≤ puncture p b := puncture_nn _ _
  have hc : 0 ≤ puncture p c := puncture_nn _ _
  have hv : 0 ≤ puncture p v := puncture_nn _ _
  have hd : 0 ≤ puncture p (c-b) := puncture_nn _ _
  have ht : 0 ≤ puncture p (v-b) := puncture_nn _ _
  have hu : 0 ≤ puncture p (c-v) := puncture_nn _ _
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · refine (mul_le_mul_of_nonneg_left (hh.pair h ha S v c v (.inl rfl) (.inr rfl))
      (by positivity)).trans_eq ?_
    simp only [axis,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · refine (mul_le_mul_of_nonneg_left (hh.pair h ha S b c v (.inl rfl) (.inl rfl))
      (by positivity)).trans_eq ?_
    simp only [center,cell,sub_zero,add_zero,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · refine (mul_le_mul_of_nonneg_left (hh.pair h ha S b c v (.inr rfl) (.inl rfl))
      (by positivity)).trans_eq ?_
    simp only [arm,id,cell,sub_zero,add_zero,sub_sub_cancel,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  refine (mul_le_mul_of_nonneg_left (hh.pair h ha S b c v (.inl rfl) (.inr rfl))
    (by positivity)).trans_eq ?_
  simp only [arm,id,cell,sub_zero,sub_sub_cancel,show c-(b+(c-v))=v-b by abel,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
