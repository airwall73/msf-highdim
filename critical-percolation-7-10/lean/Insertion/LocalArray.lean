module

public import Insertion.LocalInner
public import Insertion.LocalOuter

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Apply the averaged cost bound at each possible mark of the split triangle. -/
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

namespace Local
open Toll
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

variable (q : SpreadCost p A H k l)

theorem original (hg : g = r ∨ g = w) (h : Zone p j) (ha : avgBound p j) (hk : 0 ≤ k)
    (S : Finset Point) (b c : Point) :
    ∑ i, ∑ a ∈ active S r i, fixed p k w (next i r) g a b c ≤
      20*(k*(puncture p b*cell p j r w g b c 0 0)) := by
  simp only [fixed,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (pair h ha hg S b c c (.inl rfl) (.inl rfl))
    (mul_nonneg (mul_nonneg (mul_nonneg hk (puncture_nn _ _)) (puncture_nn _ _))
      (puncture_nn _ _))).trans_eq ?_
  simp only [cell,sub_zero,add_zero]
  ring

def extras (j : Fin 6) (r w g b c v : Point) :=
  axis p j r w g b c v * q.slope (c-v) + center p j k r w g b c v +
    arm q j r w g b c v id (fun _ => 0) + arm q j r w g b c v (fun _ => 0) id

theorem inserted (hg : g = r ∨ g = w) (h : Zone p j) (ha : avgBound p j)
    (S : Finset Point) (b c v : Point) :
    ∑ i, ∑ a ∈ active S r i, marked q w (next i r) g a b c v ≤
      20*extras q j r w g b c v := by
  simp only [marked,extras,sum_add_distrib,← mul_sum,mul_add]
  have hk := q.k0
  have hs : 0 ≤ q.slope (c-v) := q.pos _
  have hb : 0 ≤ puncture p b := puncture_nn _ _
  have hc : 0 ≤ puncture p c := puncture_nn _ _
  have hv : 0 ≤ puncture p v := puncture_nn _ _
  have hd : 0 ≤ puncture p (c-b) := puncture_nn _ _
  have ht : 0 ≤ puncture p (v-b) := puncture_nn _ _
  have hu : 0 ≤ puncture p (c-v) := puncture_nn _ _
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · refine (mul_le_mul_of_nonneg_left (pair h ha hg S v c v (.inl rfl) (.inr rfl))
      (by positivity)).trans_eq ?_
    unfold axis
    ring
  · refine (mul_le_mul_of_nonneg_left (pair h ha hg S b c v (.inl rfl) (.inl rfl))
      (by positivity)).trans_eq ?_
    simp only [center,cell,sub_zero,add_zero]
    ring
  · refine (mul_le_mul_of_nonneg_left (pair h ha hg S b c v (.inr rfl) (.inl rfl))
      (by positivity)).trans_eq ?_
    simp only [arm,id,cell,sub_zero,add_zero,sub_sub_cancel]
    ring
  refine (mul_le_mul_of_nonneg_left (pair h ha hg S b c v (.inl rfl) (.inr rfl))
    (by positivity)).trans_eq ?_
  simp only [arm,id,cell,sub_zero,sub_sub_cancel,show c-(b+(c-v))=v-b by abel]
  ring

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
