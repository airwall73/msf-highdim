module

public import Insertion.RapidData

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). At the initial pivot there is no displacement, so this term keeps the previous quadratic factor. -/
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

namespace Rapid
open Filter Topology
variable {A S : Finset Point} {n : ℕ} {s d c k l : ℝ}


theorem same_site (ht : Travel p A S n s d c) :
    ((n:ℝ)+2) * (∑ i, stripCharge p A (moved p A S n 0) i) ≤ ((n:ℝ)+1) * s := by
  have he : visit p A (energy p A S n 0) ∅ 0 0 ≤ s := by
    simpa [perVisit] using ht.now ∅ 0 0 0 (.inl rfl)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)+1))
  conv_rhs => rw [visit,mul_sum,mul_sum]
  rw [mul_sum]
  simp only [stripCharge,leg_unfold]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm ((n:ℝ)+2),mul_left_comm ((n:ℝ)+1)]
  apply mul_le_mul_of_nonneg_left _ p.property.1
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [moved,energy,mul_left_comm ((n:ℝ)+2),mul_left_comm ((n:ℝ)+1),
    mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)]

def rootFee (n : ℕ) (s d k l : ℝ) :=
  ((n:ℝ)+2)*s + ((n:ℝ)+3)*rootBill (max s d) k l

def shiftFee (n : ℕ) (s d k l : ℝ) :=
  ((n:ℝ)+2+1/3)*(deletedBill (max s d) (3*k) (3*l) + (s+3*k)/20)

theorem primary (h : Zone p j) (ht : Travel p A S (n+1) s d c)
    (hz : 0 ∈ A) (hm : SpreadCost p A (massAtEnd p A S (n+1)) k l) :
    (∑ y ∈ S, rootCost p A (n+1) y * R y) ≤ rootFee n s d k l := by
  obtain ⟨q,hq⟩ := ht.front_quote h hm.surface
  have he := weighted_front (outgoing_nn h) A S n 0 (root_as_transfer h A (n+1))
  simp only [sub_zero] at he
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (q.initial h hz (moved_nn h _ _ _ _) (hq _))
    (by positivity : 0 ≤ (n:ℝ)+3)).trans
  have hh := same_site ht
  rw [Nat.cast_succ] at hh
  unfold rootFee
  linarith only [hh]

end Rapid

end C710.NoBLE.Directed.Spatial.Cut.Strip
