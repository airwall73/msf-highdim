module

public import Insertion.TrackPush

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Pay the final shift only once for both initial rows. -/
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
variable {k l : ℝ}

def Surface (p : unitInterval) (A : Finset Point) (H : Feed) (k l : ℝ) :=
  ∃ q : Quote p 0 k l, ∀ B u z, visit p A H B u z ≤ q.slope (u-z)

def Quote.raiseFee (q : Quote p 0 k l) {t : ℝ} (ht : 0 ≤ t) : Quote p t k l :=
  ⟨q.slope,q.pos,q.limit,q.gap,ht⟩

theorem Travel.front_quote (ht : Travel p A S n s d c) (h : Zone p j)
    (hm : Surface p A (massAtEnd p A S n) k l) :
    ∃ q : Quote p (max s d) k l, ∀ g, admission p A (moved p A S n g) q g := by
  obtain ⟨q,hq⟩ := hm
  refine ⟨q.raiseFee (ht.sp.trans (le_max_left _ _)),fun g B u z => ?_⟩
  apply (move_visit h A S n g z B u z).trans
  have he : perVisit s d u z ≤ max s d := by
    rw [perVisit]
    split
    · exact le_max_left _ _
    exact le_max_right _ _
  exact add_le_add ((ht.now B u z z (.inr rfl)).trans he)
    (mul_le_mul_of_nonneg_left (hq B u z) (R_nn _))

theorem move_strip (h : Zone p j) (A S : Finset Point) (n : ℕ) (i : Dir) :
    stripCharge p A (moved p A S n east) i ≤
      stripCharge p A (energy p A S n 0) i + stripCharge p A (massAtEnd p A S n) i := by
  simp only [stripCharge,leg_unfold,← mul_add,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ p.property.1
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (res_nn _ _ _ _)
  have ht := move_energy h A S n east 0 i 0 b
  rwa [zero_sub,R_neg,show R east = 1 from Plaquette.unit_sq _,one_mul] at ht

theorem Travel.front (ht : Travel p A S n s d c) (h : Zone p j)
    (hw : pinned p j) (hz : 0 ∈ A) (hpv : atPivot p A S n s)
    (hm : Surface p A (massAtEnd p A S n) k l) {m : ℝ}
    (hs : stripCharge p A (massAtEnd p A S n) (rev firstDir) ≤ m/20) :
    transfer A (outgoing p) (moved p A S n 0) ≤ s + rootBill (max s d) k l ∧
    transfer A (directRow p) (moved p A S n east) ≤
      deletedBill (max s d) k l + (s+m)/20 := by
  obtain ⟨q,hq⟩ := ht.front_quote h hm
  constructor
  · apply (q.initial h hz (moved_nn h _ _ _ _) (hq _)).trans
    refine add_le_add ?_ le_rfl
    have he := ht.new_fee h 0 ∅ 0 0
    simp only [perVisit,ite_true,toll,shiftFee,sub_self,R_zero,min_self,zero_mul,add_zero] at he
    rw [visit,mul_sum] at he
    exact he
  apply (q.directed h hw hz (moved_nn h _ _ _ _) (hq _)).trans
  apply add_le_add le_rfl
  apply (move_strip h A S n (rev firstDir)).trans
  rw [add_div]
  exact add_le_add (hpv ∅ 0 _) hs

end C710.NoBLE.Directed.Spatial.Cut.Strip
