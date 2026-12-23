module

public import Insertion.TrackFront

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Remove the spatial truncation after applying the two entrance estimates. -/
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
theorem weighted_front {p : unitInterval} {w : Feed} (hw : 0 ≤ w)
    (A S : Finset Point) (n : ℕ) (g : Point) {f : Point → ℝ}
    (hf : ∀ y, f y ≤ transfer A w (output p A (n+1) y)) :
    ∑ y ∈ S, f y * R (y-g) ≤ ((n:ℝ)+3) * transfer A w (moved p A S (n+1) g) := by
  apply (sum_le_sum (s:=S) fun y _ => mul_le_mul_of_nonneg_right (hf y) (R_nn _)).trans
  rw [transfer_sum,← transfer_factor]
  refine transfer_mono hw fun i u _ b _ => ?_
  rw [moved,Nat.cast_succ,show (n:ℝ)+1+2=n+3 by ring,mul_div_cancel₀ _ (by positivity)]

def rootEstimate (s d k l : ℝ) := s + rootBill (max s d) k l
def directedEstimate (s d k l m : ℝ) := deletedBill (max s d) k l + (s+m)/20

theorem finite_weighted_prices (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (hz : 0 ∈ A)
    (ht : Travel p A S (n+1) s d c) (hpv : atPivot p A S (n+1) s)
    {k l : ℝ} (hm : Surface p A (massAtEnd p A S (n+1)) k l) :
    (∑ y ∈ S, rootCost p A (n+1) y * R y) ≤ ((n:ℝ)+3) * rootEstimate s d k l ∧
    (∑ y ∈ S, directedCost p A (n+1) firstDir y * displaced firstDir y) ≤
      ((n:ℝ)+3) * directedEstimate s d k l (massFloor j n) := by
  have ha : stripCharge p A (massAtEnd p A S (n+1)) (rev firstDir) ≤ massFloor j n/20 := by
    have hc := (steady_caps h hw hr A).same (rev firstDir)
    apply le_trans (b:=decay j n * stripCharge p A (steady p j) (rev firstDir))
    · simp only [stripCharge,leg_unfold,mul_left_comm (decay j n) (p:ℝ)]
      apply mul_le_mul_of_nonneg_left _ p.property.1
      rw [mul_sum]
      refine sum_le_sum fun b _ => ?_
      rw [mul_left_comm (decay j n)]
      exact mul_le_mul_of_nonneg_left (steady_output h hw hr A n S _ _ b) (res_nn _ _ _ _)
    apply (mul_le_mul_of_nonneg_left hc (decay_nn _ _)).trans
    unfold massFloor
    nlinarith only [mul_nonneg (decay_nn j n) (NNReal.coe_nonneg (Finite.Floor.base j))]
  obtain ⟨hu,hv⟩ := ht.front h hw hz hpv hm ha
  constructor
  · have he := weighted_front (outgoing_nn h) A S n 0 (root_as_transfer h A (n+1))
    simp only [sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  exact (weighted_front (direct_nn_row h) A S n east (direct_as_transfer h hz (n+1))).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))

theorem trace_from_finite (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (n : ℕ)
    (ht : ∀ A S : Finset Point, 0 ∈ A → ∃ s d c k l,
      Travel p A S (n+1) s d c ∧ atPivot p A S (n+1) s ∧
      Surface p A (massAtEnd p A S (n+1)) k l ∧
      ((n:ℝ)+3) * rootEstimate s d k l ≤ rate j n 2 ∧
      ((n:ℝ)+3) * directedEstimate s d k l (massFloor j n) ≤ rate j n 3) :
    TraceAt h.sub j n := by
  intro S
  have hb (δ : ℝ) (hd : 0 < δ) :
      (∑ y ∈ S, |(actual h.sub (n+2)).xi.fn y| * R y) < rate j n 2 + δ ∧
      (∑ y ∈ S, |((actual h.sub (n+2)).directed firstDir).fn y| * displaced firstDir y) <
        rate j n 3 + δ := by
    obtain ⟨A,⟨_,_,hu,hv⟩,ha⟩ := ((finite_prices h.sub h.half (n+1) S firstDir hd).and
      (eventually_ge_atTop ({0} : Finset Point))).exists
    have hz := ha (mem_singleton_self 0)
    obtain ⟨s,d,c,k,l,he,hpiv,hm,hx,hy⟩ := ht A S hz
    obtain ⟨a,b⟩ := finite_weighted_prices h hw hr hz he hpiv hm
    exact ⟨hu.trans_le (add_le_add (a.trans hx) le_rfl),hv.trans_le (add_le_add (b.trans hy) le_rfl)⟩
  constructor
  · change (∑ y ∈ S, |(actual h.sub (n+2)).xi.fn y| * R y) ≤ _
    by_contra! hh
    linarith only [(hb _ (sub_pos.mpr hh)).1]
  by_contra! hh
  linarith only [(hb _ (sub_pos.mpr hh)).2]

end C710.NoBLE.Directed.Spatial.Cut.Strip
