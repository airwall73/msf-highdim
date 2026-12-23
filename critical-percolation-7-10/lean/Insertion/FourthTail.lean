module

public import Insertion.FourthRoot

@[expose] public section


/-! M17–M19, 1571–1575. The refined entrance estimate also
controls the shifted-source mass at orders five and six. -/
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
open Filter
namespace Factors

set_option maxRecDepth 6000 in
set_option maxHeartbeats 22000000 in
theorem directed_start_arithmetic :
    (startSeq 4).dirPrice 0 ≤ 37/500 * massFloor 0 3 ∧
    (startSeq 5).dirPrice 0 ≤ 37/500 * massFloor 0 4 := by
  constructor <;> norm_num [dirPrice,large,deletedBill,bondBill,insideBill,startSeq,stepStart,startOther,fromPrices,
    same,other,old,last,commonBase,splitBase,zMax,coreMass,rowP,rowU,rowQ,rowC,pairClean,feeU,
    feeQ,feeC,feeRise,mD,neighborPair,tripleOff,closedPrice,tripleRise,L,alpha,d,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    massFloor,decay,rho,Finite.Floor.base,wideFour,shortFour,max_def]

theorem directed_start_bound (n : ℕ) (S : Finset Point) :
    (∑ y ∈ S, |((actual NoSquare.start_below (n+2)).directed firstDir).fn y| * 1) ≤
      (startSeq (n+1)).dirPrice 0 := by
  have ht (δ : ℝ) (hd : 0 < δ) :
      (∑ y ∈ S, |((actual NoSquare.start_below (n+2)).directed firstDir).fn y| * 1) <
        (startSeq (n+1)).dirPrice 0 + δ := by
    obtain ⟨A,⟨_,hu,_⟩,ha⟩ := ((finite_prices Zone.start.sub Zone.start.half (n+1) S firstDir hd).and
      (eventually_ge_atTop ({0} : Finset Point))).exists
    have hz := ha (mem_singleton_self _)
    apply hu.trans_le
    refine add_le_add ?_ le_rfl
    apply le_trans _ (faces Zone.start pin_start strong_start hz (startSeq_good (n+1))).2
    apply (sum_le_sum (s:=S) fun y _ => mul_le_mul_of_nonneg_right
      (direct_as_transfer Zone.start hz (n+1) y) zero_le_one).trans
    rw [transfer_sum]
    exact transfer_mono (direct_nn_row Zone.start) (fun i u _ b _ => start_output_bound A (n+1) S i u b)
  by_contra! hh
  linarith only [ht _ (sub_pos.mpr hh)]

theorem fifth_sixth_start :
    DirectedAt NoSquare.start_below 0 3 ∧ DirectedAt NoSquare.start_below 0 4 :=
  ⟨fun s => (directed_start_bound 3 s).trans
    (directed_start_arithmetic.1.trans (Finite.Floor.allowance 0 3).2.1),
   fun s => (directed_start_bound 4 s).trans
    (directed_start_arithmetic.2.trans (Finite.Floor.allowance 0 4).2.1)⟩

end Factors
open Continuation

def StartTail :=
  (∀ n, RootAt NoSquare.start_below 0 (n+3)) ∧
  (∀ n, DirectedAt NoSquare.start_below 0 (n+5)) ∧ (∀ n, TraceAt NoSquare.start_below 0 n)

theorem start_tail : StartRemainder ↔ StartTail := by
  constructor
  · rintro ⟨ma,tr⟩
    exact ⟨fun n s => (ma n s).1,fun n s => (ma (n+2) s).2,tr⟩
  rintro ⟨ra,da,tr⟩
  refine ⟨?_,tr⟩
  intro n s
  refine ⟨ra n s,?_⟩
  match n with
  | 0 => exact Factors.fifth_sixth_start.1 s
  | 1 => exact Factors.fifth_sixth_start.2 s
  | k+2 => exact da k s

theorem event_estimates_iff_tail :
    EventEstimates ↔ StartTail ∧
      ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → NextPrices h.2.2 i.succ :=
  event_estimates_iff_remainder.trans (and_congr start_tail Iff.rfl)

end C710.NoBLE.Directed.Spatial.Cut.Strip
