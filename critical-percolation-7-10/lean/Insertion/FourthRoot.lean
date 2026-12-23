module

public import Insertion.FourthStart

@[expose] public section


/-! M17–M19, 1571–1575. Iterate the sharper off-diagonal
bound at the starting point and price the root at order four. -/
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

def stepStart (v : Factors) := fromPrices 0 (v.same 0) v.startOther (v.old 0)

theorem start_step_good {v : Factors} (hv : v.Good) :
    (v.stepStart).Good := by
  have he := start_response ∅ hv
  have hs := he.sp
  have hd := he.dp
  have hc := he.cp
  have ha := mD_nn 0
  have hb := mass_nn 0
  have ht := (reduced_nn _ _ _).trans (cube_tight Zone.start (Plaquette.ne_zero firstDir))
  have hl := (reduced_nn _ _ _).trans (cube_origin Zone.start)
  unfold stepStart Good
  simp only [fromPrices,commonBase,splitBase]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

def startSeq : ℕ → Factors
  | 0 => last 0
  | n+1 => (startSeq n).stepStart

theorem startSeq_good (n : ℕ) : (startSeq n).Good := by
  induction n with
  | zero => exact last_good 0
  | succ n ih => exact start_step_good ih

theorem start_step_bound (A : Finset Point) (n : ℕ) :
    nextFeed StartingPoint.start A ((startSeq n).value StartingPoint.start) ≤ (startSeq (n+1)).value StartingPoint.start := by
  rw [startSeq,stepStart,prices_value]
  exact (start_response A (startSeq_good n)).step Zone.start

theorem start_output_bound (A : Finset Point) (n : ℕ)
    (S : Finset Point) :
    (fun i u b => ∑ y ∈ S, output StartingPoint.start A n y i u b * 1) ≤ (startSeq n).value StartingPoint.start := by
  induction n with
  | zero =>
    rw [startSeq,last_value]
    intro i u b
    simp only [mul_one]
    exact (chain_end Zone.start S i u b).1
  | succ n ih =>
    apply le_trans _ (start_step_bound A n)
    intro i u b
    change ∑ y ∈ S, transfer A (body StartingPoint.start i u b) (output StartingPoint.start A n y) * 1 ≤ _
    rw [transfer_sum]
    exact transfer_mono (w:=body StartingPoint.start i u b) (weights_nn Zone.start _ _) (fun k x _ z _ => ih k x z)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem start_four_arithmetic : (startSeq 3).rootPrice 0 ≤ massFloor 0 2 := by
  norm_num [rootPrice,large,rootBill,startSeq,stepStart,startOther,fromPrices,
    same,other,old,last,commonBase,splitBase,zMax,coreMass,rowP,rowU,rowQ,rowC,pairClean,feeU,
    feeQ,feeC,feeRise,mD,neighborPair,tripleOff,closedPrice,tripleRise,L,alpha,d,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    massFloor,decay,rho,Finite.Floor.base,wideFour,shortFour,max_def]

theorem fourth_start_root : RootAt NoSquare.start_below 0 2 := by
  intro S
  have ht (δ : ℝ) (hd : 0 < δ) :
      (∑ y ∈ S, |(actual NoSquare.start_below 4).xi.fn y| * 1) < rate 0 2 0 + δ := by
    obtain ⟨A,⟨hu,_⟩,ha⟩ := ((finite_prices Zone.start.sub Zone.start.half 3 S firstDir hd).and
      (eventually_ge_atTop ({0} : Finset Point))).exists
    apply hu.trans_le
    refine add_le_add ?_ le_rfl
    apply le_trans _ (start_four_arithmetic.trans (Finite.Floor.allowance 0 2).1)
    apply le_trans _ (faces Zone.start pin_start strong_start (ha (mem_singleton_self _)) (startSeq_good 3)).1
    apply (sum_le_sum (s:=S) fun y _ => mul_le_mul_of_nonneg_right
      (root_as_transfer Zone.start A 3 y) zero_le_one).trans
    rw [transfer_sum]
    exact transfer_mono (outgoing_nn Zone.start) (fun i u _ b _ => start_output_bound A 3 S i u b)
  by_contra! hh
  linarith only [ht _ (sub_pos.mpr hh)]

end Factors

def StartRemainder :=
  (∀ n, MassAt NoSquare.start_below 0 (n+3)) ∧ (∀ n, TraceAt NoSquare.start_below 0 n)

theorem start_remainder : NextPrices NoSquare.start_below 0 ↔ StartRemainder := by
  constructor
  · rintro ⟨ra,ma,tr⟩
    exact ⟨fun n s => ⟨ra (n+1) s,ma n s⟩,tr⟩
  rintro ⟨ma,tr⟩
  refine ⟨?_,fun n s => (ma n s).2,tr⟩
  rintro (_|n)
  · exact Factors.fourth_start_root
  exact fun s => (ma n s).1

open Continuation

theorem event_estimates_iff_remainder :
    EventEstimates ↔ StartRemainder ∧
      ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → NextPrices h.2.2 i.succ :=
  event_estimates_iff_next.trans (and_congr start_remainder Iff.rfl)

end C710.NoBLE.Directed.Spatial.Cut.Strip
