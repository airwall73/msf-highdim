module

public import Insertion.RapidRoot
public import Insertion.RapidDepth
public import Insertion.DownResult

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Check every coefficient of the quadratic estimates used in the integer comparison. -/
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


open Finite.Down (topR topD)

def a (j : Fin 6) (n : ℕ) := Arc.s0 j + incrementAt j n * ss j
def b (j : Fin 6) (n : ℕ) := originD j + incrementAt j n * dd j

set_option maxHeartbeats 9000000 in
theorem coefficients (j : Fin 6) (n : ℕ) :
    tempo j = (Finite.Down.speed j:ℝ)/10^7 ∧ a j n ≤ b j n ∧
    ((n:ℝ)+2)*a j n + ((n:ℝ)+3)*rootBill (b j n) (kTop j) (lTop j) ≤ Finite.Down.cost (topR j) n ∧
    ((n:ℝ)+2+1/3)*(deletedBill (b j n) (3*kTop j) (3*lTop j) + (a j n+3*kTop j)/20) ≤
      Finite.Down.cost (topD j) n := by
  have hn := Nat.cast_nonneg (α:=ℝ) n
  fin_cases j <;> norm_num [tempo,Finite.Down.speed,Strip.factor,rho,a,b,incrementAt,adder,Arc.s0,originD,ss,dd,
    rootBill,deletedBill,insideBill,bondBill,kTop,lTop,Finite.Down.cost,topR,topD]
  all_goals refine ⟨?_,?_,?_⟩ <;> linarith only [hn,sq_nonneg (n:ℝ)]

theorem dominate (j : Fin 6) (n : ℕ) :
    rootFee n (rateS j n) (rateD j n) (rhythm j n*kTop j) (rhythm j n*lTop j) ≤
      Finite.Down.envelope j (topR j) n ∧
    shiftFee n (rateS j n) (rateD j n) (rhythm j n*kTop j) (rhythm j n*lTop j) ≤
      Finite.Down.envelope j (topD j) n := by
  obtain ⟨ht,hd,hr,hu⟩ := coefficients j n
  have hh : rateS j n ≤ rateD j n := mul_le_mul_of_nonneg_left hd (rhythm_nn j n)
  simp only [rootFee,shiftFee,max_eq_right hh,Finite.Down.envelope,← ht]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right hr (rhythm_nn j n))
    unfold rateS rateD price rootBill a b
    exact le_of_eq (by ring)
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (rhythm_nn j n))
  unfold rateS rateD price deletedBill insideBill bondBill a b
  exact le_of_eq (by ring)

end Rapid

end C710.NoBLE.Directed.Spatial.Cut.Strip
