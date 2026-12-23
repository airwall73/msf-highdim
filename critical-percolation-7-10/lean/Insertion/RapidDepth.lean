module

public import Insertion.RapidCycle
public import Insertion.RapidSpread

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Induct with the smaller accumulated charge at every update. -/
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
open Arc (s0)
open Factors

def incrementAt (j : Fin 6) (n : ℕ) := (n:ℝ)*(adder j/105)
def price (j : Fin 6) (n : ℕ) (a b : ℝ) := rhythm j n * (a + incrementAt j n * b)

def rateS (j : Fin 6) (n : ℕ) := price j n (s0 j) (ss j)
def rateD (j : Fin 6) (n : ℕ) := price j n (originD j) (dd j)
def rateC (j : Fin 6) (n : ℕ) := price j n (originC j) (cc j)

set_option maxHeartbeats 3000000 in
theorem affine (j : Fin 6) (n : ℕ) :
    let v := fine_fromPrices j (rateS j n) (rateD j n) (rateC j n)
    v.meet j = price j n ((baseline j).meet j) ((force j).meet j) ∧
    v.apart j = price j n ((baseline j).apart j) ((force j).apart j) ∧
    v.pastPrice j = price j n ((baseline j).pastPrice j) ((force j).pastPrice j) := by
  simp only [baseline,force,rateS,rateD,rateC,price,fine_fromPrices,meet,apart,pastPrice,
    commonBase,fine_splitBase]
  exact ⟨by ring,by ring,by ring⟩

theorem propagate {a b c x y : ℝ} (ha : a+c ≤ tempo j*(x + adder j/105*y))
    (hb : b ≤ tempo j*y) (n : ℕ) :
    price j n a b + rhythm j n*c ≤ price j (n+1) x y := by
  have he : 0 ≤ incrementAt j n := by
    have ht : 0 ≤ adder j := by fin_cases j <;> norm_num [adder]
    unfold incrementAt
    positivity
  unfold price
  rw [rhythm_next,show incrementAt j (n+1) = incrementAt j n + adder j/105 by
    unfold incrementAt; rw [Nat.cast_succ]; ring]
  linarith only [mul_le_mul_of_nonneg_left ha (rhythm_nn j n),
    mul_le_mul_of_nonneg_left hb (mul_nonneg (rhythm_nn j n) he)]

end Rapid

namespace Rapid
open Arc (s0)
open Factors

theorem inductive_bound (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (A S : Finset Point) (n : ℕ) :
    Travel p A S (n+1) (rateS j n) (rateD j n) (rateC j n) ∧
    atPivot p A S (n+1) (rateS j n) := by
  induction n with
  | zero =>
    have hi := Arc.visits h hr ha (fun D E => spread_mass h hw hr D E 0) le_rfl le_rfl A S
    obtain ⟨a,b,c⟩ := Arc.entry_table j
    obtain ⟨hd,hc⟩ := starts_fit j
    simp only [rateS,rateD,rateC,price,rhythm,pow_zero,incrementAt,Nat.cast_zero,
      zero_mul,add_zero,one_mul]
    exact (Arc.terminal_visit h hw ha hr A S).1.fine_push h hw hr hi a (b.trans hd) (c.trans hc)
  | succ n ih =>
    obtain ⟨a,b,c⟩ := next_table j
    obtain ⟨x,y,z⟩ := fine_contract j
    have ht := affine j n
    dsimp only at ht
    have hi := Arc.visits (k:=rhythm j n*kTop j) (l:=rhythm j n*lTop j)
      h hr ha (fun D E => ready h hw hr D E n)
      (Arc.by_scale _ _ _ _ _ _).le (Arc.by_scale _ _ _ _ _ _).le A S
    apply ih.1.fine_push h hw hr hi
    · rw [ht.1]
      exact propagate a x n
    · rw [ht.2.1]
      exact propagate b y n
    rw [ht.2.2]
    exact propagate c z n

end Rapid

end C710.NoBLE.Directed.Spatial.Cut.Strip
