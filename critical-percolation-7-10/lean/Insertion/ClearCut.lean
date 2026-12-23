module

public import Insertion.ClearVisit
public import Insertion.ClearPoly
public import Insertion.ClearInitial
public import Insertion.ClearSecond

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Use the improved bound from the second step, settle the remaining orders and conclude the physical comparisons. -/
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

namespace Clear
open Factors
open Rapid (kTop lTop)

theorem inductive_bound (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (A S : Finset Point) (n : ℕ) (hn : 1 ≤ n) :
    Travel p A S (n+1) (rateS j n) (rateD j n) (rateC j n) ∧
    atPivot p A S (n+1) (rateS j n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hi := visits h hr ha (fun D E => spread_mass h hw hr D E 0) le_rfl le_rfl A S
    obtain ⟨a,b,c⟩ := begin_table j
    have ht := (Arc.terminal_visit h hw ha hr A S).1.fine_push h hw hr hi a b c
    obtain ⟨u,v,w⟩ := second_table j
    have hh := by_mass h hw hr ha A S 0
    simp only [rhythm,pow_zero,one_mul] at hh
    simp only [rateS,rateD,rateC,price,rhythm,pow_one,incrementAt,Nat.cast_one,one_mul]
    exact ht.1.fine_push h hw hr hh u v w
  | succ n _ ih =>
    obtain ⟨a,b,c⟩ := next_table j
    obtain ⟨x,y,z⟩ := fine_contract j
    have ht := affine j n
    dsimp only at ht
    apply ih.1.fine_push h hw hr (by_mass h hw hr ha A S n)
    · rw [ht.1]
      exact propagate a x n
    · rw [ht.2.1]
      exact propagate b y n
    rw [ht.2.2]
    exact propagate c z n

open Filter Topology
open Rapid (primary direct target ready pivot_mass)
variable {A : Finset Point}

theorem physical (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (hz : 0 ∈ A) (S : Finset Point) {n : ℕ} (hn : 1 ≤ n) (hc : Finite.Down.clears j n = true) :
    (∑ y ∈ S, rootCost p A (n+1) y * R y) ≤ rate j n 2 ∧
    (∑ y ∈ S, directedCost p A (n+1) firstDir y * displaced firstDir y) ≤ rate j n 3 := by
  obtain ⟨ht,hp⟩ := inductive_bound h hw hr ha A S n hn
  obtain ⟨hm⟩ := ready h hw hr A S n
  have hx := primary h ht hz hm
  have hy := direct ht h hw hz hp hm (pivot_mass h hw hr A S n _)
  obtain ⟨ha,hb⟩ := dominate j n
  obtain ⟨hu,hv⟩ := Finite.Down.both_new j hc
  refine ⟨hx.trans (ha.trans hu),?_⟩
  apply (target (direct_nn_row h) A S n east (direct_as_transfer h hz (n+1))).trans
  exact (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (n:ℝ)+2+1/3)).trans (hb.trans hv)

theorem order (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j)
    {n : ℕ} (hn : 1 ≤ n) (hc : Finite.Down.clears j n = true) : TraceAt h.sub j n := by
  have ha' := ha
  intro S
  have hb (δ : ℝ) (hd : 0 < δ) :
      (∑ y ∈ S, |(actual h.sub (n+2)).xi.fn y| * R y) < rate j n 2 + δ ∧
      (∑ y ∈ S, |((actual h.sub (n+2)).directed firstDir).fn y| * displaced firstDir y) <
        rate j n 3 + δ := by
    obtain ⟨A,⟨_,_,hu,hv⟩,ha⟩ := ((finite_prices h.sub h.half (n+1) S firstDir hd).and
      (eventually_ge_atTop ({0} : Finset Point))).exists
    have hz := ha (mem_singleton_self 0)
    obtain ⟨a,b⟩ := physical h hw hr ha' hz S hn hc
    exact ⟨hu.trans_le (add_le_add a le_rfl),hv.trans_le (add_le_add b le_rfl)⟩
  constructor
  · change (∑ y ∈ S, |(actual h.sub (n+2)).xi.fn y| * R y) ≤ _
    by_contra! hh
    linarith only [(hb _ (sub_pos.mpr hh)).1]
  by_contra! hh
  linarith only [(hb _ (sub_pos.mpr hh)).2]


end Clear

end C710.NoBLE.Directed.Spatial.Cut.Strip

namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Continuation Lace Percolation Continuation.Derivative Strip

theorem event_estimates : EventEstimates := by
  apply event_estimates_iff_rapid.mpr
  intro i _ p h s n hn
  have hv : 1 ≤ n := by fin_cases i <;> simp [Rapid.positions] at hn <;> omega
  exact Clear.order (Zone.row h s) (pin_row h s) (strong_row h s) (avg_row h s) hv
    (Finite.Down.finished _ hn)

end C710.NoBLE.Directed.Spatial.Cut
