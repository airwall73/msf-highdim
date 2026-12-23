module

public import Insertion.FixedPrices

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The visits in the original two sufficient tests satisfy their target bounds on small truncations. The proof of THM is independent of this restriction. -/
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

namespace Fixed
open Factors
variable {A : Finset Point} {H : Feed} {s d c : ℝ} {n : ℕ}

theorem trim_impulse (p : unitInterval) (A : Finset Point) (H : Feed) (g : Point)
    (K Z : Finset Point) :
    impulse p A (trim A H) g K Z = impulse p A H g K Z := by
  have he (q : Node) (r u : Point) (hu : u ∈ A) (e : MarkPrice) :
      lineToll p A (trim A H) g q r u e Z = lineToll p A H g q r u e Z := by
    simp only [lineToll,oldToll,previous,toll,visit,arrive,trim,ite_eq_left hu]
  funext i r a
  rw [impulse,impulse]
  split
  · rfl
  congr 1
  · unfold jointToll
    exact sum_congr rfl fun u hu => he _ _ u hu _
  apply congrArg (fun x : ℝ => x / 2)
  unfold branchToll
  refine sum_congr rfl fun t _ => sum_congr rfl fun u hu => ?_
  simp only [forkToll,he _ _ _ hu]

theorem bound (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (q : Response p A H s d c) (hz : ∀ i u, H i u u = 0) (hn : A.card ≤ n+1)
    {r w g : Point} (hg : g = r ∨ g = w) (K Z : Finset Point) (B : Config) :
    visit p A (impulse p A H g K Z) B r w ≤ budget j n c := by
  obtain ⟨e⟩ := spread h q hz hn
  have ht : 0 ≤ trim A H := fun i u b => ite_nonneg (q.nn i u b) le_rfl
  rw [← trim_impulse p A H g K Z]
  apply (Clear.estimate e h hr ha hg ht K Z B).trans
  split
  · exact le_max_left _ _
  exact le_max_right _ _

theorem no_loop (p : unitInterval) (v : Factors) (i : Dir) (u : Point) :
    v.value p i u u = 0 := by simp [Factors.value,combineRows,limb]

theorem mass_bound (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j)
    (hn : A.card ≤ lastN j + 1) {r w g : Point} (hg : g = r ∨ g = w)
    (K Z : Finset Point) (B : Config) :
    visit p A (impulse p A (massEnd p j) g K Z) B r w ≤ 3/1000 := by
  rw [← last_value]
  exact (bound h hr ha (visit_costs h hw hr A (last_good j)) (no_loop _ _) hn hg K Z B).trans
    (prices j).1

theorem steady_bound (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j)
    (hn : A.card ≤ steadyN j + 1) {r w g : Point} (hg : g = r ∨ g = w)
    (K Z : Finset Point) (B : Config) :
    visit p A (impulse p A (steady p j) g K Z) B r w ≤ recurring j := by
  have hi : (Factors.initial j).Good := advance_good h hw hr (last_good j)
  exact (bound h hr ha (visit_costs h hw hr A hi) (no_loop _ _) hn hg K Z B).trans (prices j).2

end Fixed

end C710.NoBLE.Directed.Spatial.Cut.Strip
