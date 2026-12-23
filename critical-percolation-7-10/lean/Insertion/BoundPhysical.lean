module

public import Insertion.BoundMass

@[expose] public section


/-! M14 (1558–1569). The two physical first-order mass estimates. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open Filter

def MassOne (hp : p < pc nnSteps) (j : Fin 6) : Prop := ∀ s : Finset Point,
    (∑ x ∈ s, |(actual hp 1).xi.fn x| * 1) ≤ Finite.lowOne j 0 ∧
    (∑ x ∈ s, |((actual hp 1).directed firstDir).fn x| * 1) ≤ Finite.lowOne j 1

theorem residual_mass (h : Zone p j) (hw : pinned p j) (s : Finset Point) :
    (∑ y ∈ s, away p y) ≤ reserve j 0 ∧
    (∑ y ∈ s, future p 1 (start firstDir) y) ≤ reserve j 1 := by
  have ht (δ : ℝ) (hd : 0 < δ) :
      (∑ y ∈ s, away p y) < reserve j 0 + δ ∧
      (∑ y ∈ s, future p 1 (start firstDir) y) < reserve j 1 + δ := by
    obtain ⟨A,hA,hB⟩ := (residual_products h.sub h.half s (fun _ => 1)
      (fun _ => zero_le_one) hd).exists
    simp only [mul_one] at hA hB
    exact ⟨hA.trans_le (add_le_add (root_product_mass h A s) le_rfl),
      hB.trans_le (add_le_add (branch_product_mass h hw A s) le_rfl)⟩
  constructor
  · by_contra! hh
    linarith only [(ht _ (sub_pos.mpr hh)).1]
  by_contra! hh
  linarith only [(ht _ (sub_pos.mpr hh)).2]

theorem mass_one (h : Zone p j) (hw : pinned p j) (hb : balances h.sub j) :
    MassOne h.sub j := by
  intro s
  obtain ⟨a,b,_⟩ := hb s
  obtain ⟨ha,hb⟩ := residual_mass h hw s
  exact ⟨by linarith only [a,ha],by linarith only [b,hb]⟩

theorem mass_start : MassOne NoSquare.start_below 0 :=
  mass_one Zone.start pin_start balance_start

theorem mass_row {i : Fin 5} (h : Continuation.OnRow i p) (s : Continuation.Segment i p) :
    MassOne h.2.2 i.succ := mass_one (Zone.row h s) (pin_row h s) (balance_row h s)

end C710.NoBLE.Directed.Spatial.Cut.Strip
