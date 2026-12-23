module

public import Insertion.Round18
public import Insertion.ChainHead

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Uniform one-step comparisons on
finite boxes suffice for all four physical sums, with the same boxes
for the initial rows and every subsequent insertion. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open Filter Continuation

theorem later_of_comparison (h : Zone p j)
    (hc : ∀ᶠ A in atTop, comparison p j A) : LaterPrices h.sub j := by
  intro n s
  have ht (δ : ℝ) (hd : 0 < δ) :
      (∑ y ∈ s, |(actual h.sub (n+2)).xi.fn y| * 1) < rate j n 0 + δ ∧
      (∑ y ∈ s, |((actual h.sub (n+2)).directed firstDir).fn y| * 1) < rate j n 1 + δ ∧
      (∑ y ∈ s, |(actual h.sub (n+2)).xi.fn y| * R y) < rate j n 2 + δ ∧
      (∑ y ∈ s, |((actual h.sub (n+2)).directed firstDir).fn y| * displaced firstDir y) <
        rate j n 3 + δ := by
    obtain ⟨A,⟨hu,hv,hw,hx⟩,ha,hz⟩ := ((finite_prices h.sub h.half (n+1) s firstDir hd).and
      (hc.and (eventually_ge_atTop ({0} : Finset Point)))).exists
    obtain ⟨a,b,c,d⟩ := four_costs h (hz (mem_singleton_self _)) ha n s
    exact ⟨hu.trans_le (add_le_add a le_rfl),hv.trans_le (add_le_add b le_rfl),
      hw.trans_le (add_le_add c le_rfl),hx.trans_le (add_le_add d le_rfl)⟩
  have squeeze {a b : ℝ} (hb : ∀ δ, 0 < δ → a < b + δ) : a ≤ b := by
    by_contra! hn
    linarith only [hb _ (sub_pos.mpr hn)]
  exact ⟨squeeze (fun _ hd => (ht _ hd).1),squeeze (fun _ hd => (ht _ hd).2.1),
    squeeze (fun _ hd => (ht _ hd).2.2.1),squeeze (fun _ hd => (ht _ hd).2.2.2)⟩

theorem comparison_suffices :
    ((∀ᶠ A in atTop, comparison StartingPoint.start 0 A) ∧
      ∀ i, Earlier i → ∀ p, OnRow i p → Segment i p → ∀ᶠ A in atTop, comparison p i.succ A) →
    EventEstimates := by
  rintro ⟨a,b⟩
  exact event_estimates_iff_later.mpr ⟨later_of_comparison Zone.start a,
    fun i hi p h s => later_of_comparison (Zone.row h s) (b i hi p h s)⟩

end C710.NoBLE.Directed.Spatial.Cut.Strip
