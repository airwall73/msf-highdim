module

public import Insertion.CostPlace

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Uniform weighted one-step prices over all finite boxes. These bounds will only be used at large orders. -/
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

variable {A : Finset Point} {H : Feed} {k l : ℝ} (q : SpreadCost p A H k l)

def chargeRate (k l : ℝ) := zMax * loose k l

include q in
theorem impulse_row (h : Zone p j) (hn : 0 ≤ H)
    (K Z : Finset Point) (B : Config) (r w g : Point) (i : Dir) (hg : g = r ∨ g = w) :
    (p:ℝ)*arrive p A (impulse p A H g K Z) B r w i ≤ chargeRate k l/20 := by
  have he : g = w ∨ R (next i r-g) ≤ 1 := by
    rcases hg with he|he
    · right
      rw [he,show next i r-r= -edge i by rw [next]; abel,R_neg]
      exact (show R (edge i) = 1 from Plaquette.unit_sq _).le
    exact .inl he
  let D := A.erase (next i r)
  have hf := fullCostRow_total q h he D (differences (K ∪ D) D)
    (differences A D) (differences Z D)
  have hi := impulse_nonneg h hn A g K Z
  have hs : arrive p A (impulse p A H g K Z) B r w i ≤ loose k l := by
    rw [leg_unfold]
    apply le_trans _ hf
    refine sum_le_sum fun a ha => ?_
    exact (mul_le_mul_of_nonneg_right (reach_T _ _ _ _) (hi i r a)).trans
      (frame_placed q h hn i r w g K Z D ha)
  exact (mul_le_mul h.rate hs (arrive_pos hi _ _ _ _ _ _) (by norm_num)).trans_eq
    (by unfold chargeRate zMax; ring)

include q in
theorem all_charges (h : Zone p j) (hn : 0 ≤ H) :
    Charges p A H (chargeRate k l) (chargeRate k l) (chargeRate k l) := by
  have ht (K Z B r w g) (hg : g = r ∨ g = w) :
      visit p A (impulse p A H g K Z) B r w ≤ chargeRate k l := by
    rw [visit,mul_sum]
    have he := sum_le_sum (s:=univ) fun i _ => impulse_row q h hn K Z B r w g i hg
    rw [sum_const,nsmul_eq_mul,dir_count] at he
    exact he.trans_eq (by ring)
  refine ⟨fun K Z B u i => impulse_row q h hn K Z B u u u i (.inl rfl),
    fun K Z B u z g _ => ht K Z B u z g,?_⟩
  intro K Z u z g hg
  exact (previous_le (impulse_nonneg h hn A g K Z) p A u z).trans (ht K Z ∅ u z g hg)

theorem charges_depth (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (A S : Finset Point) (n : ℕ) :
    let r := chargeRate (closePrice j n) (gapPrice j n)
    Charges p A (massAtEnd p A S n) r r r := by
  obtain ⟨hf⟩ := spread_mass h hw hr A S n
  exact all_charges hf h (massAtEnd_nn h A S n)

end C710.NoBLE.Directed.Spatial.Cut.Strip
