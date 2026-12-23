module

public import Insertion.TrackMove

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Pass finite inequalities first in the attachment site and then in the branching site. -/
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

abbrev Windows := Finset Point → Finset Point → ℝ

def Below (a : ℝ) (f : Windows) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ᶠ Z in atTop, a ≤ f K Z + ε

namespace Below

variable {a b : ℝ} {f g : Windows}

theorem of_le (ha : ∀ K Z, a ≤ f K Z) : Below a f :=
  fun _ he => Eventually.of_forall fun K => Eventually.of_forall fun Z =>
    (ha K Z).trans (le_add_of_nonneg_right he.le)

theorem trans (ha : Below a f) (hb : ∀ K Z, f K Z ≤ g K Z) : Below a g := by
  intro ε he
  filter_upwards [ha ε he] with K hK
  filter_upwards [hK] with Z hZ
  exact hZ.trans (add_le_add (hb K Z) le_rfl)

theorem upper (ha : Below a f) (hb : ∀ K Z, f K Z ≤ b) : a ≤ b := by
  by_contra! hlt
  obtain ⟨K,hK⟩ := (ha _ (half_pos (sub_pos.mpr hlt))).exists
  obtain ⟨Z,hZ⟩ := hK.exists
  linarith only [hlt,hZ,hb K Z]

theorem weaken (ha : Below a f) (hb : b ≤ a) : Below b f := by
  intro ε he
  filter_upwards [ha ε he] with K hK
  filter_upwards [hK] with Z hZ
  exact hb.trans hZ

theorem add (ha : Below a f) (hb : Below b g) :
    Below (a+b) (fun K Z => f K Z + g K Z) := by
  intro ε he
  filter_upwards [ha _ (half_pos he),hb _ (half_pos he)] with K hK hL
  filter_upwards [hK,hL] with Z hZ hY
  linarith only [hZ,hY]

theorem mul (ha : Below a f) (hb : 0 ≤ b) :
    Below (b*a) (fun K Z => b*f K Z) := by
  rcases hb.eq_or_lt with he|hp
  · subst b
    exact of_le fun K Z => by simp
  intro ε he
  filter_upwards [ha _ (div_pos he hp)] with K hK
  filter_upwards [hK] with Z hZ
  exact (mul_le_mul_of_nonneg_left hZ hb).trans_eq (by rw [mul_add,mul_div_cancel₀ _ hp.ne'])

theorem half (ha : Below a f) : Below (a/2) (fun K Z => f K Z/2) := by
  intro ε he
  filter_upwards [ha _ (mul_pos (by norm_num : (0:ℝ) < 2) he)] with K hK
  filter_upwards [hK] with Z hZ
  linarith only [hZ]

theorem sum {α : Type} {t : Finset α} {x : α → ℝ} {w : α → Windows}
    (ht : ∀ i ∈ t, Below (x i) (w i)) :
    Below (∑ i ∈ t, x i) (fun K Z => ∑ i ∈ t, w i K Z) := by
  induction t using Finset.induction_on with
  | empty => exact of_le fun K Z => by simp
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact (ht i (mem_insert_self _ _)).add (ih fun k hk => ht k (mem_insert_of_mem hk))

theorem outer {x : Finset Point → ℝ} (ha : Tendsto x atTop (𝓝 a))
    (hf : ∀ K, Below (x K) (fun _ Z => f K Z)) : Below a f := by
  intro ε he
  filter_upwards [ha.eventually (lt_mem_nhds (show a-ε/2 < a by linarith))] with K hK
  obtain ⟨_,hl⟩ := (hf K _ (half_pos he)).exists
  filter_upwards [hl] with Z hZ
  change a-ε/2 < x K at hK
  linarith only [hZ,hK]

theorem inner {x : Finset Point → ℝ} (ha : Tendsto x atTop (𝓝 a))
    (hf : ∀ K Z, x Z ≤ f K Z) : Below a f := by
  intro ε he
  apply Eventually.of_forall
  intro K
  filter_upwards [ha.eventually (lt_mem_nhds (show a-ε < a by linarith))] with Z hZ
  change a-ε < x Z at hZ
  linarith only [hZ,hf K Z]

end Below

end C710.NoBLE.Directed.Spatial.Cut.Strip
