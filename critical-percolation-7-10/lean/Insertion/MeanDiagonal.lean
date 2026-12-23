module

public import Insertion.MeanRows

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Evaluate the three arrival tests on each
of the four elementary functions. -/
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

def costPair (j : Fin 6) := 1785/10^5 + stepFee j 1 (82042/10^6)
def costCube (j : Fin 6) := 3302/10^5 + stepFee j 2 (174238/10^6) - 293/100000

theorem price_at_one (h : Zone p j) (hs : Strong p j) (A : Finset Point) :
    diagonal p A (limb p 1) (zMax*costPair j) := by
  apply diagonal_test h A (by decide)
  intro i
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (puncture_nn _ _) (reduced_nn _ _ _)))
  have hi := clean_increase h (n:=1) (by decide) (edge i)
  have hv := row_cost h hs (n:=3) (l:=2) (by decide) (by norm_num : (0:ℝ) ≤ 82042/10^6)
    ((c321 (Plaquette.ne_zero i)).trans (by norm_num [Finite.val]))
  norm_num [costPair,stepFee,zMax] at hi hv ⊢
  linarith only [hi,hv,(clean_edge i).1]

theorem price_at_two (h : Zone p j) (hs : Strong p j) (A : Finset Point) :
    diagonal p A (limb p 2) (zMax*costCube j) := by
  apply diagonal_test h A (by decide)
  intro i
  have he := mul_le_mul (puncture_edge_low h i) (open_zero_low h)
    (by norm_num [pTwo]) (puncture_nn p _)
  have hb : 293/100000 ≤ pTwo*(20*pTwo^2) := by norm_num [pTwo]
  have hi := clean_increase h (n:=2) (by decide) (edge i)
  have hv := row_cost h hs (n:=4) (l:=3) (by decide) (by norm_num : (0:ℝ) ≤ 174238/10^6)
    ((c431 (Plaquette.ne_zero i)).trans (by norm_num [Finite.val]))
  norm_num [costCube,stepFee,zMax] at hi hv ⊢
  linarith only [hi,hv,(clean_edge i).2,he,hb]

theorem mean_zero (h : Zone p j) (hr : Strong p j) (hw : pinned p j) (A : Finset Point) :
    TwoPrices p A (limb p 0) (coreMass j) (zMax*costP j) := by
  refine ⟨limb_nn _ _,diagonal_zero h hw A,?_⟩
  intro B u z hz
  have ht := sum_le_sum (s:=univ) fun i _ => limb_deleted h A B u z i
  rw [sum_add_distrib,sum_add_distrib,gain_total] at ht
  have ha := (adj_cost h hr (sub_ne_zero.mpr hz.symm)).2.2.2
  have hs := le_of_add_le_add_right (ht.trans ha)
  exact (mul_le_mul h.rate hs (sum_nonneg fun i _ => arrive_pos (limb_nn _ _) _ _ _ _ _ _)
    (by norm_num)).trans_eq (by unfold zMax; ring)

theorem mean_past_zero (h : Zone p j) (hr : Strong p j) (A : Finset Point) :
    past p A (limb p 0) (zMax*costU j) := by
  apply past_fee h A (limb_nn _ _) (n:=1) (by simp [limb]) _ (fun hx => (adj_cost h hr hx).1)
  intro i u b hb
  rw [limb,ite_eq_left (rfl : (0:ℕ) = 0),reduce_one]
  split
  · exact puncture_nn _ _
  rw [res_reverse]
  exact restrict_open _ _ hb

theorem mean_one (h : Zone p j) (hr : Strong p j) (A : Finset Point) :
    TwoPrices p A (limb p 1) (zMax*costPair j) (zMax*(costU j+costQ j)) :=
  price_open h (by decide) (price_at_one h hr A) (fun hx => (adj_cost h hr hx).1)
    (fun hx => (adj_cost h hr hx).2.1)

theorem mean_two (h : Zone p j) (hr : Strong p j) (A : Finset Point) :
    TwoPrices p A (limb p 2) (zMax*costCube j) (zMax*(costQ j+costC j)) :=
  price_open h (by decide) (price_at_two h hr A) (fun hx => (adj_cost h hr hx).2.1)
    (fun hx => (adj_cost h hr hx).2.2.1)

theorem mean_three (h : Zone p j) (hr : Strong p j) (A : Finset Point) :
    TwoPrices p A (limb p 3) (zMax*shortFour j) (zMax*(costC j+meanFour j)) :=
  price_open h (by decide) (price_three h hr A).same (fun hx => (adj_cost h hr hx).2.2.1)
    (fun hx => mean_four h hr hx)

end C710.NoBLE.Directed.Spatial.Cut.Strip
