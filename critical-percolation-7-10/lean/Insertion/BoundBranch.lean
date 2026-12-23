module

public import Insertion.BoundRoot
public import Insertion.BoundBond

@[expose] public section


/-! M14 (1558–1569). Directed first step. When the source is
the tip of the deleted bond the marked double-line product
still contains a return of length two. Include its full price. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def nonTip (p : unitInterval) (u : Point) := if u = east then 0 else X p root (u-east)
def interior (p : unitInterval) (u z : Point) :=
  if u = east then puncture p (z-east)^2 else loopPrice p east u z

theorem interior_nn (p : unitInterval) (u z : Point) : 0 ≤ interior p u z := by
  rw [interior]
  split
  · exact sq_nonneg _
  exact loop_nn _ _ _ _

theorem interior_bound (p : unitInterval) {u z : Point} (he : z ≠ east) (hu : z ≠ u) :
    (twinLine p east u).marked z ≤ interior p u z := by
  rw [interior]
  split
  · subst u
    apply (min_le_right _ _).trans
    apply (mul_le_of_le_one_right (mul_nonneg (res_nn _ _ _ _) (res_nn _ _ _ _))
      (res_unit _ _ _ _)).trans
    rw [res_reverse p ∅ z east,← sq]
    exact pow_le_pow_left₀ (res_nn _ _ _ _) (restrict_open _ _ he.symm) _
  exact twin_open p he hu (by assumption)

def firstMark (p : unitInterval) (u z : Point) :=
  pointPrice (visitLine p (start firstDir) east u) (start firstDir).origin z

theorem mark_cap (h : Zone p j) (u z : Point) :
    firstMark p u z ≤ u0 p * X p root (u-east) := by
  have he : east ≠ (start firstDir).origin := Plaquette.ne_zero firstDir
  rw [firstMark,visitLine,ite_eq_right he,← bond_detour h]
  apply (min_le_right _ _).trans
  split
  · exact le_rfl
  exact min_le_left _ _

theorem mark_other (h : Zone p j) {u z : Point} (hu : z ≠ u) :
    firstMark p u z ≤
      (if z = 0 then u0 p * X p root (u-east) else 0) +
      (if z = east then u0 p * nonTip p u else 0) +
      bondPair p z * X p root (u-east) + u0 p * interior p u z := by
  have hn : 0 ≤ u0 p := measureReal_nonneg
  have h₁ := mul_nonneg hn (interior_nn p u z)
  have h₂ := mul_nonneg (bond_nn p z) (show 0 ≤ X p root (u-east) from measureReal_nonneg)
  have he : east ≠ (start firstDir).origin := Plaquette.ne_zero firstDir
  by_cases h0 : z = 0
  · have h₃ : z ≠ east := by rw [h0]; exact (Plaquette.ne_zero firstDir).symm
    rw [ite_eq_left h0,ite_eq_right h₃,add_zero]
    exact (mark_cap h u z).trans ((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₁))
  rw [ite_eq_right h0,zero_add]
  by_cases ht : z = east
  · rw [ite_eq_left ht,nonTip,ite_eq_right (show u ≠ east from fun h' => hu (ht.trans h'.symm))]
    exact (mark_cap h u z).trans ((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₁))
  rw [ite_eq_right ht,zero_add,firstMark,visitLine,ite_eq_right he,bondPair,ite_eq_right (not_or.mpr ⟨h0,ht⟩)]
  apply (min_le_right _ _).trans
  rw [ite_eq_right (show z ≠ (start firstDir).origin from h0)]
  apply (min_le_right _ _).trans
  apply add_le_add le_rfl
  change restricted p bondBlock 0 east * (twinLine p east u).marked z ≤ _
  rw [bond_detour h]
  exact mul_le_mul_of_nonneg_left (interior_bound p ht hu) hn

def directedBill (p : unitInterval) (u : Point) (Z : Finset Point) :=
  u0 p * X p root (u-east) * sameFee +
    ((u0 p + 13/1000) * X p root (u-east) +
      u0 p * (nonTip p u + ∑ z ∈ Z, interior p u z)) * otherFee

theorem directed_price (h : Zone p j) (hw : pinned p j) (u : Point) (Z : Finset Point) :
    ∑ z ∈ Z, firstMark p u z * fee u z ≤ directedBill p u Z := by
  have hn : 0 ≤ u0 p := measureReal_nonneg
  have hd : 0 ≤ X p root (u-east) := measureReal_nonneg
  have ht : 0 ≤ nonTip p u := by rw [nonTip]; split; exact le_rfl; exact hd
  apply cut_fee (mul_nonneg hn hd) (mark_cap h _ _)
  intro t hs hh
  apply (sum_le_sum (s:=t) fun z hz => mark_other h (u:=u) (z:=z)
    (fun he => hh (he ▸ hz))).trans
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum]
  have he := mul_le_mul_of_nonneg_right (bond_total h hw t) hd
  have ha := atom_total t 0 (mul_nonneg hn hd)
  have hb := atom_total t east (mul_nonneg hn ht)
  have hc := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
    (fun z _ _ => interior_nn p u z)) hn
  linarith only [ha,hb,hc,he]

end C710.NoBLE.Directed.Spatial.Cut.Strip
