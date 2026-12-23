module

public import Insertion.BoundFront

@[expose] public section


/-! M14, lines 1558–1569. The marked double connection costs
one copy at either endpoint and a punctured triangle elsewhere. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

theorem cut_fee {Z : Finset Point} {f : Point → ℝ} {u : Point} {a b : ℝ}
    (ha : 0 ≤ a) (hu : f u ≤ a)
    (hb : ∀ t : Finset Point, t ⊆ Z → u ∉ t → ∑ z ∈ t, f z ≤ b) :
    ∑ z ∈ Z, f z * fee u z ≤ a*sameFee + b*otherFee := by
  have ht (t : Finset Point) (hs : t ⊆ Z) (h : u ∉ t) : ∑ z ∈ t, f z * fee u z ≤ b*otherFee := by
    have hh (z) (hz : z ∈ t) : fee u z = otherFee :=
      by rw [fee,ite_eq_right (show z ≠ u from fun he => h (he ▸ hz))]
    rw [sum_congr rfl (g:=fun z => f z * otherFee) (fun z hz => by rw [hh z hz]),← sum_mul]
    exact mul_le_mul_of_nonneg_right (hb t hs h) (by norm_num [otherFee])
  by_cases hz : u ∈ Z
  · rw [← sum_erase_add _ _ hz,add_comm,fee,ite_eq_left rfl]
    exact add_le_add (mul_le_mul_of_nonneg_right hu (by norm_num [sameFee]))
      (ht _ (erase_subset _ _) (notMem_erase _ _))
  exact (ht _ (Subset.refl _) hz).trans (le_add_of_nonneg_left (mul_nonneg ha (by norm_num [sameFee])))

theorem atom_total (s : Finset Point) (x : Point) {a : ℝ} (ha : 0 ≤ a) :
    ∑ z ∈ s, (if z = x then a else 0) ≤ a := by
  rw [sum_ite_eq']
  split
  · exact le_rfl
  exact ha

theorem twin_open (p : unitInterval) {a u z : Point} (ha : z ≠ a) (hu : z ≠ u)
    (he : u ≠ a) : (twinLine p a u).marked z ≤ loopPrice p a u z :=
  (min_le_right _ _).trans (mul_le_mul (mul_le_mul (restrict_open _ _ ha.symm)
    (restrict_open _ _ hu) (res_nn _ _ _ _) (puncture_nn _ _))
    (restrict_open _ _ he.symm) (res_nn _ _ _ _)
    (mul_nonneg (puncture_nn _ _) (puncture_nn _ _)))

theorem root_price (p : unitInterval) {u : Point} (hu : u ≠ 0) (Z : Finset Point) :
    ∑ z ∈ Z, pointPrice (visitLine p root 0 u) root.origin z * fee u z ≤
      X p root u * sameFee +
        (X p root u + ∑ z ∈ Z, loopPrice p 0 u z) * otherFee := by
  have he : visitLine p root 0 u = twinLine p 0 u := ite_eq_left rfl
  rw [he]
  apply cut_fee measureReal_nonneg
  · have hx : root.origin = 0 := rfl
    simp only [pointPrice,hx,ite_eq_right hu,twinLine,sub_zero]
    exact (min_le_right _ _).trans (min_le_left _ _)
  intro t hs ht
  have hl (z : Point) (hz : z ∈ t) :
      pointPrice (twinLine p 0 u) root.origin z ≤
      (if z = 0 then X p root u else 0) + loopPrice p 0 u z := by
    have hx : root.origin = 0 := rfl
    apply (min_le_right _ _).trans
    rw [hx]
    split
    · simp only [twinLine,sub_zero]
      exact le_add_of_nonneg_right (loop_nn _ _ _ _)
    rename_i he'
    rw [zero_add]
    exact twin_open p he' (fun hh => ht (hh ▸ hz)) hu
  apply (sum_le_sum hl).trans
  rw [sum_add_distrib]
  exact add_le_add (atom_total _ _ measureReal_nonneg)
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => loop_nn _ _ _ _))

end C710.NoBLE.Directed.Spatial.Cut.Strip
