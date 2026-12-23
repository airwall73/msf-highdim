module

public import Insertion.SpanValues

@[expose] public section


/-! M15–M16, line 1569. Charge the visit at the source and at the
base of the double line. Translate the latter before removing zero. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

theorem mass_at (h : Zone p j) {A : Finset Point} {a : Point} (ha : a ∉ A) :
    ∑ u ∈ A, X p root (u-a) ≤ Finite.lowZero j 0 := by
  have hs : 0 ∉ A.map (Equiv.subRight a).toEmbedding := by
    intro ht
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp ht
    exact ha ((show x = a from sub_eq_zero.mp he) ▸ hx)
  simpa only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply] using double_mass h hs

theorem moment_at (h : Zone p j) (A : Finset Point) (a : Point) :
    ∑ u ∈ A, X p root (u-a) * R (u-a) ≤ tD j := by
  simpa only [sub_self,R_zero,mul_zero,add_zero] using shift_double h A a a

theorem return_sum (h : Zone p j) (A : Finset Point) (a : Point) {m : ℝ}
    (hm : ∑ u ∈ A, X p root (u-a) ≤ m) :
    ∑ u ∈ A, X p root (u-a) * service p j (u-a) 0 ≤ returnRate j m := by
  have ht (u : Point) : X p root (u-a) * service p j (u-a) 0 ≤
      X p root (u-a) * onBase j +
        (2 * (X p root (u-a)*R (u-a)) + X p root (u-a)/2)*onMove j :=
    (mul_le_mul_of_nonneg_left (service_same h (u-a))
      (show 0 ≤ X p root (u-a) from measureReal_nonneg)).trans_eq (by ring)
  apply (sum_le_sum fun u _ => ht u).trans
  simp only [sum_add_distrib,← sum_mul,← mul_sum,← sum_div]
  exact add_le_add (mul_le_mul_of_nonneg_right hm (onBase_nn h))
    (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (moment_at h A a) (by norm_num : (0:ℝ) ≤ 2))
      (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 2))) (onMove_nn h))

theorem initial_sum (h : Zone p j) (hw : avgBound p j) {A : Finset Point} {a : Point}
    (ha : a ∉ A) :
    ∑ u ∈ A, X p root (u-a) * service p j 0 (u-a) ≤ initialRate j := by
  have ht (u : Point) (hu : u ∈ A) : X p root (u-a) * service p j 0 (u-a) ≤
      X p root (u-a) * offBase j +
        ((X p root (u-a)*R (u-a) + X p root (u-a))/2)*offMove j := by
    have he : u ≠ a := fun e => ha (e ▸ hu)
    exact (mul_le_mul_of_nonneg_left (service_start h hw (sub_ne_zero.mpr he))
      (show 0 ≤ X p root (u-a) from measureReal_nonneg)).trans_eq (by ring)
  apply (sum_le_sum ht).trans
  simp only [sum_add_distrib,← sum_mul,← sum_div]
  have hm := mass_at h ha
  exact add_le_add (mul_le_mul_of_nonneg_right hm (offBase_nn h hw))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add (moment_at h A a) hm)
      (by norm_num : (0:ℝ) ≤ 2)) (offMove_nn h hw))

theorem root_point (h : Zone p j) {u : Point} (hu : u ≠ 0) (z : Point) :
    pointPrice (visitLine p root 0 u) root.origin z * service p j (z-0) (u-z) ≤
      (if z = u then X p root (u-0) * service p j (u-0) 0 else 0) +
      (if z = 0 then X p root (u-0) * service p j 0 (u-0) else 0) +
      loopPrice p 0 u z * service p j (z-0) (u-z) := by
  have hx : root.origin = 0 := rfl
  have he : visitLine p root 0 u = twinLine p 0 u := ite_eq_left rfl
  rw [he,hx]
  have hn := mul_nonneg (loop_nn p 0 u z) (service_nn h (z-0) (u-z))
  by_cases hz : z = u
  · apply le_trans _ (le_add_of_nonneg_right hn)
    subst z
    rw [ite_eq_left rfl,ite_eq_right hu,add_zero,sub_self,pointPrice]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by
      rw [ite_eq_right hu]; exact min_le_left _ _)) (service_nn h _ _)
  by_cases ha : z = 0
  · apply le_trans _ (le_add_of_nonneg_right hn)
    subst z
    rw [ite_eq_right (Ne.symm hu),ite_eq_left rfl,zero_add,sub_self,pointPrice]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by
      rw [ite_eq_left rfl]; exact le_rfl)) (service_nn h _ _)
  rw [ite_eq_right hz,ite_eq_right ha,zero_add,zero_add,pointPrice]
  exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by
    rw [ite_eq_right ha]; exact twin_open p ha hz hu)) (service_nn h _ _)

end C710.NoBLE.Directed.Spatial.Cut.Strip
