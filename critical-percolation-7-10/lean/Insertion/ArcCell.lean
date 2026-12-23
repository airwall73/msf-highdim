module

public import Insertion.ArcWeight

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). When summing the split triangle, isolate the sole site where the shorter weighted estimate cannot be used. -/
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

namespace Arc
open Local
open Toll (open_join)

def extra (j : Fin 6) := 2*(fullCap j - slim j)*(161/1000)
theorem extra_nn (j : Fin 6) : 0 ≤ extra j := by
  fin_cases j <;> norm_num [extra,slim,fullCap,zMax,openCap,avgCap,Continuation.initial,Continuation.limits]

theorem low (h : Zone p j) (hw : avgBound p j) (C : Finset Point) (o w g b r z : Point) (hb : b ≠ r-z) :
    ∑ c ∈ C, cell p j o w g b c r z ≤
      2*front j o w*reduced p 2 (b-(r-z)) + 2*slim j*shell p o w b := by
  have heq : b+z ≠ r := fun he => hb (eq_sub_iff_add_eq.mpr he)
  let f := fun c => puncture p (c-r)*puncture p (c-(b+z))
  let L := fun c => chargeSide g w b (c-r) (c-z)
  have he (c) : cell p j o w g b c r z = 2*front j o w * f c +
      2*(f c*L c)*shell p o w b := by
    unfold cell cap f L
    ring
  have hu : ∑ c ∈ C, f c*L c ≤ slim j := by
    by_cases ha : g = w
    · simpa only [f,L,chargeSide,ha,ite_true] using shifted h hw C r (b+z) heq
    apply le_trans _ (shifted h hw C (b+z) r heq.symm)
    refine sum_le_sum fun c _ => ?_
    simp only [f,L,chargeSide,ite_eq_right ha,show c-z-b=c-(b+z) by abel]
    exact le_of_eq (by ring)
  have hv : ∑ c ∈ C, f c ≤ reduced p 2 (b-(r-z)) := by
    rw [show b-(r-z) = b+z-r by abel]
    exact open_join h C r (b+z)
  simp only [he,sum_add_distrib,← sum_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hv (front_pos j o w),mul_le_mul_of_nonneg_right hu (shell_nn p o w b)]

theorem charge (h : Zone p j) (hw : avgBound p j) (C : Finset Point) (o w g b r z : Point) :
    ∑ c ∈ C, cell p j o w g b c r z ≤
      (2*front j o w*reduced p 2 (b-(r-z)) + 2*slim j*shell p o w b) +
        (if b = r-z then extra j else 0) := by
  split
  · apply (cell_sum h C o w g b r z).trans
    have ht : slim j ≤ fullCap j := by
      fin_cases j <;> norm_num [slim,fullCap,zMax,openCap,avgCap,Continuation.initial,Continuation.limits]
    unfold extra
    linarith only [mul_le_mul_of_nonneg_left (uniform h o w b) (sub_nonneg.mpr ht)]
  rw [add_zero]
  exact low h hw C o w g b r z (by assumption)

theorem total (h : Zone p j) (hw : avgBound p j) (B C : Finset Point) (o w g r z : Point)
    {F : Test} {m u v : ℝ} (hf : 0 ≤ F) (hm : F (r-z) ≤ m)
    (hu : ∑ b ∈ B, F b * reduced p 2 (b-(r-z)) ≤ u) (hv : ∑ b ∈ B, F b * shell p o w b ≤ v) :
    ∑ b ∈ B, ∑ c ∈ C, F b * cell p j o w g b c r z ≤
      2*front j o w*u + 2*slim j*v + m*extra j := by
  simp only [← mul_sum]
  apply (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (charge h hw C o w g b r z) (hf b)).trans
  simp only [mul_add,mul_left_comm (F _) (2*front j o w),
    mul_left_comm (F _) (2*slim j),sum_add_distrib,← mul_sum]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu
    (mul_nonneg (by norm_num) (front_pos _ _ _))) (mul_le_mul_of_nonneg_left hv
    (mul_nonneg (by norm_num) (slim_nn _)))) ?_
  have he := extra_nn j
  by_cases hx : r-z ∈ B
  · rw [sum_eq_single_of_mem (r-z) hx (fun b _ hb => by rw [ite_eq_right hb,mul_zero]),ite_eq_left (rfl : r-z = r-z)]
    exact mul_le_mul_of_nonneg_right hm he
  rw [sum_eq_zero fun b hb => by rw [ite_eq_right (show b ≠ r-z from fun ht => hx (ht ▸ hb)),mul_zero]]
  exact mul_nonneg ((hf _).trans hm) he

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
