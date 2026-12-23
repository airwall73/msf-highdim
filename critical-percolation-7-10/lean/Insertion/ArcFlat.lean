module

public import Insertion.ArcJoint
public import Insertion.ArcSquare

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). An old site with a nonzero shift uses the unshifted folded average. At the pivot the whole old charge vanishes. -/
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
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

def carried (k : ℝ) (r w : Point) := if r = w then 0 else k

def previousBill (j : Fin 6) (r w : Point) (k l : ℝ) :=
  1009/1000 * carried k r w * avgCap j + (k+l)*(91/1000)*front j r w +
    (27/1000*carried k r w+k*fullCap j+l*slim j)*(28/1000)

theorem old_cap (h : Zone p j) (ha : avgBound p j) (hg : g = r ∨ g = w)
    (A : Finset Point) (hk : 0 ≤ k) :
    owed k r g ≤ carried k r w ∧
    owed k r g * (∑ i, ∑ a ∈ active A r i, T p (a-w)*puncture p (a-next i r)*R (a-g)) ≤
      20*carried k r w * avgCap j := by
  by_cases he : g = r
  · have ht : 0 ≤ carried k r w := ite_nonneg le_rfl hk
    rw [owed,ite_eq_left he,zero_mul]
    exact ⟨ht,mul_nonneg (mul_nonneg (by norm_num) ht) (avg_nn j)⟩
  have hw := hg.resolve_left he
  subst g
  have hx : r-w-(0:Point) ≠ 0 := by simpa using (sub_ne_zero.mpr (Ne.symm he))
  rw [owed,ite_eq_right he,carried,ite_eq_right (Ne.symm he)]
  refine ⟨le_rfl,?_⟩
  apply le_trans _ ((mul_le_mul_of_nonneg_left (cheap h ha A hx) hk).trans_eq (by ring))
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun a _ => ?_) hk
  simp only [Strip.joint,add_zero]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (puncture_le _ _) (T_nn _ _)) (R_nn _)

theorem old_sum (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (hg : g = r ∨ g = w) (A : Finset Point) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    ∑ i, ∑ a ∈ active A r i, T p (a-w)*puncture p (a-next i r)*flatCost j k l r g a ≤
      20*previousBill j r w k l := by
  have hs : ∑ i, ∑ a ∈ active A r i, T p (a-w)*puncture p (a-next i r)*R (a-g) ≤
      20*front j r w := by
    apply le_trans _ (Local.square h ha hg A 0)
    simp only [lead,ite_self,add_zero,Strip.joint]
    exact sum_le_sum fun i _ => sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (puncture_le _ _) (T_nn _ _)) (R_nn _)
  have ht := bridge_flat h hr (active A r) r w (by simp [active])
  obtain ⟨hh,hu⟩ := old_cap h ha hg A hk
  let d := 1009/1000*owed k r g + (k+l)*(91/1000)
  let e := 27/1000*owed k r g+k*fullCap j+l*slim j
  have he : 0 ≤ e := by
    have h₁ := full_nn j
    have h₂ := slim_nn j
    have hw : 0 ≤ owed k r g := ite_nonneg le_rfl hk
    unfold e
    positivity
  change (∑ i, ∑ a ∈ active A r i, T p (a-w)*puncture p (a-next i r)*(d*R (a-g)+e)) ≤ _
  simp only [mul_add,sum_add_distrib,mul_left_comm (T _ _ * puncture _ _) d,← mul_sum,← sum_mul]
  unfold previousBill d
  have hx := mul_le_mul_of_nonneg_right ht he
  unfold e at *
  linarith only [mul_le_mul_of_nonneg_left hs (add_nonneg hk hl),hx,hu,hh]

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
