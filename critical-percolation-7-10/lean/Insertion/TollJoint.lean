module

public import Insertion.TollMarked

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Control the entire common contribution including the previous site, with outer and inner terms separated. -/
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

namespace Toll
variable {A : Finset Point} {H : Feed} {k l : ℝ}

variable (q : SpreadCost p A H k l)

def ordinary (k l : ℝ) (g a : Point) :=
  (1009/1000*k + (k+l)*(182/1000))*R (a-g) + (27/1000*k + (k+l)*(28/100))

theorem ordinary_nn (hk : 0 ≤ k) (hl : 0 ≤ l) (g a : Point) : 0 ≤ ordinary k l g a := by
  have ht : 0 ≤ R (a-g) := R_nn _
  unfold ordinary
  positivity

include q in
theorem old_total (h : Zone p j) (hn : 0 ≤ H) (g r a : Point) :
    ∑ u ∈ A, X p root (u-a)*oldToll p A H g u r ≤ (27/1000 + 1009/1000*R (a-g))*k := by
  apply (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (old_cost q hn g u r)
    (show 0 ≤ X p root (u-a) from measureReal_nonneg)).trans
  simp only [← mul_assoc,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ q.k0
  apply (shift_double h A a g).trans
  exact add_le_add (quote_prices j).1 (mul_le_mul_of_nonneg_right
    ((add_le_add (le_refl 1) (global_prices j).1).trans_eq (by norm_num)) (R_nn _))

theorem path_place (o : Node) (w g : Point) (Z : Finset Point) {a : Point} (ha : a ∈ A) :
    ∑ u ∈ A, ∑ z ∈ Z, path q w o.origin g a (u-a) (z-a) ≤
      ∑ c ∈ differences A A, ∑ v ∈ differences Z A, path q w o.origin g a c v := by
  refine sum_difference A ha (fun c => sum_nonneg fun v _ => path_nn _ _ _ _ _ c v) ?_
  intro u
  exact sum_difference Z ha (path_nn q w o.origin g a (u-a)) (fun _ => le_rfl)

theorem joint_cost (h : Zone p j) (hn : 0 ≤ H) (o : Node) (w g r : Point)
    (Z : Finset Point) {a : Point} (ha : a ∈ A) (hx : a ≠ o.origin) :
    T p (a-w) * jointToll p A H g o r a Z ≤
      (∑ c ∈ differences A A, ∑ v ∈ differences Z A, path q w o.origin g a c v) +
      T p (a-w) * puncture p (a-o.origin) * ordinary k l g a := by
  let f := T p (a-w) * restricted p o.block o.origin a
  have hf : 0 ≤ f := mul_nonneg (T_nn _ _) (res_nn _ _ _ _)
  have ht := sum_le_sum (s:=A) fun u _ => sum_le_sum (s:=Z) fun z _ =>
    common_mark q h hn o w g a u z
  simp only [sum_add_distrib,← mul_sum] at ht
  have hp := path_place q o w g Z ha
  have hh := mul_le_mul_of_nonneg_left (detour_total q h Z g a) hf
  have he := mul_le_mul_of_nonneg_left (old_total q h hn g r a) hf
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (restrict_open p o.block (Ne.symm hx)) (T_nn p (a-w))) (ordinary_nn q.k0 q.l0 g a)
  have hq (u) : (commonLine p o a u).plain = restricted p o.block o.origin a * X p root (u-a) := rfl
  simp only [jointToll,lineToll,hq,sum_add_distrib,mul_assoc (restricted _ _ _ _),← mul_sum]
  unfold ordinary at *
  unfold f branchPrice at *
  linarith only [ht,hp,hh,he,hs]

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
