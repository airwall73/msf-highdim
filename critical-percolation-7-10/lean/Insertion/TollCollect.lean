module

public import Insertion.TollJoint
public import Insertion.TollBranch

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Combine the two contributions with the half factor on the split product and no enlargement of a marked probability. -/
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

variable (q : SpreadCost p A H k l) {r w g : Point} {I : Finset Dir}

def row (r w g : Point) (K Z : Finset Point) (i : Dir) (a : Point) :=
  (∑ c ∈ differences A A, ∑ v ∈ differences Z A, path q w (next i r) g a c v) +
    T p (a-w)*puncture p (a-next i r)*ordinary k l g a +
    T p (a-w)*branchToll p A H g (incoming i r) r a K Z/2

theorem row_nn (hn : 0 ≤ H) (r w g : Point) (K Z : Finset Point) (i : Dir) (a : Point) :
    0 ≤ row q r w g K Z i a :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      path_nn _ _ _ _ _ _ _) (mul_nonneg (mul_nonneg (T_nn _ _) (puncture_nn _ _))
        (ordinary_nn q.k0 q.l0 _ _)))
    (div_nonneg (mul_nonneg (T_nn _ _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      box_branch_nn hn _ _ _ _ _ _ _)) (by norm_num))

theorem collect (h : Zone p j) (hn : 0 ≤ H) (r w g : Point)
    (K Z : Finset Point) (B : Config) (i : Dir) :
    arrive p A (impulse p A H g K Z) B r w i ≤ ∑ a ∈ A, row q r w g K Z i a := by
  rw [leg_unfold]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset (next i r) A)
    fun a _ _ => row_nn q hn r w g K Z i a)
  refine sum_le_sum fun a ha => ?_
  apply (mul_le_mul_of_nonneg_right (reach_T _ _ _ _) (impulse_nonneg h hn A g K Z i r a)).trans
  rw [impulse]
  split
  · rw [mul_zero]
    exact row_nn q hn r w g K Z i a
  rw [mul_add,← mul_div_assoc]
  exact add_le_add (joint_cost q h hn (incoming i r) w g r Z
    (mem_erase.mp ha).2 (mem_erase.mp ha).1) le_rfl

def rate (k l : ℝ) := 88/100*k + 381/1000*l

include q in
theorem averaged (hv : View I r w g) (h : Zone p j) (ha : avgBound p j)
    (hn : 0 ≤ H) (K Z : Finset Point) (B : Config) :
    ∑ i ∈ I, arrive p A (impulse p A H g K Z) B r w i ≤ (I.card:ℝ)*rate k l := by
  apply (sum_le_sum fun i _ => collect q h hn r w g K Z B i).trans
  have hk := q.k0
  have hl := q.l0
  have hc := bridge hv h ha A
    (by positivity : 0 ≤ 1009/1000*k + (k+l)*(182/1000))
    (by positivity : 0 ≤ 27/1000*k + (k+l)*(28/100))
  have hx := path_total q hv h ha A (differences A A) (differences Z A)
  have hb := split_total q hv h ha hn K Z
  simp only [row,ordinary,sum_add_distrib,← sum_div,rate]
  linarith only [hc,hx,hb,mul_nonneg (Nat.cast_nonneg (α:=ℝ) I.card) hk,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) I.card) hl]

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
