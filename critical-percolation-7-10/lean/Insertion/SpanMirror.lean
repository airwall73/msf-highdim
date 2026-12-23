module

public import Insertion.BoundReserves

@[expose] public section


/-! M15–M16, line 1569. Squared displacements at the midpoint
of the two outgoing connections. All identities are over ℝ. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def middle (c q : Point) : ℝ := R (c+c+q) / 4
theorem middle_nn (c q : Point) : 0 ≤ middle c q := div_nonneg (R_nn _) (by norm_num)

theorem R_twice (x y : Point) : R (x+y) ≤ 2*(R x + R y) := by
  have hh : R (x+y) + R (-x+y) = 2*(R x + R y) := parallelogram _ _
  exact (le_add_of_nonneg_right (R_nn _)).trans_eq hh

theorem edge_sum (x : Point) (i : Dir) : R (x-edge i) ≤ 2*(R x+1) := by
  simpa only [sub_eq_add_neg,R_neg,show R (edge i) = 1 from Plaquette.unit_sq _] using
    R_twice x (-edge i)

theorem split_middle (c q g l : Point) :
    R (c+l) + mixed (c+l) g / 2 +
       (R (c+(q-g-l)) + mixed (c+(q-g-l)) g / 2) =
      R l + R (q-g-l) + 2*middle c q - (R (q-g)+R g)/2 := by
  simp only [middle,mixed,R,euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub,sum_div,mul_sum,
    ← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem pair_middle (c q l : Point) :
    R (c+l) + R (c+(q-l)) ≤ R l + R (q-l) + 2*middle c q := by
  have hh := split_middle c q 0 l
  simp only [mixed,sub_zero,add_zero,R_zero] at hh
  linarith only [hh,show 0 ≤ R q from R_nn _]

theorem middle_tip (s x : Point) (i : Dir) :
    middle s (x-s-edge i) ≤ 2*R s + (R x+1) := by
  rw [middle,show s+s+(x-s-edge i) = s+(x-edge i) by abel]
  linarith only [R_twice s (x-edge i),edge_sum x i,show 0 ≤ R s from R_nn _]

theorem middle_same (s : Point) (i : Dir) :
    middle s (0-edge i) ≤ 2*R s + 1/2 := by
  rw [middle,show s+s+(0-edge i)=s+s-edge i by abel]
  linarith only [edge_sum (s+s) i,R_twice s s]

theorem middle_pair {d : Point} (hd : d ≠ 0) (s : Point) (i : Dir) :
    middle s (d-edge i) + middle (-d-s) (d-edge i) ≤ R s + R (-d-s) := by
  have he : middle s (d-edge i) + middle (-d-s) (d-edge i) =
      R s + R (-d-s) + (R (edge i)-R d)/2 := by
    simp only [middle,R,euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Int.cast_add,Int.cast_sub,Int.cast_neg,
      sum_div,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,show R (edge i) = 1 from Plaquette.unit_sq _]
  linarith only [show 1 ≤ R d from sq_lower hd]

theorem reflect_bound (A : Finset Point) (d : Point) (F G : Test) (hf : 0 ≤ F)
    (h : ∀ l, F l + F (d-l) ≤ G l + G (d-l)) :
    ∑ l ∈ A, F l ≤ ∑ l ∈ mirror A d, G l := by
  apply (sum_le_sum_of_subset_of_nonneg (show A ⊆ mirror A d from subset_union_left)
    (fun x _ _ => hf x)).trans
  have ht := sum_le_sum (s:=mirror A d) (fun l _ => h l)
  rw [sum_add_distrib,sum_add_distrib,reflect_sum A d F,reflect_sum A d G] at ht
  linarith only [ht]

theorem shift_double (h : Zone p j) (s : Finset Point) (b a : Point) :
    ∑ y ∈ s, X p root (y-b) * R (y-a) ≤
      Finite.lowZero j 2 + (1+Finite.lowZero j 0)*R (b-a) := by
  have ht := (Gate.basic_charge ((Flow.double_prices_iff h.sub).mp h.zero)).shift
    (Gate.basic_symm _) (b-a)
  apply le_trans _ ((ht.1.sum_le_tsum (s.map (Equiv.subRight b).toEmbedding)
    (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))).trans ht.2)
  rw [sum_map]
  exact sum_le_sum fun y _ => by
    simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,basic_eq,
      show y-b+(b-a) = y-a by abel,abs_of_nonneg (show 0 ≤ X p root (y-b) from measureReal_nonneg)]
    exact le_rfl

end C710.NoBLE.Directed.Spatial.Cut.Strip
