module

public import Insertion.CutGeometric
public import Insertion.TraceCost

@[expose] public section


/-! N29, lines 749–755, 1577–1592. Pass from displacement traces to a common bracket bound. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative
variable {u v : Orders} {a b : ℝ}

theorem bracket_le (x : Point) : bracket x ^ 2 ≤ 2 + 2 * euclidean x ^ 2 := by
  have he : ‖x‖ ≤ euclidean x := by
    apply (pi_norm_le_iff_of_nonneg (by unfold euclidean; positivity : 0 ≤ euclidean x)).mpr
    intro i
    rw [euclidean,Int.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact single_le_sum (f:=fun j => (x j:ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  unfold bracket
  nlinarith [norm_nonneg x,sq_nonneg (‖x‖-1),pow_le_pow_left₀ (norm_nonneg x) he 2]

theorem bracket_test (hm : OrderBound (fun n x => |u n x|) a)
    (ht : OrderBound (fun n x => |u n x| * euclidean x^2) b)
    {B : ℝ} (h : 2*a + 2*b ≤ B) :
    OrderBound (fun n x => bracket x^2 * |u n x|) B := by
  obtain ⟨f,hf,h1⟩ := hm
  obtain ⟨g,hg,h2⟩ := ht
  refine ⟨_,((hf.scale (t:=2) (by norm_num)).add (hg.scale (t:=2) (by norm_num))).raise h,?_⟩
  intro n s
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (h1 n s) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (h2 n s) (by norm_num : (0:ℝ) ≤ 2)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_right (bracket_le x)
    (abs_nonneg _)).trans_eq (by ring)

theorem den_trace (ht : OrderBound (fun n x => |correction v a n x| * euclidean x^2) b) :
    OrderBound (fun n x => |v n x| * euclidean x^2) (b+|a|) := by
  have h : Computed (fun n => if n = 0 then |a| else 0) |a| :=
    Computed.table 1 (fun n hn => ite_eq_right (by omega : n ≠ 0)) (by simp)
  obtain ⟨g,hg,h1⟩ := ht
  refine ⟨_,hg.add h,?_⟩
  intro n s
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_left rfl]
    have hw := mul_le_mul_of_nonneg_left (walk_cost s) (abs_nonneg a)
    rw [mul_one,mul_sum] at hw
    refine le_trans ?_ (add_le_add (h1 0 s) hw)
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc,← add_mul,← abs_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hs := abs_sub (correction v a 0 x) (a * stepKernel nnSteps x)
    simpa only [correction,ite_true,add_sub_cancel_right] using hs
  simpa [correction,hn] using h1 n s

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

theorem mass_test {f : ℕ → K} (hs : ∀ n, (f n).size ≤ 4 * (1/125:ℝ)^n) :
    OrderBound (fun n x => |(f n).fn x|) 5 := by
  refine ⟨_,((Computed.powers (r:=1/125) (by norm_num) (by norm_num)).scale
    (t:=4) (by norm_num)).raise (by norm_num),fun n s => ?_⟩
  exact ((f n).sum.abs.sum_le_tsum s (fun _ _ => abs_nonneg _)).trans (hs n)

theorem MassTests.masses (t : MassTests hp j) (h : Bounds p (actual hp) (3/500))
    (hr : Range p) :
    OrderBound (fun n x => |U h n x|) 5 ∧ OrderBound (fun n x => |V h n x|) 5 := by
  have hd (i) : (h.full.directed i).size ≤ 3/500 :=
    size_summed (h.directed i) (h.directed i).joint
  have hx : h.full.xi.size ≤ 3/100 := size_summed t.xi h.xi.choose_spec.joint
  have ho (i) : (sourceVector i).size ≤ 1 := by simp [sourceVector,K.size_delta]
  constructor
  · apply mass_test (f:=numerator p h.full)
    intro n
    apply (K.triangle_sub _ _).trans
    refine (add_le_add le_rfl (t.output_bound h hr hd n)).trans ?_
    split
    · subst n
      apply (add_le_add (K.triangle _ _) le_rfl).trans
      rw [K.size_delta]
      norm_num
      linarith
    rw [K.size_delta,abs_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  apply mass_test (f:=denominator p h.full)
  intro n
  apply (K.triangle_sub _ _).trans
  refine (add_le_add le_rfl (t.output_bound h hr ho n)).trans ?_
  split
  · subst n
    norm_num [K.size_delta]
  rw [K.size_delta,abs_zero,zero_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Cut

end C710.NoBLE.Directed.Spatial
