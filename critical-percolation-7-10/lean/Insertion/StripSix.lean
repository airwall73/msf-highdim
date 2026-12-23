module

public import Insertion.StripSplit

@[expose] public section


/-! M13, lines 1091–1108 and 1556. Expand the first arm to length
six. Only a stop at two uses the two-bond correction. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

def token (p : unitInterval) (x : Point) (i k : Dir) :=
  let y := x-edge i-edge k
  ((p:ℝ)^2*tip p x) * run 0 k atom y +
  ((p:ℝ)^3*T p x) * run 1 k atom y +
  ((p:ℝ)^4*T p x) * run 2 k atom y +
  ((p:ℝ)^5*T p x) * run 3 k atom y +
  ((p:ℝ)^6*T p x) * run 4 k (T p) y

theorem token_bound (p : unitInterval) (x : Point) {i k : Dir} (hk : k ≠ rev i) :
    (p:ℝ)^2 * (partialSum p k 4 (x-edge i-edge k)*hit p (avoidPair i k x)) ≤ token p x i k := by
  let y := x-edge i-edge k
  let b := hit p (avoidPair i k x)
  have he : run 0 k atom y * b ≤ run 0 k atom y * tip p x := by
    by_cases hh : y = 0
    · have ht := hh
      rw [show y = x-(edge i+edge k) from (sub_add_eq_sub_sub _ _ _).symm,sub_eq_zero] at ht
      exact mul_le_mul_of_nonneg_left (shortcut p hk ht.symm) (atom_nn _)
    simp [run,atom,hh]
  have ht (n : ℕ) (f : Test) (h : 0 ≤ f) :
      ((p:ℝ)^n * run n k f y)*b ≤ ((p:ℝ)^n * run n k f y)*T p x :=
    mul_le_mul_of_nonneg_left (avoid_le p i k x)
      (mul_nonneg (pow_nonneg p.property.1 _) (run_nn h _ _ _))
  have hb := add_le_add (add_le_add (add_le_add (add_le_add he (ht 1 atom atom_nn))
    (ht 2 atom atom_nn)) (ht 3 atom atom_nn)) (ht 4 (T p) (T_nn p))
  have hr := mul_le_mul_of_nonneg_left hb (sq_nonneg (p:ℝ))
  simp only [partialSum,sum_range_succ,range_zero,sum_empty,pow_zero,one_mul,zero_add,add_mul]
  refine hr.trans_eq ?_
  unfold token
  dsimp only [y]
  ring

theorem token_sum (p : unitInterval) (x : Point) :
    (∑ i, ∑ k ∈ univ.erase (rev i), token p x i k) =
      ((p:ℝ)^2*tip p x)*nb 2 atom x + ((p:ℝ)^3*T p x)*nb 3 atom x +
      ((p:ℝ)^4*T p x)*nb 4 atom x + ((p:ℝ)^5*T p x)*nb 5 atom x +
      ((p:ℝ)^6*T p x)*nb 6 (T p) x := by
  simp only [token,sum_add_distrib,← mul_sum]
  rfl

theorem six (hp : (p:ℝ) ≤ 1/2) (x : Point) (hi : ∀ i, edge i ≠ x) :
    (∑ i, (law p).real (ordered x i)) ≤
      ((p:ℝ)^2*tip p x)*nb 2 atom x + ((p:ℝ)^3*T p x)*nb 3 atom x +
      ((p:ℝ)^4*T p x)*nb 4 atom x + ((p:ℝ)^5*T p x)*nb 5 atom x +
      ((p:ℝ)^6*T p x)*nb 6 (T p) x := by
  rw [← Equiv.sum_comp flip (fun i => (law p).real (ordered x i))]
  calc
    _ ≤ ∑ i, ∑ k ∈ univ.erase (rev i), token p x i k := by
      refine sum_le_sum fun i _ => ?_
      have h := measure_mono_ae (split_order p x i (hi i))
      exact (ENNReal.toReal_mono (measure_ne_top _ _) h).trans
        ((measureReal_biUnion_finset_le _ _).trans
          (sum_le_sum fun k hk => (split_cost hp x (mem_erase.mp hk).1).trans
            (token_bound p x (mem_erase.mp hk).1)))
    _ = _ := token_sum p x

def R (x : Point) := euclidean x ^ 2
def weight (f : Test) (x : Point) := R x * f x
def term (s : Finset Point) (n : ℕ) (f a : Test) := ∑ x ∈ s, weight f x * nb n a x

theorem six_total (hp : (p:ℝ) ≤ 1/2) {s : Finset Point} (hs : Disjoint s shell) :
    (∑ i, ∑ x ∈ s, (law p).real (ordered x i)*euclidean x^2) ≤
      (p:ℝ)^2*term s 2 (tip p) atom + (p:ℝ)^3*term s 3 (T p) atom +
      (p:ℝ)^4*term s 4 (T p) atom + (p:ℝ)^5*term s 5 (T p) atom +
      (p:ℝ)^6*term s 6 (T p) (T p) := by
  rw [sum_comm]
  simp only [term,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (six hp x (out hs hx)) (sq_nonneg _)).trans_eq
    (by unfold weight R; ring)
end C710.NoBLE.Directed.Spatial.Cut.Strip
