module

public import Insertion.StripOrder
public import Insertion.StripPeel

@[expose] public section


/-! M13 (1091–1108, 1159–1173 and 1556). Stop after ten
exposed edges in total, reserving at least two for either arm. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

def piece (p : unitInterval) (n : ℕ) (i : Dir) (f : Test) (x : Point) :=
  (p:ℝ)^(n+2)*col (n+1) i f x

def roll (p : unitInterval) (n : ℕ) (i : Dir) (x : Point) :=
  (∑ k ∈ range n, piece p k i atom x) + piece p n i (T p) x

theorem piece_nn {f : Test} (hf : 0 ≤ f) (p : unitInterval) (n : ℕ) (i : Dir) (x : Point) :
    0 ≤ piece p n i f x :=
  mul_nonneg (pow_nonneg p.property.1 _) (run_nn hf _ _ _)

theorem roll_eq (p : unitInterval) {x : Point} {i : Dir} (h : edge i ≠ x) (n : ℕ) :
    (p:ℝ) * partialSum p i (n+1) (x-edge i) = roll p n i x := by
  have hz : atom (x-edge i) = 0 := by simp [atom,sub_ne_zero.mpr h.symm]
  unfold partialSum roll piece col
  rw [sum_range_succ',show run 0 i atom (x-edge i) = 0 from hz,mul_zero,add_zero,
    mul_add,mul_sum]
  simp only [← mul_assoc,← pow_succ']

theorem hit_roll (hp : (p:ℝ) ≤ 1/2) {x : Point} {i : Dir} (h : edge i ≠ x) (n : ℕ) :
    (p:ℝ)*hit p (startLeg x i) ≤ roll p n i x :=
  (mul_le_mul_of_nonneg_left (single hp _ i (edge i) x) p.property.1).trans_eq (roll_eq p h n)

def ticket (p : unitInterval) (n : ℕ) (x : Point) (i k : Dir) :=
  (∑ a ∈ range n, piece p a i atom x * roll p (n-a) k x) +
    piece p n i (T p) x * piece p 0 k (T p) x

theorem roll_ticket (hp : (p:ℝ) ≤ 1/2) {x : Point} {i k : Dir}
    (hk : edge k ≠ x) (n : ℕ) :
    roll p n i x * ((p:ℝ)*hit p (startLeg x k)) ≤ ticket p n x i k := by
  rw [roll,add_mul,sum_mul,ticket]
  refine add_le_add (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hit_roll hp hk _)
    (piece_nn atom_nn _ _ _ _)) (mul_le_mul_of_nonneg_left ?_ (piece_nn (T_nn p) _ _ _ _))
  simpa only [roll,range_zero,sum_empty,zero_add] using hit_roll hp hk 0

theorem ticket_le (hp : (p:ℝ) ≤ 1/2) {x : Point} {i k : Dir}
    (hi : edge i ≠ x) (hk : edge k ≠ x) (n : ℕ) :
    (p:ℝ)^2 * cost p (startLeg x i) (startLeg x k) ≤ ticket p n x i k := by
  have h := mul_le_mul_of_nonneg_left (expand hp (startLeg x k) (n+1) i (edge i) x)
    (sq_nonneg (p:ℝ))
  rw [show (p:ℝ)^2 * (partialSum p i (n+1) (x-edge i)*hit p (startLeg x k)) =
    ((p:ℝ)*partialSum p i (n+1) (x-edge i))*((p:ℝ)*hit p (startLeg x k)) by ring,
    roll_eq p hi] at h
  exact h.trans (roll_ticket hp hk n)

abbrev Row := Point → Dir → Dir → ℝ

def bill (s : Finset Point) (r : Row) :=
  ∑ x ∈ s, ∑ i, ∑ k ∈ univ.erase i, r x i k

theorem ordered_bill (hp : (p:ℝ) ≤ 1/2) {s : Finset Point} (hs : Disjoint s shell) (n : ℕ) :
    (∑ i, ∑ x ∈ s, (law p).real (ordered x i)*1) ≤ bill s (ticket p n) := by
  rw [sum_comm,bill]
  refine sum_le_sum fun x hx => ?_
  rw [← Equiv.sum_comp flip (fun i => (law p).real (ordered x i)*1)]
  refine sum_le_sum fun i _ => ?_
  rw [mul_one]
  apply (ordered_le hp x i).trans
  rw [mul_sum]
  exact sum_le_sum fun k _ => ticket_le hp (out hs hx _) (out hs hx _) _

end C710.NoBLE.Directed.Spatial.Cut.Strip
