module

public import Insertion.StripBridge
public import Insertion.StripMoment

@[expose] public section


/-! M14–M16 (1558–1569). Apply the same walk polynomial to
independent arms. Backtracking at the free endpoint is allowed. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness
variable {s : Finset Point}

theorem bridge_bill (hp : (p:ℝ) ≤ 1/2) (h₀ : 0 ∉ s) (hs : Disjoint s shell) (n : ℕ) :
    ∑ x ∈ s, ∑ i, bridge p i x ≤ bill s (ticket p n) := by
  refine sum_le_sum fun x hx => sum_le_sum fun i _ => ?_
  have hu : (p:ℝ)*right p i x ≤ roll p n i x :=
    (mul_le_mul_of_nonneg_left (right_leg p _ _) p.property.1).trans
      (hit_roll hp (out hs hx i) n)
  have hh := left_fan hp i (x:=x) (fun he => h₀ (he ▸ hx))
  have hn : 0 ≤ (p:ℝ)*right p i x := mul_nonneg p.property.1 measureReal_nonneg
  apply (mul_le_mul hu hh measureReal_nonneg (hn.trans hu)).trans
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun k _ => roll_ticket hp (out hs hx k) n

theorem bridge_token (hp : (p:ℝ) ≤ 1/2) {x : Point} {i : Dir} (hi : edge i ≠ x) :
    bridge p i x ≤ ∑ k ∈ univ.erase (rev i), token p x i k := by
  have hu := (right_leg p i x).trans (single hp 5 i (edge i) x)
  rw [expand_succ,show atom (x-edge i) = 0 by simp [atom,sub_ne_zero.mpr hi.symm],zero_add] at hu
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu p.property.1)
    (show 0 ≤ left p i x from measureReal_nonneg)).trans
  rw [← mul_assoc,← sq,mul_sum,sum_mul]
  refine sum_le_sum fun k hk => ?_
  apply le_trans _ (token_bound p x (mem_erase.mp hk).1)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left (left_detour p i k x)
  exact (hit_nn _ _).trans (by
    rw [← sub_add_eq_sub_sub]
    exact single hp _ k _ _)

theorem bridge_six (hp : (p:ℝ) ≤ 1/2) (hs : Disjoint s shell) :
    ∑ x ∈ s, (∑ i, bridge p i x)*R x ≤
      (p:ℝ)^2*term s 2 (tip p) atom + (p:ℝ)^3*term s 3 (T p) atom +
      (p:ℝ)^4*term s 4 (T p) atom + (p:ℝ)^5*term s 5 (T p) atom +
      (p:ℝ)^6*term s 6 (T p) (T p) := by
  simp only [term,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have hh := (sum_le_sum (s:=univ) fun i _ => bridge_token hp (out hs hx i)).trans_eq (token_sum p x)
  exact (mul_le_mul_of_nonneg_right hh (R_nn _)).trans_eq (by unfold weight; ring)
end C710.NoBLE.Directed.Spatial.Cut.Strip
