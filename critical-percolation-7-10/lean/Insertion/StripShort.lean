module

public import Insertion.StripLayer

@[expose] public section


/-! M13 (1556). The endpoint lies outside the first shell. At
lengths four and five, separate the inner and outer possibilities. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

variable {s : Finset Point}

theorem short_bound (h₀ : 0 ∉ s) (hs : Disjoint s shell) (n : ℕ) (f F : Test)
    (hn : 0 ≤ F)
    (hf : ∀ y, 2 ≤ l1 y → l1 y ≤ n → l1 y%2 = n%2 → weight f (-y) ≤ F y) :
    term s n f atom ≤ nb n F 0 := by
  let G := fun y => ∑ x ∈ s, weight f x * atom (x+y)
  have ht := nb_pair (s:=s) (f:=weight f) (g:=atom) (F:=G) (fun _ => le_rfl) n 0
  simp only [add_zero] at ht
  apply ht.trans
  refine local_nb n fun y hl hp => ?_
  have he (x : Point) (h : x ≠ -y) : weight f x * atom (x+y) = 0 := by
    simp [atom,show x+y ≠ 0 from fun e => h (eq_neg_of_add_eq_zero_left e)]
  unfold G
  by_cases hm : -y ∈ s
  · have ha : l1 (-y) = l1 y := by simp [l1]
    have hu : 2 ≤ l1 y := by
      have hn : 0 < l1 (-y) := Nat.pos_of_ne_zero fun hh => h₀ (l1_eq_zero.mp hh ▸ hm)
      by_contra! hh
      obtain ⟨i,hi⟩ := Motion.edge_range (z:=-y) ⟨hn,by omega⟩
      exact out hs hm i hi
    rw [sum_eq_single_of_mem _ hm (fun x _ hx => he x hx)]
    simpa [atom] using hf y hu hl hp
  rw [sum_eq_zero fun x hx => he x (fun hh => hm (hh ▸ hx))]
  exact hn y

theorem one_shell (h₀ : 0 ∉ s) (hs : Disjoint s shell) (n : ℕ) (f : Test) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ y, 2 ≤ l1 y → l1 y ≤ n → l1 y%2 = n%2 → f y ≤ c) :
    term s n f atom ≤ c * nb n R 0 := by
  rw [← show nb n (fun x => c*R x) 0 = c * nb n R 0 from congrFun (nb_mul c R n) 0]
  refine short_bound h₀ hs _ _ _ (fun _ => mul_nonneg hc (R_nn _)) fun y hu hl ht => ?_
  have ha : l1 (-y) = l1 y := by simp [l1]
  rw [weight,R_neg,mul_comm]
  exact mul_le_mul_of_nonneg_right (hf _ (by omega) (by omega) (by omega)) (R_nn y)

theorem two_shells (h₀ : 0 ∉ s) (hs : Disjoint s shell) (n k : ℕ) (f : Test) {c b : ℝ}
    (hc : 0 ≤ c) (hb : c ≤ b)
    (hf : ∀ y, 2 ≤ l1 y → l1 y ≤ n → l1 y%2 = n%2 → f y ≤ if l1 y = k then b else c) :
    term s n f atom ≤ c * nb n R 0 + (b-c)*nb n (layer k) 0 := by
  let F : Test := (fun x => c*R x) + (fun x => (b-c)*layer k x)
  have he : nb n F 0 = c * nb n R 0 + (b-c)*nb n (layer k) 0 := by
    simp only [F,nb_add,nb_mul,Pi.add_apply]
  rw [← he]
  refine short_bound h₀ hs _ _ _ ?_ fun y hu hl ht => ?_
  · intro y
    exact add_nonneg (mul_nonneg hc (R_nn _)) (mul_nonneg (sub_nonneg.mpr hb)
      (by unfold layer; split; exact R_nn _; exact le_rfl))
  have ha : l1 (-y) = l1 y := by simp [l1]
  have hv := hf (-y) (by omega) (by omega) (by omega)
  rw [weight,R_neg,mul_comm]
  apply (mul_le_mul_of_nonneg_right hv (R_nn y)).trans_eq
  simp only [F,layer,Pi.add_apply,ha]
  split <;> ring
end C710.NoBLE.Directed.Spatial.Cut.Strip
