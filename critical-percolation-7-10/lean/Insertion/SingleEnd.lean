module

public import Insertion.EndTriangle

@[expose] public section


/-! S12/S14, lines 176–195, 450–456. Separate the two coincident
legs before charging the cosine at the other endpoint. -/
noncomputable section
namespace C710.HKS.Ends
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d}

def extra (T X : PositiveKernel d) (f : Test d) :=
  ∑' a, (X a ^ 2 * (f a 0 + f a (-a)) + T a * ∑' u, X u * X (a+u) * f a u)

theorem extra_mono {f g : Test d} (hl : ∀ a u, f a u ≤ g a u) : extra T X f ≤ extra T X g := by
  exact ENNReal.tsum_le_tsum fun a => add_le_add
    (mul_le_mul_right (add_le_add (hl _ _) (hl _ _)) _)
    (mul_le_mul_right (ENNReal.tsum_le_tsum fun u => mul_le_mul_right (hl a u) _) _)

theorem extra_add (f g : Test d) : extra T X (fun a u => f a u + g a u) =
    extra T X f + extra T X g := by
  unfold extra
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro a
  rw [add_add_add_comm (f a 0),mul_add,add_add_add_comm]
  congr 1
  simp only [mul_add,ENNReal.tsum_add]

theorem extra_scale (f : Test d) (c : ℝ≥0∞) :
    extra T X (fun a u => f a u * c) = extra T X f * c := by
  simp only [extra,← ENNReal.tsum_mul_right,add_mul,mul_add,mul_assoc]

theorem peel (ht : T 0 = 1) (hx : ∀ i, X (-i) = X i) (hs : ∀ i, i ≠ 0 → T i ≤ X i)
    (f : Test d) (s t : Site d) :
    act T f s t ≤ f s t + extra T X (fun a u => f (s+a) (t+u)) := by
  let F := fun a u => f (s+a) (t+u)
  have he (a u : Site d) : tri T a u * F a u ≤
      (if u = 0 then if a = 0 then f s t else 0 else 0) +
      ((if u = 0 then X a ^ 2 * F a 0 else 0) +
       (if u = -a then X a ^ 2 * F a (-a) else 0) + T a * (X u * X (a+u) * F a u)) := by
    by_cases hu : u = 0
    · subst u
      by_cases ha : a = 0
      · subst a; simp [tri,ht,F]
      simp only [tri,ht,mul_one,add_zero,ha,ite_false,ite_true,zero_add]
      exact (mul_le_mul_left (show T a*T a ≤ X a^2 by
        rw [sq]; exact mul_le_mul' (hs _ ha) (hs _ ha)) _).trans
          ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
    by_cases ha : u = -a
    · subst u
      have hne := neg_ne_zero.mp hu
      simp only [tri,add_neg_cancel,ht,mul_one,hne,hu,ite_false,ite_true,zero_add]
      exact (mul_le_mul_left (show T a*T (-a) ≤ X a^2 by
        rw [sq]; exact mul_le_mul' (hs _ hne) ((hs _ hu).trans_eq (hx a))) _).trans
          (le_add_of_nonneg_right bot_le)
    have hn : a+u ≠ 0 := fun e => ha (by rw [eq_neg_iff_add_eq_zero,add_comm,e])
    apply le_trans _ (le_add_of_nonneg_left bot_le)
    apply le_trans _ (le_add_of_nonneg_left bot_le)
    unfold tri
    rw [mul_assoc (T a),mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left (mul_le_mul' (hs u hu) (hs _ hn)) _) _
  apply (ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum (he a)).trans
  simp only [ENNReal.tsum_add,ENNReal.tsum_mul_left,tsum_ite_eq]
  simp [extra,F,mul_add,ENNReal.tsum_add]

end C710.HKS.Ends
