module

public import Insertion.Twice

@[expose] public section


/-! N21, lines 678–689. Differentiate the product identity on the whole frequency space. -/
noncomputable section
namespace C710.Continuation.Derivative
open Orbit Numeric Finset Spectral Criterion Lace Deconvolution Deconvolution.Endpt Symbol

namespace Twice

def First (f : Twice) (k : Wave) (a : ℝ) := ∀ i, ‖f.d k i‖ ≤ a*slope i k

variable {u f g : Twice} {k : Wave} {A B M K T : ℝ}

theorem cross (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : f.First k A) (hg : g.First k B) :
    ‖2 * ∑ i, f.d k i * g.d k i‖ ≤ 2/5*A*B*(1-stepSymbol nnSteps k) := by
  rw [norm_mul,Complex.norm_ofNat]
  have h : ‖∑ i, f.d k i * g.d k i‖ ≤ (A*B)*∑ i, (slope i k)^2 := by
    rw [mul_sum]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (hf i) (hg i) (norm_nonneg _) (mul_nonneg ha (slope_pos _ _))).trans_eq
      (by ring)
  apply (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (slope_sq k) (mul_nonneg ha hb))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

theorem divide {x y : ℂ} (_hk : 0 ≤ K) (h : 1 ≤ ‖y‖*K) :
    ‖x‖ ≤ ‖x*y‖*K := by
  rw [norm_mul,mul_assoc]
  exact le_mul_of_one_le_right (norm_nonneg _) h

theorem quotient (h : ∀ k, u.val k * g.val k = f.val k)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ M) (hs : 0 ≤ K)
    (hi : 1 ≤ ‖g.val k‖*K) (hf : ‖f.val k‖ ≤ M)
    (df : f.First k B) (dg : g.First k A)
    (lf : ‖f.trace k‖ ≤ B) (lg : ‖g.trace k‖ ≤ T) :
    u.First k ((B+M*K*A)*K) ∧
    ‖u.trace k‖ ≤ (B+M*K*T + 2/5*((B+M*K*A)*K)*A*(1-stepSymbol nnSteps k))*K := by
  have he : ∀ k, (u.mul g).val k = f.val k := h
  have hv : ‖u.val k‖ ≤ M*K := by
    apply (divide hs hi).trans
    rw [h k]
    exact mul_le_mul_of_nonneg_right hf hs
  have hd : u.First k ((B+M*K*A)*K) := by
    intro i
    have ht : u.d k i * g.val k = f.d k i - u.val k * g.d k i :=
      eq_sub_of_add_eq (d_eq he k i)
    apply (divide hs hi).trans
    rw [ht]
    have ht' := norm_sub_le (f.d k i) (u.val k * g.d k i)
    rw [norm_mul] at ht'
    exact (mul_le_mul_of_nonneg_right (ht'.trans (add_le_add (df i)
      (mul_le_mul hv (dg i) (norm_nonneg _) (mul_nonneg hm hs)))) hs).trans_eq (by ring)
  refine ⟨hd,(divide hs hi).trans ?_⟩
  have ht := trace_eq he k
  rw [trace_mul,add_assoc,add_comm (u.val k * g.trace k),← add_assoc] at ht
  rw [eq_sub_of_add_eq (eq_sub_of_add_eq ht)]
  apply mul_le_mul_of_nonneg_right _ hs
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
    (cross (by positivity) ha hd dg))
  rw [norm_mul]
  exact add_le_add lf (mul_le_mul hv lg (norm_nonneg _) (by positivity))

end Twice

end C710.Continuation.Derivative
