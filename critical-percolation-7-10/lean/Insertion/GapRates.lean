module

public import Insertion.GapShell

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Exact simultaneous parity budgets for the recurrence. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends
def rate := ENNReal.ofReal Ordinary.rate
def tailRate := ENNReal.ofReal (1/400)
def even := ENNReal.ofReal (73/1000)
def odd := ENNReal.ofReal (13/10000)
def E := ENNReal.ofReal (75/1000)
def O := ENNReal.ofReal (135/10^5)

def step (B A : ℝ≥0∞) :=
  ENNReal.ofReal (9/2)*(rate^2*B) + ENNReal.ofReal (9/7)*(Ordinary.U*A*ENNReal.ofReal (85/10^5))
def top (B A : ℝ≥0∞) := B + (H * B + Ordinary.U * A * L 1)*2

set_option maxHeartbeats 2000000 in
theorem costs :
    rate^2 ≤ tailRate ∧ step (ENNReal.ofReal (101/1000)) 1 ≤ odd ∧
    step even (rate^1) ≤ even * tailRate ∧ step odd (rate^2) ≤ odd * tailRate ∧
    top even (rate^1) ≤ E ∧ top odd (rate^2) ≤ O := by
  unfold step top rate tailRate even odd E O Ordinary.rate Ordinary.U L H b t r V v
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] <;>
    simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_pow] <;>
    norm_num

theorem rate_le (n m : ℕ) : rate^(2*n+m) ≤ rate^m * tailRate^n := by
  rw [pow_add,pow_mul,mul_comm]
  exact mul_le_mul_right (pow_le_pow_left' costs.1 _) _

theorem orders (ht : ∀ i, T (-i) = T i) (h : Input T X k G)
    (hr : ∀ a, ∑' c, pair T T X a c ≤ rate) (hU : convPow T 3 0 ≤ Ordinary.U)
    (hc : Local T X k G) {B A : ℝ≥0∞} {m : ℕ}
    (init : ∀ a, loss T X k m a ≤ B*G)
    (dec : step B (rate^m) ≤ B*tailRate) (fin : top B (rate^m) ≤ A) (n : ℕ) :
    whole T X k (2*n+m) ≤ A*tailRate^n*G := by
  have hl (i : ℕ) (a) : loss T X k (2*i+m) a ≤ B*tailRate^i*G := by
    induction i generalizing a with
    | zero => simpa using init a
    | succ i ih =>
      rw [show 2*(i+1)+m = 2*i+m+2 by omega]
      apply (hc.iterate ht hr hU ih a).trans
      apply (add_le_add le_rfl (mul_le_mul_right (mul_le_mul_left
        (mul_le_mul_right (rate_le i m) Ordinary.U) _) _)).trans
      apply le_trans _ ((mul_le_mul_left (mul_le_mul_left dec (tailRate^i)) G).trans_eq
        (by rw [pow_succ]; ring : B*tailRate*tailRate^i*G = B*tailRate^(i+1)*G))
      unfold step
      exact le_of_eq (by ring)
  apply (lift_cost ht h hr hU (hl n)).trans
  apply (add_le_add le_rfl (mul_le_mul_left (add_le_add le_rfl (mul_le_mul_left
    (mul_le_mul_right (rate_le n m) Ordinary.U) _)) _)).trans
  apply le_trans _ (mul_le_mul_left (mul_le_mul_left fin (tailRate^n)) G)
  unfold top L v V
  exact le_of_eq (by ring)

theorem parity (ht : ∀ i, T (-i) = T i) (h : Input T X k G)
    (hr : ∀ a, ∑' c, pair T T X a c ≤ rate) (hU : convPow T 3 0 ≤ Ordinary.U)
    (hc : Local T X k G) (n : ℕ) :
    whole T X k (2*n+1) ≤ E*tailRate^n*G ∧ whole T X k (2*n+2) ≤ O*tailRate^n*G := by
  obtain ⟨_,h0,h1,h2,h3,h4⟩ := costs
  refine ⟨orders ht h hr hU hc hc.short h1 h3 n, orders ht h hr hU hc ?_ h2 h4 n⟩
  intro a
  apply (hc.iterate ht hr hU (base ht h) a).trans
  apply le_trans _ (mul_le_mul_left h0 G)
  unfold step
  exact le_of_eq (by ring)

end C710.HKS.Gap
