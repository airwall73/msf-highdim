module

public import C710.Proofs.LadderTests
public import C710.Proofs.Routes

@[expose] public section


/-! The summation over lace orders in §2.2, after the local marked estimates. -/

noncomputable section
namespace C710.Lace

open Finset Filter
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : ℕ → unitInterval}
  {a R : ℕ → ℕ → Site d → ℝ} {b C : ℝ} {dual : Bool}

/-- L02, L15, lines 176–195 and 275–276. The outstanding lattice
construction, including the order-zero normalization at the origin.
The off-origin bound alone does not give a uniform bound at zero. -/
structure Family (S : Set (Site d)) (p : ℕ → unitInterval)
    (a R : ℕ → ℕ → Site d → ℝ) : Prop where
  expansion : ∀ n, Expansion S (p n) (a n) (R n)
  origin : ∀ n, |a n 0 0| ≤ 1

/-- LADDER, lines 211–277. Remaining estimate at a single positive
order. The constants are common to the whole subcritical sequence.
Tests run over all kernels dominated by the actual positive diagram.
A fixed loss of powers of ρ can be absorbed into D and a rate r < 1. -/
def OrderTests (S : Set (Site d)) (p : ℕ → unitInterval) (dual : Bool) (b : ℝ) : Prop :=
  ∃ (D r : ℝ) (k : ℕ), 0 ≤ D ∧ 0 < r ∧ r < 1 ∧
    ∀ n m (g : Site d → ℝ), (∀ x, ENNReal.ofReal |g x| ≤ Blocks.majorant S (p n) m x) →
      Tested dual g b (D * (((m+1 : ℕ) : ℝ)^k * r^(m+1)))

/-- LADDER, lines 168–172 and 275–277. The two remaining marked
positive-order estimates. The envelope-dependent constant is uniform in z. -/
structure MarkedOrders (S : Set (Site d)) (p : ℕ → unitInterval) : Prop where
  absolute : OrderTests S p false (9/4)
  weighted : ∀ b, Decay (tau S (pc S)) b → OrderTests S p true (b+1/2)

/-- L15, lines 195 and 275–276. The zero-order inequality holds globally
once the origin normalization is supplied. -/
theorem zero_domination (h : Family S p a R) (hp : ∀ n, p n ≤ pc S)
    (hb : ∀ n, DoubleBK S (p n)) (n : ℕ) (x : Site d) :
    |signed (a n) 0 x| ≤ tau S (pc S) x ^ 2 := by
  simp only [signed, pow_zero, one_mul]
  by_cases hx : x = 0
  · subst x
    have h0 : connection (0 : Site d) 0 = Set.univ :=
      Set.eq_univ_of_forall fun _ => SimpleGraph.Reachable.refl _
    simpa [tau, h0] using h.origin n
  exact order_zero_le (hp n) (h.expansion n).zero (hb n) x hx

/-- LADDER, line 277. Polynomial losses including placement choices
are summable against a geometric rate. The zeroth order has its own bound. -/
theorem order_sum (A D : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Summable (fun m : ℕ => if m = 0 then A else D * ((m : ℝ)^k * r^m)) := by
  apply (summable_nat_add_iff 1).mp
  have hs := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr])).mul_left D
  simpa using (summable_nat_add_iff 1).mpr hs

/-- LADDER, lines 211–226 and 275–277. Finite tests of the signed sum
are bounded uniformly by summing their individual positive bounds. -/
theorem sum_tests (h : Family S p a R)
    (hs : ∀ n, Summable (fun t : ℕ × Site d => signed (a n) t.1 t.2))
    (h₀ : ∃ A, ∀ n, Tested dual (signed (a n) 0) b A)
    (ht : OrderTests S p dual b) : ∃ B, ∀ n, Tested dual (kernel (a n)) b B := by
  obtain ⟨A,hA⟩ := h₀
  obtain ⟨D,r,k,_,hr,hr',hh⟩ := ht
  have hm := order_sum A D k hr hr'
  refine ⟨_, fun n => tested_series (a := signed (a n))
    (fun x => (hs n).prod_symm.prod_factor x) hm ?_⟩
  rintro (_|m)
  · exact hA n
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  refine hh n m _ fun x => ?_
  simpa [signed, abs_mul] using (h.expansion n).bound m x

/-- LADDER, lines 168–172 and 275–277. Assemble the exact two uniform
bounds for K01. All marked-diagram work left is at individual positive
orders. The order-zero square and the sums over orders are discharged. -/
theorem uniform_of_orders (h : Family S p a R) (hp : ∀ n, p n ≤ pc S)
    (hb : ∀ n, DoubleBK S (p n)) (hT : Tails.Bounds (tau S (pc S)) C)
    (hs : ∀ n, Summable (fun t : ℕ × Site d => signed (a n) t.1 t.2))
    (ht : MarkedOrders S p) : Uniform (tau S (pc S)) (fun n => kernel (a n)) := by
  have hn (x) := sq_nonneg (tau S (pc S) x)
  have hz := zero_domination h hp hb
  obtain ⟨B,hB⟩ := sum_tests h hs
    ⟨_,fun n => tested_one hn (square_moment hT (by norm_num) (by norm_num)) (hz n)⟩ ht.absolute
  refine ⟨⟨B,fun n => (hB n).one⟩,fun t ht' => ?_⟩
  obtain ⟨D,hD⟩ := sum_tests h hs
    ⟨_,fun n => tested_dual hn (square_lp hT ht') (hz n)⟩ (ht.weighted t ht')
  exact ⟨_,fun n => (hD n).fiveThirds⟩

end C710.Lace
