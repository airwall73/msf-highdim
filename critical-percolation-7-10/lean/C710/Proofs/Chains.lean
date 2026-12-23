module

public import C710.Proofs.Blocks

@[expose] public section


/-! Ordinary lace majorants and remainders in §2.2. -/

noncomputable section
namespace C710.Blocks

open Diagrams Spread Filter Topology
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {ρ : ℝ≥0∞}
  {T X : PositiveKernel d}

/-- L02, lines 176–190. The chain B₁A₃ preceded by n intact pairs. -/
def chain (T X : PositiveKernel d) : ℕ → Pair d → Site d → ℝ≥0∞
  | 0, a, x => ∑' b, first T X a b * triangle T x b
  | n+1, a, x => ∑' b, pair T T X a b * chain T X n b x

/-- L02, lines 176–190. The positive majorant A₃(B₁B₂)^n B₁A₃ for order n+1. -/
def majorant (S : Set (Site d)) (p : unitInterval) (n : ℕ) (x : Site d) : ℝ≥0∞ :=
  ∑' a, triangle (positiveTau S p) 0 a * chain (positiveTau S p) (smeared S p) n a x

/-- L02 and LBCH1, lines 176–190 and 195. The remaining infinite-lattice
lace comparison for the positive coefficients of orders n+1. -/
def Majorized (S : Set (Site d)) (p : unitInterval) (terms : ℕ → PositiveKernel d) : Prop :=
  ∀ n x, terms (n+1) x ≤ majorant S p n x

/-- L05, line 195. A terminal triangle is bounded by B₂ at the diagonal
pair (x,x), since the last plain line contributes at least one. -/
theorem diagonal (ht : ∀ x, T (-x) = T x) (h0 : 1 ≤ T 0) (x : Site d) (b : Pair d) :
    triangle T x b ≤ second T b (x,x) := by
  apply le_trans _ (le_add_of_nonneg_right (bot_le : 0 ≤ identified T b (x,x)))
  simp only [triangle, square, sub_self, flip ht x b.1, flip ht x b.2]
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_right' h0)
  ac_rfl

/-- L05, line 195. The diagonal embeds into the full outgoing pair sum. -/
theorem terminal (ht : ∀ x, T (-x) = T x) (h0 : 1 ≤ T 0)
    (hb : ∀ a, (∑' c, pair T T X a c) ≤ ρ) (a : Pair d) :
    (∑' x, chain T X 0 a x) ≤ ρ := by
  have hi : Function.Injective (fun x : Site d => (x,x)) := fun _ _ he => (Prod.mk.inj he).1
  refine le_trans ?_ ((ENNReal.tsum_comp_le_tsum_of_injective hi (pair T T X a)).trans (hb a))
  exact ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun b =>
    mul_le_mul_right (diagonal ht h0 x b) _

/-- L05, line 195. Iterating the ordinary pair bound yields one ρ factor
per pair, including the comparison at the terminal triangle. -/
theorem chain_sum (ht : ∀ x, T (-x) = T x) (h0 : 1 ≤ T 0)
    (hb : ∀ a, (∑' c, pair T T X a c) ≤ ρ) (n : ℕ) (a : Pair d) :
    (∑' x, chain T X n a x) ≤ ρ^(n+1) := by
  induction n generalizing a with
  | zero => simpa using terminal ht h0 hb a
  | succ n ih =>
    simp only [chain]
    rw [ENNReal.tsum_comm, pow_succ' ρ (n+1)]
    simp only [ENNReal.tsum_mul_left]
    refine le_trans (ENNReal.tsum_le_tsum (fun b => mul_le_mul_right (ih b) _)) ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left (hb a) _

/-- L05, line 195. Total mass of the order n+1 positive diagram. -/
theorem majorant_sum (h : Admissible S) (hb : blockBound S p ρ) (n : ℕ) :
    (∑' x, majorant S p n x) ≤ tDiagram S p * ρ^(n+1) := by
  have h0 : 1 ≤ positiveTau S p 0 := by simpa [atom] using atom_le S p 0
  have hi := intact h hb
  have hh := chain_sum (even_lines h p).1 h0 hi.1 n
  unfold majorant
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left]
  refine le_trans (ENNReal.tsum_le_tsum (fun a => mul_le_mul_right (hh a) _)) ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (hi.2.2 0) _

/-- L05, line 195. Transfer the diagram estimate to the ℓ¹ norm of each
positive lace coefficient using only the L02 comparison. -/
theorem coefficient_sum (h : Admissible S) (hb : blockBound S p ρ)
    {terms : ℕ → PositiveKernel d} (hm : Majorized S p terms) (n : ℕ) :
    (∑' x, terms (n+1) x) ≤ tDiagram S p * ρ^(n+1) :=
  (ENNReal.tsum_le_tsum (hm n)).trans (majorant_sum h hb n)

/-- LBCH3, line 195. The finite-expansion remainder in absolute value
is bounded by its last positive diagram convolved with the smeared line. -/
def Remainder (S : Set (Site d)) (p : unitInterval) (R : ℕ → Site d → ℝ) : Prop :=
  ∀ n x, ENNReal.ofReal |R (n+1) x| ≤ conv (majorant S p n) (smeared S p) x

/-- L06, line 195. The smeared line has supremum at most z. -/
theorem smeared_le (h : Admissible S) (hne : S.Nonempty) (p : unitInterval) (x : Site d) :
    smeared S p x ≤ ENNReal.ofReal (z S p) := by
  have hh := Walk.averaged_le_one h hne p 1 x
  rw [Spread.pow_one] at hh
  exact mul_le_of_le_one_right' hh

/-- L06, line 195. Uniform geometric remainder estimate with its exact
prefactor z t_z, using the infinite-lattice majorant. -/
theorem remainder_bound (h : Admissible S) (hne : S.Nonempty) (hb : blockBound S p ρ)
    {R : ℕ → Site d → ℝ} (hr : Remainder S p R) (n : ℕ) :
    (⨆ x, ENNReal.ofReal |R (n+1) x|) ≤ tDiagram S p * ρ^(n+1) * ENNReal.ofReal (z S p) := by
  apply iSup_le
  intro x
  apply le_trans (hr n x)
  unfold conv
  refine le_trans (ENNReal.tsum_le_tsum (fun y =>
    mul_le_mul_right (smeared_le h hne p (x-y)) _)) ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (majorant_sum h hb n) _

/-- L06, lines 195–199. Under IF, IB and LEXP the absolute supremum
of the finite lace remainders tends to zero at a fixed parameter. -/
theorem remainder_limit (hd : 7 ≤ d) (h : Admissible S) (hne : S.Nonempty)
    {C : ℝ} (hC : 0 < C) (hf : fourierBound S p C)
    (hs : Marked.SubcriticalSum S) (hp : z S p < zc S)
    (hb : blockBound S p ρ) (hρ : ρ < 1)
    {R : ℕ → Site d → ℝ} (hr : Remainder S p R) :
    Tendsto (fun n => ⨆ x, ENNReal.ofReal |R (n+1) x|) atTop (𝓝 0) := by
  have ht : tDiagram S p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Marked.triangle hd hC hf hs hp)
  have hpow := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ).comp
    (tendsto_add_atTop_nat 1)
  have hh := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (z S p))
    (ENNReal.Tendsto.const_mul (a := tDiagram S p) hpow (Or.inr ht))
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero, zero_mul] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => bot_le) (remainder_bound h hne hb hr)

end C710.Blocks
