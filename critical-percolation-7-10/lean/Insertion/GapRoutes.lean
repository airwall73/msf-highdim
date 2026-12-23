module

public import Insertion.GapLines

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Two orientations of a single link and their column masses. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends
variable {D : PositiveKernel d}

theorem split_three (k : Frequency d) (x y : Site d) :
    w k (x+y) ≤ cost 3 * w k x + cost (3/2) * w k y := by
  have hw (a : ℝ) : Real.sin a ^ 2 ≤ 2*(1-Real.cos a) := by
    nlinarith [Real.sin_sq_add_cos_sq a,sq_nonneg (1-Real.cos a)]
  have h₁ := hw (Symbol.phase k x)
  have h₂ := hw (Symbol.phase k y)
  have h₃ := mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (Symbol.phase k x)))
    (sub_nonneg.mpr (Real.cos_le_one (Symbol.phase k y)))
  have he : Symbol.phase k (x+y) = Symbol.phase k x+Symbol.phase k y := by
    simp [Symbol.phase,mul_add,Finset.sum_add_distrib]
  unfold w cost
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3/2),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (weight_nonneg k x))
      (mul_nonneg (by norm_num) (weight_nonneg k y))]
  apply ENNReal.ofReal_le_ofReal
  unfold weight
  rw [he,Real.cos_add]
  linarith [sq_nonneg (2*Real.sin (Symbol.phase k x)-Real.sin (Symbol.phase k y))]

def forwardCap := cost (52/10000)
def reverseCap := cost (183/10000)

/-- Prices for following the first leg to the second, and the
second leg to the first. The return pair is left at fixed gap q. -/
structure Routes (T X : PositiveKernel d) (k : Frequency d) (G : ℝ≥0∞) : Prop where
  go : ∀ a q, (∑' c, Blocks.pair T T X a c * w k (c.2-a.1) * conv T X (sep c-q)) ≤ forwardCap * G
  back : ∀ a q, (∑' c, Blocks.pair T T X a c * w k (c.1-a.2) * conv T X (sep c-q)) ≤ reverseCap * G

theorem Routes.pay (h : Routes T X k G) (a : Pair d) (F : PositiveKernel d) :
    (∑' c, Blocks.pair T T X a c * w k (c.2-a.1) * conv F (conv T X) (sep c)) ≤
      (∑' q, F q) * (forwardCap*G) := by
  have he (z) : conv F (conv T X) z = ∑' q, F q * conv T X (z-q) := rfl
  simp only [he,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun q => ?_
  apply le_trans _ (mul_le_mul_right (h.go a q) (F q))
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun c => (mul_left_comm _ _ _).le

def follow (T X : PositiveKernel d) (q z : Site d) :=
  ∑' y, link T z y * conv T X (y-q)

theorem unroll (ht : ∀ x, T (-x) = T x) (X : PositiveKernel d) (q) (a : Pair d) :
    (∑' c, Blocks.pair T T X a c * conv T X (sep c-q)) =
      conv (follow T X q) (conv T X) (sep a) := by
  rw [← enter_gap ht]
  simp only [Blocks.pair,← ENNReal.tsum_mul_right,mul_assoc]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [ENNReal.tsum_mul_left]
  exact congrArg _ (step_eq (T := T) b (fun y => conv T X (y-q)))

theorem Lines.follow_mass (h : Lines T X D k G) (q) : ∑' z, follow T X q z ≤ rate :=
  (column h.flipT X q).trans_le (h.total _)

end C710.HKS.Gap
