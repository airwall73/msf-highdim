module

public import C710.Proofs.Placement

@[expose] public section


/-! Finite tests and summation over all placements at one positive order. -/

noncomputable section
namespace C710.Isolation

open Blocks Marks Routes Packing Lace Finset
open scoped ENNReal

variable {d n : ℕ} {S : Set (Site d)} {p : unitInterval} {a b : ℝ}
  {W : PositiveKernel d} {r M : ℝ≥0∞} {dual : Bool} {s : Finset (Site d)} {w : Site d → ℝ}

/-- L11, lines 224–226. The normalized test costs at most one at any site. -/
theorem test_le (hw : Test dual s w) (x : Site d) : testLine dual s w x ≤ 1 := by
  cases dual
  · have h : ∀ y, w y = 1 := hw.2
    simp [testLine,h]
  by_cases hx : x ∈ s
  · have hs : ∑ y ∈ s, w y ^ (5/2 : ℝ) = 1 := hw.2
    have hle : w x ≤ 1 := by
      by_contra! h
      exact (Real.one_lt_rpow h (show (0:ℝ) < 5/2 by norm_num)).not_ge
        ((single_le_sum (f := fun y => w y ^ (5/2 : ℝ))
          (fun y _ => Real.rpow_nonneg (hw.1 y) _) hx).trans hs.le)
    simpa [testLine,hx] using ENNReal.ofReal_le_ofReal hle
  simp [testLine,hx]

/-- LADDER, lines 205–209 and 224–226. Sum over the two positions and
use the ordinary diagram at the origin. The number of terms is exact. -/
theorem all_placements (h : Admissible S) (hb : blockBound S p r)
    (ha : 0 ≤ a) (hb' : 0 ≤ b) (hw : ∀ x, W x ≤ 1)
    (hc : ∀ z ∈ positions n,
      (∑' x, W x * (placed S p n a b z.1 z.2).full n 0 x) ≤ M) :
    (∑' x, W x * (ENNReal.ofReal (bracket x ^ (a+b)) * majorant S p n x)) ≤
      tDiagram S p * r^(n+1) + loss n a b * (↑((2*n+3)^2 : ℕ) * M) := by
  let F := fun (z : Tag × Tag) (x : Site d) => (placed S p n a b z.1 z.2).full n 0 x
  have he (x : Site d) :
      W x * (ENNReal.ofReal (bracket x ^ (a+b)) * majorant S p n x) ≤
      majorant S p n x + loss n a b * ∑ z ∈ positions n, W x * F z x := by
    apply (mul_le_mul' (le_refl (W x)) (cover S p n x ha hb')).trans
    rw [mul_add,mul_left_comm (W x) (loss n a b),mul_sum (positions n) _ (W x)]
    exact add_le_add (mul_le_of_le_one_left' (hw x)) le_rfl
  apply (ENNReal.tsum_le_tsum he).trans
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,
    Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply add_le_add (majorant_sum h hb n)
  apply mul_le_mul' le_rfl
  apply (sum_le_sum hc).trans
  rw [sum_const,nsmul_eq_mul,positions,choices]

/-- LADDER, lines 224–226. Convert a positive majorant test into the
real finite test of every dominated coefficient, allowing a smaller power. -/
theorem dominated {g : Site d → ℝ} {l D : ℝ} (hD : 0 ≤ D) (hl : l ≤ a)
    (hg : ∀ x, ENNReal.ofReal |g x| ≤ majorant S p n x)
    (hm : ∀ s w, Test dual s w →
      (∑' x, testLine dual s w x * (ENNReal.ofReal (bracket x ^ a) * majorant S p n x)) ≤
        ENNReal.ofReal D) : Tested dual g l D := by
  intro s w hw
  apply (ENNReal.ofReal_le_ofReal_iff hD).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ =>
    mul_nonneg (mul_nonneg (weight_nonneg _ _) (abs_nonneg _)) (hw.1 x))]
  refine le_trans ?_ ((ENNReal.sum_le_tsum s).trans (hm s w hw))
  apply sum_le_sum
  intro x hx
  rw [mul_comm,ENNReal.ofReal_mul (hw.1 x),ENNReal.ofReal_mul (weight_nonneg _ _)]
  have he : testLine dual s w x = ENNReal.ofReal (w x) := by cases dual <;> simp [testLine,hx]
  rw [he]
  exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le (by simp [bracket]) hl)) (hg x))

end C710.Isolation
