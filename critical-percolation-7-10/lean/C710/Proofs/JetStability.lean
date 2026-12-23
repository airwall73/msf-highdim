module

public import C710.Proofs.JetLimit

@[expose] public section


/-! Stability of scaled quotient jets on bounded sets with a fixed gap. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}

def Stable (b A : ℝ) (j : ℕ) (C : ℝ) : Prop :=
  ∀ (v q v' q' : Values) (y : ℝ), 0 ≤ y → b ≤ ‖v 0‖ →
    (∀ l ≤ j, ‖Jet.convolution q v l - Jet.convolution q' v' l‖ ≤ A*y) →
    (∀ l ≤ j, ‖v l - v' l‖ ≤ A*y) →
    (∀ l ≤ j, ‖v l‖ ≤ A) → (∀ l ≤ j, ‖q' l‖ ≤ A) →
    ‖q j - q' j‖ ≤ C*y

/-- D11–D12, lines 395–401. Subtract the two triangular recurrences.
A common gain y on their data survives division by a nonzero constant term. -/
theorem stability {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ Stable b A j C := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    choose! D hD hd using ih
    let M (l) := (j.choose l:ℝ)*(D l * A + A*A)
    have hm : 0 ≤ ∑ l ∈ range j, M l := sum_nonneg fun l hl => by
      have := hD l (mem_range.mp hl)
      unfold M; positivity
    refine ⟨(A+(∑ l ∈ range j, M l)+A*A)/b,by positivity,?_⟩
    intro v q v' q' y hy hv hp he hV hQ
    have ht : ‖prior q v j - prior q' v' j‖ ≤ (∑ l ∈ range j, M l)*y := by
      rw [prior,prior,← sum_sub_distrib,sum_mul]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro l hl
      have hlt := mem_range.mp hl
      have hh := hd l hlt v q v' q' y hy hv
        (fun r hr => hp r (by omega)) (fun r hr => he r (by omega))
        (fun r hr => hV r (by omega)) (fun r hr => hQ r (by omega))
      rw [mul_assoc,mul_assoc,← mul_sub,norm_mul,Complex.norm_natCast]
      unfold M
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show q l * v (j-l) - q' l * v' (j-l) =
        (q l - q' l)*v (j-l) + q' l*(v (j-l) - v' (j-l)) by ring]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,norm_mul]
      have hD' := hD l hlt
      exact (add_le_add (mul_le_mul hh (hV _ (by omega)) (norm_nonneg _) (by positivity))
        (mul_le_mul (hQ l hlt.le) (he _ (by omega)) (norm_nonneg _) hA)).trans
        (le_of_eq (by ring))
    have hq := hp j le_rfl
    rw [split,split] at hq
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    refine (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans ?_
    rw [← norm_mul]
    let x := prior q v j + q j * v 0 - (prior q' v' j + q' j * v' 0)
    rw [show (q j - q' j) * v 0 = x - (prior q v j - prior q' v' j) -
        q' j * (v 0 - v' 0) by unfold x; ring]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul]
    exact (add_le_add ((norm_sub_le ..).trans (add_le_add hq ht))
      (mul_le_mul (hQ j le_rfl) (he 0 (by omega)) (norm_nonneg _) hA)).trans
      (le_of_eq (by ring))

end C710.Deconvolution.Endpt
