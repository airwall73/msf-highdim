module

public import Insertion.LoopInside

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. First and centered differences of the step symbol. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open MeasureTheory Torus Numeric Inversion Finset
open scoped ComplexConjugate
variable {S : Set (Site d)} {f : Site d → ℝ} {v : Frequency d → ℂ}

open C710.Symbol Criterion

theorem angle_quad (x y t : ℝ) : 2*t*(Real.cos x-Real.cos y) ≤
    t^2*(1-Real.cos (x-y)) + 2*((1-Real.cos x)+(1-Real.cos y)) := by
  have he : (Real.cos x-Real.cos y)^2 = (1-Real.cos (x-y))*(1-Real.cos (x+y)) := by
    rw [Real.cos_sub,Real.cos_add]
    linarith only [congrArg (fun u => u * Real.sin y ^ 2) (Real.sin_sq_add_cos_sq x),
      congrArg (fun u => u * Real.cos x ^ 2) (Real.sin_sq_add_cos_sq y),
      Real.sin_sq_add_cos_sq y]
  have hh : 1-Real.cos (x+y) ≤ 2*((1-Real.cos x)+(1-Real.cos y)) := by
    rw [Real.cos_add]
    linarith [Real.sin_sq_add_cos_sq x,Real.sin_sq_add_cos_sq y,
      sq_nonneg (Real.sin x-Real.sin y),sq_nonneg (2-Real.cos x-Real.cos y)]
  rcases (Real.cos_le_one (x-y)).eq_or_lt with ha | ha
  · rw [ha,sub_self,zero_mul] at he
    have hx := sub_eq_zero.mp (sq_eq_zero_iff.mp he)
    rw [ha,hx]
    linarith [Real.cos_le_one y]
  apply le_trans _ (add_le_add le_rfl hh)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  linarith only [he,sq_nonneg (t*(1-Real.cos (x-y))-(Real.cos x-Real.cos y))]

theorem symbol_sq (h : Admissible S) (hn : S.Nonempty) (a b : Frequency d)
    (hg : 0 < 1-stepSymbol S (a-b)) :
    (stepSymbol S a-stepSymbol S b)^2 ≤
      (1-stepSymbol S (a-b))*(2*((1-stepSymbol S a)+(1-stepSymbol S b))) := by
  have hs : Summable (stepKernel S) := by
    apply summable_of_ne_finset_zero (s := h.finite.toFinset)
    intro x hx
    simp [stepKernel,show x ∉ S from fun hy => hx (h.finite.mem_toFinset.mpr hy)]
  have ht (x) : 0 ≤ stepKernel S x := by by_cases hx : x ∈ S <;> simp [stepKernel,hx]
  have he (k) : HasSum (fun x => stepKernel S x * weight k x) (1-stepSymbol S k) := by
    simpa only [weight,cosine_loss h.finite hn] using (Angular.loss_sum hs k).summable.hasSum
  have hh (t : ℝ) : 2*t*(stepSymbol S a-stepSymbol S b) ≤
      t^2*(1-stepSymbol S (a-b)) + 2*((1-stepSymbol S a)+(1-stepSymbol S b)) := by
    refine hasSum_le (fun x => ?_) (((cosine_sum hs a).sub (cosine_sum hs b)).mul_left (2*t))
      (((he (a-b)).mul_left (t^2)).add (((he a).add (he b)).mul_left 2))
    unfold weight
    rw [show phase (a-b) x = phase a x - phase b x by simp [phase,sub_mul,sum_sub_distrib]]
    linarith only [mul_le_mul_of_nonneg_left (angle_quad (phase a x) (phase b x) t) (ht x)]
  have hu := hh ((stepSymbol S a-stepSymbol S b)/(1-stepSymbol S (a-b)))
  field_simp at hu
  linarith only [hu]

theorem symbol_drop (h : Admissible S) (hn : S.Nonempty) (k l : Frequency d) :
    |drop (stepSymbol S) k l| ≤ 1-stepSymbol S k := by
  have hs : Summable (stepKernel S) := by
    apply summable_of_ne_finset_zero (s := h.finite.toFinset)
    intro x hx
    simp [stepKernel,show x ∉ S from fun hy => hx (h.finite.mem_toFinset.mpr hy)]
  have ht (x) : 0 ≤ stepKernel S x := by by_cases hx : x ∈ S <;> simp [stepKernel,hx]
  have hh := ((cosine_sum hs l).sub
    (((cosine_sum hs (l+k)).add (cosine_sum hs (l-k))).div_const 2))
  have he := (Angular.loss_sum hs k).summable.hasSum
  rw [cosine_loss h.finite hn k] at he
  apply abs_le.mpr
  constructor
  · refine hasSum_le (fun x => ?_) he.neg hh
    rw [show phase (l+k) x = phase l x + phase k x by simp [phase,add_mul,sum_add_distrib],
      show phase (l-k) x = phase l x - phase k x by simp [phase,sub_mul,sum_sub_distrib],
      Real.cos_add,Real.cos_sub]
    linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (phase l x))
      (mul_nonneg (ht x) (sub_nonneg.mpr (Real.cos_le_one (phase k x))))]
  refine hasSum_le (fun x => ?_) hh he
  rw [show phase (l+k) x = phase l x + phase k x by simp [phase,add_mul,sum_add_distrib],
    show phase (l-k) x = phase l x - phase k x by simp [phase,sub_mul,sum_sub_distrib],
    Real.cos_add,Real.cos_sub]
  linarith [mul_le_of_le_one_right (mul_nonneg (ht x)
    (sub_nonneg.mpr (Real.cos_le_one (phase k x)))) (Real.cos_le_one (phase l x))]

end C710.HKS.Gap
