module

public import Insertion.BallSymbol

@[expose] public section


/-! A10, lines 890–893. Uniform error of the coefficient sum under
bounded coordinatewise perturbations of the cosine table. -/
noncomputable section
namespace C710.BallCount

open Geometry Numeric Finset

theorem prod_change {ι : Type*} (f g : ι → ℝ) (s : Finset ι)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i-g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have hh : |∏ j ∈ s, f j| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hf j)
    rw [show f i * (∏ j ∈ s, f j) - g i * ∏ j ∈ s, g j =
      (f i-g i)*(∏ j ∈ s, f j) + g i*((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hh)
      ((mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih)

/-- A10. Only coordinates used by the displacement can contribute.
The degree cutoff R makes the error independent of the dimension. -/
theorem estimate_error {d R : ℕ} (hr : 0 < R) (k : Frequency d)
    (u : Fin d → ℕ → ℝ) (hz : ∀ i, u i 0 = 1)
    (hb : ∀ i, ∀ j ≤ R, |u i j| ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hc : ∀ i, ∀ j ∈ Icc 1 R, |u i j - angles k i j| ≤ ε) :
    |estimate R u - stepSymbol (ballSteps d R) k| ≤ R * ε := by
  have ha := ball_admissible d R hr
  have hz' (i) : angles k i 0 = 1 := by simp [angles]
  have hm : 0 ≤ (degree (ballSteps d R) : ℝ) := Nat.cast_nonneg _
  rw [← symbol_formula hr k, product_formula hr u hz, product_formula hr _ hz',
    ← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg hm]
  rcases hm.eq_or_lt with h | h
  · rw [← h,div_zero]
    positivity
  rw [div_le_iff₀ h]
  apply (abs_sum_le_sum_abs _ _).trans
  have hterm (x : Site d) (hx : x ∈ ha.finite.toFinset) :
      |(∏ i, u i (x i).natAbs) - ∏ i, angles k i (x i).natAbs| ≤ R*ε := by
    have hl := (ha.finite.mem_toFinset.mp hx).2
    have hR (i) := (coord_le_l1 x i).trans hl
    refine (prod_change (fun i => u i (x i).natAbs) (fun i => angles k i (x i).natAbs)
      univ (fun i => hb i _ (hR i)) (fun _ => Real.abs_cos_le_one _)).trans ?_
    calc
      _ ≤ ∑ i, ((x i).natAbs : ℝ) * ε := by
        refine sum_le_sum fun i _ => ?_
        by_cases h0 : (x i).natAbs = 0
        · simp [h0,hz,hz']
        have hi : 1 ≤ (x i).natAbs := Nat.one_le_iff_ne_zero.mpr h0
        exact (hc i _ (mem_Icc.mpr ⟨hi,hR i⟩)).trans
          (le_mul_of_one_le_left he (by exact_mod_cast hi))
      _ = (l1 x : ℝ)*ε := by rw [← sum_mul,l1,Nat.cast_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) he
  refine (sum_le_sum hterm).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card _ ha.finite,degree,mul_comm]

end C710.BallCount
