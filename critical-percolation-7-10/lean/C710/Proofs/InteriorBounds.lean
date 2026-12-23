module

public import C710.Proofs.CriterionCut

@[expose] public section


/-! The walk comparison and the low multiplier bound in the critical application. -/

noncomputable section
namespace C710.Criterion

open Lace Symbol Deconvolution Finset Filter Asymptotics MeasureTheory Topology

variable {d m : ℕ} {S : Set (Site d)} {s : ℝ}

/-- G19, lines 108 and 502–503. Complement the generated lower bound
with a global upper estimate on the same Euclidean frequency scale. -/
theorem walk_upper (hd : 0 < d) (h : Admissible S) :
    ∃ A : ℝ, 0 < A ∧ ∀ k, 1 - stepSymbol S k ≤ A * frequencyNorm k ^ 2 := by
  have hp := card_pos h.finite (steps_exist hd h)
  let B (x : Site d) := ((d : ℝ) * bracket x)^2 / 2
  have hB : 0 ≤ ∑ x ∈ h.finite.toFinset, B x :=
    sum_nonneg fun _ _ => by unfold B; positivity
  refine ⟨1 + (∑ x ∈ h.finite.toFinset, B x) / degree S, by positivity, fun k => ?_⟩
  have hh (x : Site d) : 1 - Real.cos (phase k x) ≤ B x * frequencyNorm k ^ 2 := by
    have ht := mul_nonneg (show 0 ≤ phase k x ^ 2 / 2 by positivity)
      (defect_bounds (phase k x)).1
    rw [← cos_defect] at ht
    have hz := pow_le_pow_left₀ (abs_nonneg _) (phase_bound k x) 2
    rw [sq_abs] at hz
    unfold B
    linarith
  have hb := sum_le_sum (s := h.finite.toFinset) fun x _ => hh x
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← Set.ncard_eq_toFinset_card _ h.finite,
    ← sum_mul] at hb
  rw [step_eq h.finite,one_sub_div hp.ne']
  refine (div_le_div_of_nonneg_right hb hp.le).trans ?_
  rw [mul_div_right_comm,add_mul]
  exact le_add_of_nonneg_left (by positivity)

/-- D11, lines 391–394. The very same reference multiplier as in D15
has the required quadratic coefficient. Higher remainder estimates are separate. -/
theorem reference_taylor (hd : 0 < d) (h : Admissible S) (c₀ : ℝ) :
    IsLittleO (𝓝 0) (fun k => 2*c₀ / variance S * (1-stepSymbol S k) -
      c₀ * frequencyNorm k ^ 2) (fun k : Frequency d => frequencyNorm k ^ 2) := by
  have hv := variance_pos hd h
  refine ((walk_taylor hd h).const_mul_left (2*c₀ / variance S)).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards with k
  field_simp

/-- D09, lines 379–389. At the actual ceiling m = ⌈s⌉ the low terms
cost at most a constant times L^(m−s), including the logarithmic case. -/
theorem low_cost (hd : 2 ≤ d) (hs : s < (d:ℝ)-2) (hm : m = ⌈s⌉₊) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      Integrable (low m L) (torusMeasure d) ∧
      (∫ k, low m L k ∂torusMeasure d) ≤ A * L ^ ((m:ℝ)-s) := by
  have hl : s ≤ (m:ℝ) := hm ▸ Nat.le_ceil s
  have he : m ≤ d-2 := by
    rw [hm,Nat.ceil_le,Nat.cast_sub hd]
    push_cast
    exact hs.le
  rcases lt_or_eq_of_le (show m+2 ≤ d by omega) with ht|ht
  · let A := ∫ k, (‖k‖^(m+2))⁻¹ ∂torusMeasure d
    refine ⟨|A|,abs_nonneg _,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    obtain ⟨hi,hb⟩ := subcritical_low ht L
    exact ⟨hi,hb.trans ((le_abs_self A).trans (le_mul_of_one_le_right
      (abs_nonneg _) (Real.one_le_rpow hL (sub_nonneg.mpr hl))))⟩
  obtain ⟨B,hB⟩ := critical_low (by omega : 0 < d) ht
  have he' : (m:ℝ)+2 = d := by exact_mod_cast ht
  have hp : 0 < (m:ℝ)-s := by linarith
  refine ⟨|B|/((m:ℝ)-s),by positivity,?_⟩
  filter_upwards [hB,eventually_ge_atTop (1:ℝ)] with L hb hL
  refine ⟨hb.1,hb.2.trans ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul (le_abs_self B) (Real.log_le_rpow_div (by positivity) hp)
    (Real.log_nonneg hL) (abs_nonneg _)

end C710.Criterion
