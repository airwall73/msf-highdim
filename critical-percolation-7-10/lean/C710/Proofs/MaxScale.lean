module

public import C710.Proofs.InteriorBounds

@[expose] public section


/-! Selecting the scale and maximal coordinate in the interior argument. -/

noncomputable section
namespace C710.Deconvolution

open Filter Finset Asymptotics Lace
open scoped Topology

variable {d : ℕ} {s A : ℝ} {T : Site d → ℝ}

/-- D10, lines 335–337. Choose a coordinate attaining the box norm. -/
theorem maximal (hd : 7 ≤ d) (x : Site d) : ∃ i, |(x i : ℝ)| = ‖x‖ := by
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset (Fin d)) (fun j => ‖x j‖)
    ⟨⟨0,by omega⟩,mem_univ _⟩
  refine ⟨i,?_⟩
  rw [← Int.norm_eq_abs]
  exact le_antisymm (norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (mem_univ _))

/-- D10, lines 335–337. The scale L tends to infinity on the
Euclidean escape filter, uniformly in direction. -/
theorem scale_escape (hd : 7 ≤ d) : Tendsto (fun x : Site d => ‖x‖) (atInfinity d) atTop := by
  have ht : Tendsto (euclidean (d := d)) (atInfinity d) atTop := tendsto_comap
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  apply tendsto_atTop_mono' _ _ (ht.atTop_div_const (Real.sqrt_pos.mpr hd'))
  refine Eventually.of_forall fun x => (div_le_iff₀ (Real.sqrt_pos.mpr hd')).mpr ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hd'.le,mul_comm]
  calc
    _ ≤ ∑ _ : Fin d, ‖x‖ ^ 2 := by
      apply sum_le_sum
      intro i _
      rw [← sq_abs,← Int.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _
    _ = _ := by simp

/-- D10, lines 379–389. Cancel the exact power from integration by
parts against the loss in the top derivative. -/
theorem cancel_scale {m : ℕ} {L z : ℝ} (hL : 0 < L)
    (h : L^m * z ≤ A * L ^ ((m:ℝ)-s)) : z ≤ A * L ^ (-s) := by
  rw [sub_eq_add_neg,Real.rpow_add hL,Real.rpow_natCast,mul_left_comm] at h
  exact le_of_mul_le_mul_left h (pow_pos hL _)

/-- D10, lines 379–389. Return from L to r=1+L in the stated big-O. -/
theorem to_bracket (hd : 7 ≤ d) (hs : 0 ≤ s) (hA : 0 ≤ A)
    (h : ∀ᶠ x in atInfinity d, ‖T x‖ ≤ A * ‖x‖ ^ (-s)) :
    IsBigO (atInfinity d) T (fun x => bracket x ^ (-s)) := by
  refine isBigO_iff.mpr ⟨A * 2^s,?_⟩
  filter_upwards [h,(scale_escape hd).eventually (eventually_ge_atTop 1)] with x hx hL
  have h₀ : 0 < ‖x‖ := by linarith
  rw [Real.norm_eq_abs (bracket x ^ (-s)),abs_of_nonneg (weight_nonneg _ _),mul_assoc]
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ hA)
  rw [Real.rpow_neg h₀.le,Real.rpow_neg (bracket_pos x).le,← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (bracket_pos x) _),inv_mul_le_iff₀ (Real.rpow_pos_of_pos h₀ _),
    ← Real.mul_rpow h₀.le (by norm_num)]
  apply Real.rpow_le_rpow (bracket_pos x).le _ hs
  unfold bracket
  linarith

end C710.Deconvolution
