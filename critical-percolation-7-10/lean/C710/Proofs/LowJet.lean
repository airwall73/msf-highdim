module

public import C710.Proofs.FourierCharge

@[expose] public section


/-! D02 in the scaled variables of the quotient rule. -/

noncomputable section
namespace C710.Deconvolution.Jet

open MeasureTheory Filter Lace Criterion

variable {d j : ℕ} {s L B : ℝ} {N F f : Site d → ℝ} {i : Fin d}
  {k : Frequency d} {w : Frequency d → ℝ}

theorem Scale.increase {A : ℝ} {H : ℕ → ℝ} {x : ℂ}
    (h : Scale H A j x) (hb : A ≤ B) (hh : 0 ≤ H j) : Scale H B j x :=
  ⟨fun hj => (h.1 hj).trans hb, fun hj => (h.2 hj).trans (mul_le_mul_of_nonneg_right hb hh)⟩

theorem scaled_size (hk : 0 < frequencyNorm k) (j : ℕ) (f : Site d → ℝ) :
    ‖scaled (frequencyNorm k) (frequencyNorm k ^ 2)⁻¹ (line i k (truncated f L)) j‖ =
      frequencyNorm k ^ ((j:ℝ)-2) * size L i k j f := by
  rw [scaled_norm hk.le (by positivity),size_eq,Real.rpow_sub hk,
    Real.rpow_natCast,Real.rpow_two,div_eq_mul_inv,mul_comm (frequencyNorm k ^ j)]

/-- D06, lines 357–364. Normalize positive-order derivatives by
r^(j−2), using the vanishing gradient from evenness for j = 1. -/
theorem positive_orders (h : LowDerivatives f) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ L i k, 0 < frequencyNorm k →
      ∀ (H : ℕ → ℝ), (∀ j : ℕ, frequencyNorm k ^ ((j:ℝ)-2) * size L i k j f ≤ H j) →
      ∀ j, 0 < j → Scale H A j
        (scaled (frequencyNorm k) (frequencyNorm k ^ 2)⁻¹ (line i k (truncated f L)) j) := by
  obtain ⟨C,hC⟩ := h
  let A := max 1 (max C (d*C))
  have hA : 1 ≤ A := le_max_left ..
  refine ⟨A,hA,?_⟩
  intro L i k hk H hH j hj
  unfold Scale
  rw [scaled_size hk]
  constructor
  · intro hj'
    rw [← size_eq]
    have h' := hC L k i
    have hp : d*C ≤ A := (le_max_right ..).trans (le_max_right ..)
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
    · rw [Nat.cast_one,show (1:ℝ)-2 = -1 by norm_num,Real.rpow_neg_one,inv_mul_le_iff₀ hk]
      exact h'.2.trans ((le_of_eq (by ring : d * frequencyNorm k * C =
        frequencyNorm k * (d*C))).trans (mul_le_mul_of_nonneg_left hp hk.le))
    · norm_num
      exact h'.1.trans ((le_max_left ..).trans (le_max_right ..))
  · intro _
    have hn : 0 ≤ frequencyNorm k ^ ((j:ℝ)-2) * size L i k j f := by unfold size; positivity
    exact (hH j).trans (le_mul_of_one_le_left (hn.trans (hH j)) hA)

theorem trunc_norm (hf : Summable f) (L : ℝ) (k : Frequency d) :
    ‖truncated f L k‖ ≤ ∑' x, ‖f x‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
    (hf.norm.sum_le_tsum _ (fun _ _ => norm_nonneg _)))
  exact fun x _ => by simp [HY.unit_mode]

/-- D06, lines 357–364. The numerator carries r^j instead of
r^(j−2). Its first derivative needs only a uniform bound, even
for data without the symmetry discussed in X07. -/
theorem numerator_orders (hd : 7 ≤ d) (hm : Moment f (9/4) 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ L i k, k ∈ torusBox d → 0 < frequencyNorm k →
      ∀ (H : ℕ → ℝ), (∀ j : ℕ, frequencyNorm k ^ ((j:ℝ)-2) * size L i k j f ≤ H j) →
      ∀ j, Scale H A j (scaled (frequencyNorm k) 1 (line i k (truncated f L)) j) := by
  let R := 1 + d * Real.pi
  let B := ∑' x, bracket x ^ 2 * |f x|
  have hB : 0 ≤ B := tsum_nonneg fun _ => by positivity
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  refine ⟨R^2 * (1+B),one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR)
    (le_add_of_nonneg_right hB),?_⟩
  intro L i k hk hr H hH j
  have hl : ‖k‖ ≤ Real.pi := (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr
    fun i => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hk.1 i,hk.2 i⟩
  have hu : frequencyNorm k ≤ R := (frequency_le (by omega) k).trans
    ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))
  unfold Scale
  rw [scaled_norm hr.le zero_le_one,one_mul,size_eq]
  constructor
  · intro hj
    have hj : j ≤ 2 := by omega
    refine mul_le_mul ((pow_le_pow_left₀ hr.le hu _).trans (pow_le_pow_right₀ hR hj))
      (le_trans ?_ (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _) (sq_nonneg _)
    unfold size series
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
      ((second_mass hm).sum_le_tsum _ (fun _ _ => by positivity)))
    intro x _
    rw [norm_mul,HY.unit_mode,mul_one,multiplier,norm_mul,norm_pow,norm_mul,Complex.norm_I,
      one_mul,← Complex.ofReal_intCast,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _)
      (coordinate_bound x i) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj)) (abs_nonneg _)
  · intro _
    have hp : 0 ≤ frequencyNorm k ^ ((j:ℝ)-2) * size L i k j f := by unfold size; positivity
    have hb := mul_le_mul ((pow_le_pow_left₀ hr.le hu 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right hB))) (hH j) hp
      (by positivity : 0 ≤ R^2 * (1+B))
    rw [← mul_assoc,Real.rpow_sub hr,Real.rpow_natCast,Real.rpow_two,
      mul_div_cancel₀ _ (by positivity)] at hb
    exact hb

end C710.Deconvolution.Jet
