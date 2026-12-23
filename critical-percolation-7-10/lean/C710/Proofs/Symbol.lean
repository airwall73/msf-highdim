module

public import C710.Proofs.Geometry

@[expose] public section


/-! Elementary Fourier estimates used at first exit. -/

noncomputable section
namespace C710.Symbol

open Geometry

variable {d : ℕ} {S : Set (Site d)}

/-- Line 108. Argument of the lattice character. -/
def phase (k : Frequency d) (x : Site d) : ℝ := ∑ i, k i * (x i : ℝ)

theorem phase_unit (k : Frequency d) (j : Fin d) : phase k (Pi.single j 1) = k j := by
  simp [phase, Pi.single_apply]

/-- Lines 108 and 493. The symbol is the arithmetic mean of the cosines. -/
theorem step_eq (h : S.Finite) (k : Frequency d) :
    stepSymbol S k = (∑ x ∈ h.toFinset, Real.cos (phase k x)) / degree S := by
  unfold stepSymbol fourier
  rw [tsum_eq_sum (s := h.toFinset)]
  · rw [Complex.re_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x hx
    rw [stepKernel, Set.indicator_of_mem (h.mem_toFinset.mp hx), Complex.mul_re]
    simp only [character, Complex.exp_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.mul_im, zero_mul, one_mul, mul_zero, zero_add,
      sub_zero, Real.exp_zero, phase, div_eq_mul_inv, mul_comm]
  · intro x hx
    have hn : x ∉ S := fun hx' => hx (h.mem_toFinset.mpr hx')
    simp [stepKernel, hn]

theorem card_pos (h : S.Finite) (hne : S.Nonempty) : 0 < (degree S : ℝ) := by
  exact_mod_cast (Set.ncard_pos h).mpr hne

/-- S10, lines 492–493. The absolute value of the step symbol is at most one. -/
theorem step_abs_le (h : S.Finite) (hne : S.Nonempty) (k : Frequency d) :
    |stepSymbol S k| ≤ 1 := by
  have hd := card_pos h hne
  rw [step_eq h, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
  calc
    _ ≤ ∑ x ∈ h.toFinset, |Real.cos (phase k x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ h.toFinset, (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
    _ = _ := by simp [degree, Set.ncard_eq_toFinset_card _ h]

/-- S10, line 493. The D-weighted cosine loss is exactly 1 − j. -/
theorem cosine_loss (h : S.Finite) (hne : S.Nonempty) (k : Frequency d) :
    ∑' x, stepKernel S x * (1 - Real.cos (phase k x)) = 1 - stepSymbol S k := by
  rw [tsum_eq_sum (s := h.toFinset), step_eq h]
  · calc
      _ = (∑ x ∈ h.toFinset, (1 - Real.cos (phase k x))) / degree S := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x hx => by
          rw [stepKernel, Set.indicator_of_mem (h.mem_toFinset.mp hx), div_eq_mul_inv, mul_comm]
      _ = _ := by
        rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Set.ncard_eq_toFinset_card _ h]
        exact congrArg (fun t => t - _) (div_self (card_pos h hne).ne')
  · intro x hx
    have hn : x ∉ S := fun hx' => hx (h.mem_toFinset.mpr hx')
    simp [stepKernel, hn]

/-- G19, lines 108 and 502–503. For steps containing the unit axes, a nonzero
frequency in the centered box has at least one strict cosine loss. -/
theorem gap_pos (h : S.Finite) (hu : ∀ i, Pi.single i 1 ∈ S)
    {k : Frequency d} (hk : k ∈ torusBox d) (hn : k ≠ 0) :
    0 < 1 - stepSymbol S k := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := Function.ne_iff.mp hn
  have hle : |k i| ≤ Real.pi := abs_le.mpr ⟨hk.1 i, hk.2 i⟩
  have hlt : Real.cos (phase k (Pi.single i 1)) < 1 := by
    rw [phase_unit]
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hle (abs_pos.mpr hi)
  rw [sub_pos, step_eq h, div_lt_iff₀ (card_pos h ⟨_, hu i⟩), one_mul]
  calc
    _ < ∑ _x ∈ h.toFinset, (1 : ℝ) :=
      Finset.sum_lt_sum (fun _ _ => Real.cos_le_one _) ⟨_, h.mem_toFinset.mpr (hu i), hlt⟩
    _ = _ := by simp [degree, Set.ncard_eq_toFinset_card _ h]

/-- Lines 108 and 525–526. Absolute summation uniformly bounds the real part. -/
theorem fourier_le (f : Site d → ℝ) (k : Frequency d) :
    (fourier f k).re ≤ ∑' x, ‖f x‖ := by
  apply (Complex.re_le_norm _).trans
  unfold fourier
  by_cases h : Summable (fun x => (f x : ℂ) * character k x)
  · simpa [norm_mul, character, Complex.norm_exp] using norm_tsum_le_tsum_norm h.norm
  · rw [tsum_eq_zero_of_not_summable h, norm_zero]
    exact tsum_nonneg fun _ => norm_nonneg _

/-- Lines 525–526 and 541. The definition of F₂ gives the claimed pointwise
bound through the strict gap at every nonzero frequency. -/
theorem fourier_of_F2 {p : unitInterval} {g : ℝ} (h : F2 p ≤ g)
    {k : Frequency 10} (hk : k ∈ torusBox 10) (hn : k ≠ 0) :
    (fourier (tau nnSteps p) k).re ≤ alpha * g / (1 - stepSymbol nnSteps k) := by
  have hf : nnSteps.Finite := (ball_admissible 10 1 (by decide)).finite
  have hu (i : Fin 10) : Pi.single i 1 ∈ nnSteps := by
    simp [nnSteps, ballSteps, l1, Pi.single_apply, apply_ite Int.natAbs]
  let f := fun k => (1 - stepSymbol nnSteps k) * (fourier (tau nnSteps p) k).re
  have hb : BddAbove (f '' torusBox 10) := by
    refine ⟨2 * ∑' x, ‖tau nnSteps p x‖, ?_⟩
    rintro _ ⟨l, _, rfl⟩
    obtain ⟨hl, hr⟩ := abs_le.mp (step_abs_le hf ⟨_, hu 0⟩ l)
    exact mul_le_mul_of_nonneg_left (fourier_le _ _) (sub_nonneg.mpr hr) |>.trans
      (mul_le_mul_of_nonneg_right (by linarith) (tsum_nonneg fun _ => norm_nonneg _))
  have ha : 0 < alpha := by norm_num [alpha]
  rw [le_div_iff₀ (gap_pos hf hu hk hn), mul_comm]
  exact (le_csSup hb (Set.mem_image_of_mem f hk)).trans ((inv_mul_le_iff₀ ha).mp h)

end C710.Symbol
