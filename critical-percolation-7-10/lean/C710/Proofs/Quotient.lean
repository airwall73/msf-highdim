module

public import C710.Proofs.Symbol
public import C710.Proofs.Numeric
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section


/-! The real multiplier estimates used in §4.2 and §4.3. -/

noncomputable section
namespace C710.Quotient

open MeasureTheory

/-- R12, line 622. The product bound and the one-dimensional estimate of R11
give the time-2n return bound 2/n⁵ in dimension ten for n ≥ 100. -/
theorem return_le {n : ℕ} (hn : 100 ≤ n) {r I : ℝ} (hI : 0 ≤ I)
    (hprod : r ≤ 2 * I ^ 10)
    (hone : 20 ≤ (n : ℝ) / 5 → I ≤ 4 / (9 * Real.sqrt ((n : ℝ) / 5))) :
    r ≤ 2 / (n : ℝ) ^ 5 := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have hi := hone (by linarith)
  have hs : I ^ 2 ≤ 1 / (n : ℝ) := by
    apply (pow_le_pow_left₀ hI hi 2).trans
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  calc
    r ≤ 2 * (I ^ 2) ^ 5 := by rw [← pow_mul]; exact hprod
    _ ≤ 2 * (1 / (n : ℝ)) ^ 5 := by gcongr
    _ = _ := by rw [div_pow, one_pow, mul_one_div]

/-- N20, lines 662–680. Along a coordinate line, the N19 derivative bounds
for F and Φ give the displayed bound on the derivative of their quotient. -/
theorem derivative_le {F Φ : ℝ → ℝ} {x f' φ' j' A B K g M : ℝ}
    (hF : HasDerivAt F f' x) (hΦ : HasDerivAt Φ φ' x)
    (hA : |f'| ≤ |j'| * A) (hB : |φ'| ≤ |j'| * B)
    (hM : |Φ x| ≤ M) (hK : 0 < (1 - F x)⁻¹) (hG : (1 - F x)⁻¹ ≤ K * g) :
    |deriv (fun y => Φ y / (1 - F y)) x| ≤
      |j'| * (B * K * g + M * A * K ^ 2 * g ^ 2) := by
  have hd := (inv_pos.mp hK).ne'
  have hh := (hΦ.fun_div (hF.const_sub 1) hd).deriv
  rw [hh]
  have he : (φ' * (1 - F x) - Φ x * -f') / (1 - F x) ^ 2 =
      φ' * (1 - F x)⁻¹ + Φ x * f' * ((1 - F x)⁻¹) ^ 2 := by
    field_simp
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hK]
  have hM' := (abs_nonneg _).trans hM
  have hf := (abs_nonneg _).trans hA
  have hp := (abs_nonneg _).trans hB
  have ht := mul_le_mul hB hG hK.le hp
  have ht' := mul_le_mul (mul_le_mul hM hA (abs_nonneg _) hM')
    (pow_le_pow_left₀ hK.le hG 2) (sq_nonneg _) (mul_nonneg hM' hf)
  exact (add_le_add ht ht').trans (le_of_eq (by ring))

theorem at_zero (p : unitInterval) :
    (fourier (tau nnSteps p) 0).re = ∑' x, tau nnSteps p x := by
  simp [fourier, character, ← Complex.ofReal_tsum]

/-- N30, lines 747–753. The cross-multiplied N29 identity and M25's positive
numerator and signed increment give the zero-frequency identity, denominator
gap, inverse bound and the actual F₂ ceiling. -/
theorem signed_bound (p : unitInterval) (F Φ R : Frequency 10 → ℝ) {C a b s : ℝ}
    (hId : ∀ k ∈ torusBox 10,
      (fourier (tau nnSteps p) k).re * (1 - F k) = Φ k)
    (hΦ : ∀ k ∈ torusBox 10, 0 < Φ k)
    (hbdd : BddAbove ((fun k => |Φ k|) '' torusBox 10))
    (hsplit : ∀ k ∈ torusBox 10, F k = C + a * stepSymbol nnSteps k + R k)
    (ha : b ≤ a) (hR : ∀ k ∈ torusBox 10,
      s * (1 - stepSymbol nnSteps k) ≤ R 0 - R k) (hbs : 0 < b + s) :
    (1 - F 0 = Φ 0 / (∑' x, tau nnSteps p x)) ∧ 0 < 1 - F 0 ∧
    (∀ k ∈ torusBox 10, (b + s) * (1 - stepSymbol nnSteps k) ≤ 1 - F k) ∧
    (∀ k ∈ torusBox 10, k ≠ 0 → 0 < (1 - F k)⁻¹ ∧
      (1 - F k)⁻¹ ≤ (b + s)⁻¹ * (1 - stepSymbol nnSteps k)⁻¹) ∧
    F2 p ≤ sSup ((fun k => |Φ k|) '' torusBox 10) / (alpha * (b + s)) := by
  have hz : (0 : Frequency 10) ∈ torusBox 10 :=
    ⟨fun _ => neg_nonpos.mpr Real.pi_pos.le, fun _ => Real.pi_pos.le⟩
  have h0 := hId 0 hz
  rw [at_zero] at h0
  have hχ : 0 ≤ ∑' x, tau nnSteps p x := tsum_nonneg fun _ => measureReal_nonneg
  have hp := hΦ 0 hz
  rw [← h0] at hp
  obtain ⟨hx, hf⟩ := (mul_pos_iff.mp hp).resolve_right (fun h => hχ.not_gt h.1)
  have hfin : nnSteps.Finite := (Geometry.ball_admissible 10 1 (by decide)).finite
  have hu (i : Fin 10) : Pi.single i 1 ∈ nnSteps := by
    simp [nnSteps, ballSteps, l1, Pi.single_apply, apply_ite Int.natAbs]
  have hj0 : stepSymbol nnSteps 0 = 1 := by
    have h := Symbol.cosine_loss hfin ⟨_, hu 0⟩ 0
    simp [Symbol.phase] at h
    linarith
  have hn (k : Frequency 10) : 0 ≤ 1 - stepSymbol nnSteps k :=
    sub_nonneg.mpr (abs_le.mp (Symbol.step_abs_le hfin ⟨_, hu 0⟩ k)).2
  have hgap (k) (hk : k ∈ torusBox 10) :
      (b + s) * (1 - stepSymbol nnSteps k) < 1 - F k := by
    have e := hsplit 0 hz
    rw [hj0] at e
    linarith [hsplit k hk, hR k hk, mul_le_mul_of_nonneg_right ha (hn k)]
  refine ⟨(eq_div_iff hx.ne').mpr (by rw [mul_comm]; exact h0), hf,
    fun k hk => (hgap k hk).le, ?_, ?_⟩
  · intro k hk hne
    have h := mul_pos hbs (Symbol.gap_pos hfin hu hk hne)
    refine ⟨inv_pos.mpr (h.trans (hgap k hk)), ?_⟩
    rw [← mul_inv]
    exact inv_anti₀ h (hgap k hk).le
  have hα : 0 < alpha := by norm_num [alpha]
  have hscale (m : ℝ) : alpha * (m / (alpha * (b + s))) = m / (b + s) := by
    field_simp
  rw [F2, inv_mul_le_iff₀ hα, hscale]
  apply csSup_le (Set.Nonempty.image _ ⟨0, hz⟩)
  rintro _ ⟨k, hk, rfl⟩
  have hfk := (mul_nonneg hbs.le (hn k)).trans_lt (hgap k hk)
  have hu' : 0 < (fourier (tau nnSteps p) k).re :=
    pos_of_mul_pos_left ((hId k hk).symm ▸ hΦ k hk) hfk.le
  rw [le_div_iff₀ hbs, mul_comm _ (b + s), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hgap k hk).le hu'.le).trans
    ((le_of_eq ((mul_comm _ _).trans (hId k hk))).trans
      ((le_abs_self _).trans (le_csSup hbdd (Set.mem_image_of_mem _ hk))))

end C710.Quotient
