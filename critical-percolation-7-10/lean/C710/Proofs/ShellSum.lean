module

public import C710.Proofs.PeakCharge

@[expose] public section


/-! Sum the shell charges uniformly in the outer cutoff of D03. -/

noncomputable section
namespace C710.TailError

open MeasureTheory Filter Lace Deconvolution Finset
open scoped ENNReal Topology

variable {d : ℕ} {f : Site d → ℝ} {t s L M : ℝ}

open Tails

/-- D03, lines 343–346. Given an inner cutoff there are enough
shells to cover the entire remaining torus. -/
theorem finite_cover (hd : 7 ≤ d) (hL : 1 ≤ L) :
    ∃ N : ℕ, ∀ k ∈ torusBox d, 1/L ≤ frequencyNorm k →
      ∃ n ∈ range N, ((2:ℝ)^n)^6*‖k‖ ≤ 4 ∧ 1 ≤ 16*((2:ℝ)^n)^6*‖k‖ := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (4*(d:ℝ)*L) (by norm_num : (1:ℝ) < 64)
  refine ⟨N,fun k hk h => ?_⟩
  have h₀ := zero_lt_one.trans_le hL
  have ht := (div_le_iff₀ h₀).mp (h.trans (frequency_le (by omega) k))
  have hpos : 0 < ‖k‖ := by
    by_contra! hh
    have he := le_antisymm hh (norm_nonneg _)
    rw [he,mul_zero,zero_mul] at ht
    norm_num at ht
  have h4 : ‖k‖ ≤ 4 := by
    apply le_trans _ Real.pi_lt_four.le
    exact (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨hk.1 i,hk.2 i⟩
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hpos).mpr h4)
    (by norm_num : (1:ℝ) < 64)
  have hlt : n < N := by
    by_contra! hh
    have hm := (hN.trans_le (pow_le_pow_right₀ (by norm_num) hh)).trans_le hn
    have hu := (lt_div_iff₀ hpos).mp hm
    linarith
  refine ⟨n,mem_range.mpr hlt,?_⟩
  rw [show ((2:ℝ)^n)^6 = 64^n by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num]
  rw [div_lt_iff₀ hpos,pow_succ] at hn'
  exact ⟨(le_div_iff₀ hpos).mp hn,by linarith⟩

/-- D03, lines 343–346. Sum a geometric series of charges. No
infinite exchange of an integral with a nonsummable multiplier is used. -/
theorem weighted_bound (hd : 7 ≤ d) (hf : Summable f) (hm : Mass f M) (hM : 0 ≤ M)
    (hL : 1 ≤ L) :
    ∃ g : Frequency d → ℝ, Integrable g (torusMeasure d) ∧
      (∀ k, 0 ≤ g k) ∧
      (∀ k ∈ torusBox d, 1/L ≤ frequencyNorm k → ‖fourier f k‖ * (‖k‖^4)⁻¹ ≤ g k) ∧
      (∫ k, g k ∂torusMeasure d) ≤ ((M+1)*peakMass d + 16^4*M)*2 := by
  obtain ⟨N,hN⟩ := finite_cover hd hL
  have ht (n : ℕ) : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hi n := charge_integral hd hf hm hM (ht n)
  have hp n k := charge_pos f hM (ht n) k
  refine ⟨fun k => ∑ n ∈ range N, charge f M (2^n) k,
    integrable_finsetSum _ (fun n _ => (hi n).1),fun k => sum_nonneg (fun n _ => hp n k),?_,?_⟩
  · intro k hk h
    obtain ⟨n,hn,hu,hl⟩ := hN k hk h
    exact (charge_bound hf hm hM (ht n) hu hl).trans
      (single_le_sum (f := fun m => charge f M (2^m) k) (fun m _ => hp m k) hn)
  rw [integral_finsetSum _ (fun n _ => (hi n).1)]
  apply (sum_le_sum fun n _ => (hi n).2).trans
  simp only [div_eq_mul_inv,← inv_pow,← mul_sum]
  apply mul_le_mul_of_nonneg_left
  · have hh := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
    simpa using (hh.summable.sum_le_tsum (range N) (fun n _ => by positivity)).trans
      (hh.tsum_eq.trans_le (by norm_num : (1-(2:ℝ)⁻¹)⁻¹ ≤ 2))
  have hp' : 0 ≤ peakMass d := mul_nonneg ENNReal.toReal_nonneg (integral_nonneg profile_nonneg)
  positivity

end C710.TailError
