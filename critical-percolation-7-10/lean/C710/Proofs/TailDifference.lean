module

public import C710.Proofs.LineDifference
public import C710.Proofs.TailScale

@[expose] public section


/-! Estimates in the two frequency regions of §2.1. -/

noncomputable section
namespace C710.Tails

open MeasureTheory Filter

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {k : Frequency d} {C L h : ℝ}

/-- T03, lines 136–142. The centered evaluation of the forward difference. -/
def diff (f : Site d → ℝ) (i : Fin d) (h : ℝ) (k : Frequency d) :=
  forward f i h (k - Pi.single i h)

/-- T03, line 142. Recenter to expose both shifted singularities. -/
theorem center (f : Site d → ℝ) (i : Fin d) (h : ℝ) (k : Frequency d) :
    diff f i h k = fourier f (k+Pi.single i h) - 2*fourier f k +
      fourier f (k + -Pi.single i h) := by
  rw [diff, forward, sub_add_cancel, sub_eq_add_neg k]

/-- T03, line 142. Inside the small ball all three shifted frequencies
are in the original box. Each is controlled by its own localized peak. -/
theorem near_term (hd : 7 ≤ d) (hL : 8 ≤ L) (hC : 0 < C) (hf : fourierBound S p C)
    (hk : L*‖k‖ < 4) {v : Frequency d} (hv : ‖v‖ ≤ 1/L) (hn : k+v ≠ 0) :
    ‖fourier (tau S p) (k+v)‖^2 ≤ C^2 * peak L v k := by
  have hp : 0 < L := by linarith
  have hl : L*‖k+v‖ < 6 := by
    have ht := (le_div_iff₀ hp).mp hv
    linarith [mul_le_mul_of_nonneg_left (norm_add_le k v) hp.le]
  have hb : k+v ∈ torusBox d := by
    have hh : ‖k+v‖ ≤ Real.pi := by
      have ht : ‖k+v‖ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hL (norm_nonneg (k+v))]
      linarith [Real.pi_gt_three]
    have hi (j) := abs_le.mp (show |(k+v) j| ≤ Real.pi from
      (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm (k+v) j).trans hh))
    exact ⟨fun j => (hi j).1, fun j => (hi j).2⟩
  have hm : L • (k+v) ∈ Metric.ball (0 : Frequency d) 6 := by
    rwa [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  refine (pow_le_pow_left₀ (norm_nonneg _) (Marked.zeroth hd hC hf hb hn) 2).trans ?_
  rw [peak, profile, Set.indicator_of_mem hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by split <;> positivity)) (by positivity))
    (sq_nonneg C))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_pow, mul_inv, ← mul_assoc (L^4),
    mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), one_mul, div_pow, ← pow_mul, div_eq_mul_inv]

/-- T03, line 142. A scalar squared triangle bound on the coefficients
1, −2, 1 of the difference. -/
theorem three_terms (a b c : ℂ) :
    ‖a - 2*b + c‖^2 ≤ 8*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  have ht := (norm_add_le (a-2*b) c).trans (add_le_add (norm_sub_le a (2*b)) le_rfl)
  rw [norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num] at ht
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  nlinarith [sq_nonneg (‖a‖-‖b‖), sq_nonneg (‖b‖-‖c‖), sq_nonneg (‖a‖-‖c‖)]

/-- T03, lines 136–142. In the outer region use the shifted IF bound
twice. This retains h⁴ in the squared estimate. -/
theorem far_difference (hL : 8 ≤ L) (hC : 0 < C) (hf : fourierBound S p C)
    (hk : k ∈ torusBox d) (hr : 4 ≤ L*‖k‖) (i : Fin d) (hh : 0 ≤ h) (hh' : h ≤ 1/L) :
    ‖diff (tau S p) i h k‖^2 ≤ (256*C^2) / (L^4 * ‖k‖^8) := by
  have hp : 0 < L := by linarith
  have hn := pos_of_mul_pos_right (by linarith : 0 < L*‖k‖) hp.le
  have hh₁ : h ≤ 1 := hh'.trans ((div_le_iff₀ hp).mpr (by linarith))
  have hh₂ : h ≤ ‖k‖/2 := hh'.trans ((div_le_iff₀ hp).mpr (by linarith))
  let F := fun t => fourier (tau S p) (k+Pi.single i t)
  have ht := second_difference (f := F) (C := C/(‖k‖/2)^4) hh (fun t ht =>
    shifted_bound hC hf hk i ((abs_le.mpr ht).trans hh₁) hn ((abs_le.mpr ht).trans hh₂))
  have he : diff (tau S p) i h k = F h - 2 * F 0 + F (-h) := by
    simp only [center, F, Pi.single_zero, add_zero, Pi.single_neg]
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  refine le_trans (b := (C/(‖k‖/2)^4 * (1/L) * (1/L))^2) (by gcongr) ?_
  exact le_of_eq (by ring)

/-- T03, lines 139–142. Control the rescaled exterior kernel by the
profile in dimension seven, and by the integrable seventh power above it. -/
theorem outer_scale (hL : 8 ≤ L) (hr : 4 ≤ L*‖k‖) :
    1 / (L^4 * ‖k‖^8) ≤ 256 * peak L 0 k + outer k / L^3 := by
  have hp : 0 < L := by linarith
  have hn := pos_of_mul_pos_right (by linarith : 0 < L*‖k‖) hp.le
  by_cases he : d = 7
  · apply le_add_of_le_of_nonneg _ (div_nonneg (outer_nonneg _) (by positivity))
    rw [peak, add_zero, profile, ite_eq_left he, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    have hb : 1 / (L^4 * ‖k‖^8) ≤ 256 * (L^4 * ((1+L*‖k‖)^8)⁻¹) := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      refine (pow_le_pow_left₀ (by positivity) (by linarith : 1+L*‖k‖ ≤ 2*(L*‖k‖)) 8).trans ?_
      exact le_of_eq (by ring)
    exact hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => by positivity) _))
      (by positivity)) (by norm_num))
  apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (peak_nonneg _ _ _))
  rw [outer, ite_eq_right he, inv_eq_one_div]
  field_simp
  linarith

/-- T03, lines 136–142. Common nonnegative bound for both regions. -/
def major (L : ℝ) (v k : Frequency d) :=
  peak L v k + peak L 0 k + peak L (-v) k + outer k / L^3

/-- T03, line 142. Sum the three shifted point bounds on the small ball. -/
theorem near_bound (hd : 7 ≤ d) (hL : 8 ≤ L) (hC : 0 < C) (hf : fourierBound S p C)
    (hk : L*‖k‖ < 4) (i : Fin d) (hh : 0 ≤ h) (hh' : h ≤ 1/L)
    (hn : k ≠ 0) (hp : k + Pi.single i h ≠ 0) (hm : k + -Pi.single i h ≠ 0) :
    ‖diff (tau S p) i h k‖^2 ≤ 65536 * C^2 * major L (Pi.single i h) k := by
  have hL' : 0 < L := by linarith
  let v : Frequency d := Pi.single i h
  have hv : ‖v‖ ≤ 1/L := by rwa [show ‖v‖ = h by simp [v, Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg hh]]
  have h₁ := near_term hd hL hC hf hk hv hp
  have h₂ := near_term hd hL hC hf hk (v := 0) (by simp; positivity) (by simpa using hn)
  have h₃ := near_term hd hL hC hf hk (v := -v) (by rwa [norm_neg]) hm
  rw [add_zero] at h₂
  rw [center]
  refine (three_terms _ _ _).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h₁ h₂) h₃) (by norm_num : (0 : ℝ) ≤ 8)).trans ?_)
  have hs := add_nonneg (add_nonneg (peak_nonneg L v k) (peak_nonneg L 0 k)) (peak_nonneg L (-v) k)
  simp only [← mul_add, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg C))
    (le_add_of_nonneg_right (div_nonneg (outer_nonneg _) (by positivity))) hs (by positivity)

/-- T03, lines 136–142. Bound the outer contribution by the same
majorant, with a constant uniform in the shift size. -/
theorem far_bound (hL : 8 ≤ L) (hC : 0 < C) (hf : fourierBound S p C)
    (hk : k ∈ torusBox d) (hr : 4 ≤ L*‖k‖) (i : Fin d) (hh : 0 ≤ h) (hh' : h ≤ 1/L) :
    ‖diff (tau S p) i h k‖^2 ≤ 65536 * C^2 * major L (Pi.single i h) k := by
  have hp : 0 < L := by linarith
  have ht := far_difference hL hC hf hk hr i hh hh'
  rw [div_eq_mul_one_div] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left (outer_scale hL hr)
    (by positivity : 0 ≤ 256*C^2)).trans ?_)
  rw [show 65536*C^2 = 256*C^2*256 by ring, mul_assoc (256*C^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold major
  linarith [peak_nonneg L (Pi.single i h) k, peak_nonneg L (-Pi.single i h) k,
    div_nonneg (outer_nonneg k) (by positivity : 0 ≤ L^3)]

end C710.Tails
