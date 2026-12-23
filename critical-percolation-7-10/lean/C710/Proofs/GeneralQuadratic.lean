module

public import C710.Proofs.GeneralInterior

@[expose] public section


/-! Recovering the matrix of second moments from the infrared expansion. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
open Symbol

variable {T : Site d → ℝ} {v : ℝ}

/-- D11, lines 391–396. The second moment of each phase is finite
without any coordinate symmetry assumption. -/
theorem square_sum (hm : Moment F (9/4) 1) (k : Frequency d) :
    Summable fun x => F x * phase k x ^ 2 := by
  apply Summable.of_norm_bounded ((second_mass hm).mul_left ((d : ℝ)^2 * frequencyNorm k ^ 2))
  intro x
  have h := pow_le_pow_left₀ (abs_nonneg _) (phase_bound k x) 2
  rw [sq_abs] at h
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (phase k x))]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

/-- D11, lines 391–396. The K08 cosine remainder estimate with an
arbitrary directional second moment in place of the trace formula. -/
theorem directional_error (hm : Moment F (9/4) 1) (hz : fourier F 0 = 0)
    (hv : HasSum (fun x => F x * phase k x ^ 2) v) :
    ‖(fourier F k).re + v / 2‖ ≤
      (∑' x, mass F x * defect (phase k x)) * frequencyNorm k ^ 2 := by
  have h₀ := cosine_sum (finite_mass hm) 0
  rw [hz,Complex.zero_re] at h₀
  have ht : HasSum (fun x => F x * (phase k x ^ 2 / 2) * defect (phase k x))
      ((fourier F k).re + v / 2) := by
    have ht := ((cosine_sum (finite_mass hm) k).sub h₀).add (hv.div_const 2)
    rw [sub_zero] at ht
    refine ht.congr_fun fun x => ?_
    rw [mul_assoc,← cos_defect,show phase 0 x = 0 by simp [phase],Real.cos_zero]
    ring
  have hj : Summable (fun x => mass F x * defect (phase k x)) := by
    have hs' : Summable (mass F) := (second_mass hm).mul_left _
    have hx (x : Site d) : 0 ≤ mass F x := by unfold mass; positivity
    exact hs'.of_nonneg_of_le (fun x => mul_nonneg (hx x) (defect_bounds _).1)
      (fun x => mul_le_of_le_one_right (hx x) (defect_bounds _).2)
  rw [← ht.tsum_eq, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm ht.summable.norm).trans
    (ht.summable.norm.tsum_le_tsum ?_ (hj.mul_right _))
  intro x
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (defect_bounds _).1,
    abs_of_nonneg (show 0 ≤ phase k x ^ 2 / 2 by positivity)]
  have hb := pow_le_pow_left₀ (abs_nonneg _) (phase_bound k x) 2
  rw [sq_abs] at hb
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2)) (abs_nonneg (F x)))
    (defect_bounds _).1).trans ?_
  unfold mass
  exact le_of_eq (by ring)

theorem radial_square (t : ℝ) (k : Frequency d) :
    frequencyNorm (t • k) ^ 2 = t^2 * frequencyNorm k ^ 2 := by
  rw [frequencyNorm,Real.sq_sqrt (by positivity),frequencyNorm,Real.sq_sqrt (by positivity)]
  simp [mul_pow,mul_sum]

/-- D11, lines 391–396. Along every ray, uniqueness of the quadratic
term in (9) fixes the signed second moment at −2c times the square. -/
theorem infrared_moment (h : Data T N F c s) (k : Frequency d) :
    HasSum (fun x => F x * phase k x ^ 2) (-2*c * frequencyNorm k ^ 2) := by
  have hm := (TailError.masses h).2
  have hz : fourier F 0 = 0 := by
    have hh := (h.ir.2.2.1.bound (by norm_num : (0:ℝ) < 1)).self_of_nhds
    simpa [frequencyNorm] using hh
  let M := ∑' x, F x * phase k x ^ 2
  have hM : HasSum (fun x => F x * phase k x ^ 2) M := (square_sum hm k).hasSum
  have ht : Tendsto (fun t : ℝ => t • k) (𝓝[>] 0) (𝓝 0) := by
    have hct : Continuous (fun t : ℝ => t • k) := by fun_prop
    simpa using hct.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have hle : |M / 2 + c * frequencyNorm k ^ 2| ≤ 0 := by
    have hlim : Tendsto (fun e : ℝ => 2*e*frequencyNorm k ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hct : Continuous (fun e : ℝ => 2*e*frequencyNorm k ^ 2) := by fun_prop
      simpa using hct.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    obtain ⟨t,ht₀,ht₁,ht₂⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((ht.eventually (h.ir.2.2.1.bound he)).and
        ((defect_limit hm).comp ht |>.eventually (gt_mem_nhds he)))).exists
    have hs : HasSum (fun x => F x * phase (t • k) x ^ 2) (t^2 * M) := by
      refine (hM.mul_left (t^2)).congr_fun fun x => ?_
      rw [show phase (t • k) x = t * phase k x by simp [phase,mul_sum,mul_assoc]]
      ring
    have ha := (directional_error hm hz hs).trans (mul_le_mul_of_nonneg_right
      ht₂.le (sq_nonneg (frequencyNorm (t • k))))
    have hb := (Complex.abs_re_le_norm _).trans ht₁
    rw [Complex.sub_re,Complex.ofReal_re,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (frequencyNorm (t • k)))] at hb
    rw [Real.norm_eq_abs] at ha
    rw [radial_square] at ha hb
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht₀)
    rw [show t^2 * |M / 2 + c * frequencyNorm k ^ 2| =
      |t^2 * (M / 2 + c * frequencyNorm k ^ 2)| by rw [abs_mul,abs_of_pos (sq_pos_of_pos ht₀)]]
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  have hzero := abs_nonpos_iff.mp hle
  rw [show -2*c * frequencyNorm k ^ 2 = M by linarith]
  exact hM

end C710.Deconvolution.Endpt
