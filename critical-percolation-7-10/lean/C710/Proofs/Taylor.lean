module

public import C710.Proofs.Isotropy
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section


/-! The small-frequency Taylor remainder in (9), with an absolute second moment. -/

noncomputable section
namespace C710.Criterion

open Lace Symbol Filter Topology Asymptotics

variable {d : ℕ} {S : Set (Site d)} {F f : Site d → ℝ}
  {p : ℕ → unitInterval} {u : ℕ → Site d → ℝ}

/-- K08, line 312. The cosine error divided by half the phase square,
extended continuously through zero. -/
def defect (t : ℝ) : ℝ := 1 - Real.sinc (t/2) ^ 2

/-- K08, line 312. The relative error lies between zero and one. -/
theorem defect_bounds (t : ℝ) : 0 ≤ defect t ∧ defect t ≤ 1 := by
  unfold defect
  have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (t/2)) 2
  rw [sq_abs, one_pow] at hs
  exact ⟨sub_nonneg.mpr hs, sub_le_self _ (sq_nonneg _)⟩

/-- K08, line 312. The half-angle formula isolates the quadratic term. -/
theorem cos_defect (t : ℝ) : Real.cos t - 1 + t^2 / 2 = t^2 / 2 * defect t := by
  have hs : Real.sin (t/2) = (t/2) * Real.sinc (t/2) := by
    by_cases h : t/2 = 0
    · simp [h]
    rw [Real.sinc_of_ne_zero h, mul_div_cancel₀ _ h]
  have hc := Real.cos_two_mul_eq_one_sub (t/2)
  rw [mul_div_cancel₀ _ two_ne_zero, hs] at hc
  rw [hc, defect]
  ring

/-- K08, line 312. Bounding the phase by the frequency norm times the
box weight avoids any division by the frequency at zero. -/
theorem phase_bound (k : Frequency d) (x : Site d) :
    |phase k x| ≤ (d : ℝ) * (frequencyNorm k * bracket x) := by
  unfold phase
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _i : Fin d, frequencyNorm k * bracket x) ?_ (by simp)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  have hk := (norm_le_pi_norm k i).trans (Marked.norm_le k)
  rw [Real.norm_eq_abs] at hk
  exact mul_le_mul hk (coordinate_bound x i) (abs_nonneg _) (Real.sqrt_nonneg _)

/-- K08, line 312. A summable majorant independent of frequency. -/
def mass (F : Site d → ℝ) (x : Site d) := (d : ℝ)^2 / 2 * (bracket x ^ 2 * |F x|)

/-- K08, line 312. The normalized cosine error tends to zero in the
weighted sum by dominated convergence. -/
theorem defect_limit (hm : Moment F (9/4) 1) :
    Tendsto (fun k => ∑' x, mass F x * defect (phase k x)) (𝓝 0) (𝓝 0) := by
  have hs : Summable (mass F) := (second_mass hm).mul_left _
  have hl (x : Site d) : Tendsto (fun k => mass F x * defect (phase k x)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun k => mass F x * defect (phase k x)) := by
      unfold defect phase
      fun_prop
    simpa [defect, phase] using hc.tendsto 0
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun k x => mass F x * defect (phase k x)) hs hl (Eventually.of_forall fun k x => by
      have hx : 0 ≤ mass F x := by unfold mass; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (defect_bounds _).1)]
      exact mul_le_of_le_one_right hx (defect_bounds _).2)
  simpa using ht

/-- K08, lines 312–315. The real Fourier series is the cosine series. -/
theorem cosine_sum (hs : Summable F) (k : Frequency d) :
    HasSum (fun x => F x * Real.cos (phase k x)) (fourier F k).re := by
  refine (Complex.hasSum_re (summable_series hs k).hasSum).congr_fun fun x => ?_
  simp [character, Complex.exp_re, phase]

/-- K08, lines 312–315. Sum the exact remainder at fixed frequency. -/
theorem remainder_sum (hs : Summable F) (hm : Moment F (9/4) 1)
    (hi : Isotropic F) (hz : fourier F 0 = 0) (k : Frequency d) :
    HasSum (fun x => F x * (phase k x ^ 2 / 2) * defect (phase k x))
      ((fourier F k).re + (((∑' x, F x * euclidean x ^ 2) / d) * frequencyNorm k ^ 2) / 2) := by
  have h₀ := cosine_sum hs 0
  rw [hz, Complex.zero_re] at h₀
  have ht := ((cosine_sum hs k).sub h₀).add ((phase_moment hm hi k).div_const 2)
  rw [sub_zero] at ht
  refine ht.congr_fun fun x => ?_
  rw [mul_assoc, ← cos_defect, show phase 0 x = 0 by simp [phase], Real.cos_zero]
  ring

/-- K08, line 312. Absolute control of the Taylor error by a quantity
that is little-o of the frequency square. -/
theorem remainder_bound (hs : Summable F) (hm : Moment F (9/4) 1)
    (hi : Isotropic F) (hz : fourier F 0 = 0) (k : Frequency d) :
    ‖(fourier F k).re + (((∑' x, F x * euclidean x ^ 2) / d) * frequencyNorm k ^ 2) / 2‖ ≤
      (∑' x, mass F x * defect (phase k x)) * frequencyNorm k ^ 2 := by
  have ht := remainder_sum hs hm hi hz k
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

/-- K08, lines 309–316. The critical Fourier multiplier has precisely
the isotropic expansion (9) for every limit selected in K01. -/
theorem taylor (h : Admissible S) (he : Equation S p u) (hc : Converges u f)
    (hm : Moment f (9/4) 1) (hz : fourier (denominator S (zc S) f) 0 = 0) :
    Taylor S f := by
  let F := denominator S (zc S) f
  have hi : Isotropic F := denominator_symmetry h he hc
  have hF : Moment F (9/4) 1 := denominator_moment h.finite _ (by norm_num) (by norm_num) hm
  have hs : Summable F := (hasSum_ite_eq (0 : Site d) (1 : ℝ)).summable.sub
    ((average_summable h.finite (numerator_sum hc.target)).mul_left _)
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [(defect_limit hF).eventually (gt_mem_nhds hε)] with k hk
  rw [← Inversion.real_fourier hi.even k, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs (frequencyNorm k ^ 2), abs_of_nonneg (sq_nonneg _), curvature_trace]
  convert (remainder_bound hs hF hi hz k).trans
    (mul_le_mul_of_nonneg_right hk.le (sq_nonneg _)) using 2
  unfold F
  ring

end C710.Criterion
