module

public import C710.Proofs.Truncation
public import C710.Proofs.Taylor

@[expose] public section


/-! The denominator gap and weighted spatial tail under truncation, §2.4. -/

noncomputable section
namespace C710.Deconvolution

open Lace Filter Topology Finset

variable {d : ℕ} {f : Site d → ℝ} {c L : ℝ}

/-- D02, lines 335–339. Truncated multiplier and its ℓ¹ error bound. -/
def truncated (f : Site d → ℝ) (L : ℝ) := series (box d L) (fun x => (f x : ℂ))

def errorMass (f : Site d → ℝ) (L : ℝ) :=
  ∑' x, if L < ‖x‖ then |f x| else 0

/-- D02, lines 338–339. Multiplying the ℓ¹ tail by L^(9/4) gives a
quantity tending to zero by the summable weighted moment. -/
theorem truncation_tail (hm : Moment f (9/4) 1) :
    Tendsto (fun L : ℝ => L ^ (9/4 : ℝ) * errorMass f L) atTop (𝓝 0) := by
  let g := fun (L : ℝ) (x : Site d) => L ^ (9/4 : ℝ) * (if L < ‖x‖ then |f x| else 0)
  have ht (x) : Tendsto (fun L => g L x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ‖x‖] with L hL
    simp [g,not_lt.mpr hL]
  have hu := tendsto_tsum_of_dominated_convergence (f := g) (moment_one.mp hm) ht (by
    filter_upwards [eventually_ge_atTop 0] with L hL x
    have hn := weight_nonneg (9/4) x
    unfold g
    split
    · next hx =>
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hL _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hL
          (hx.le.trans (le_add_of_nonneg_left zero_le_one)) (by norm_num)) (abs_nonneg _)
    · simp [mul_nonneg hn (abs_nonneg (f x))])
  simpa only [g, tsum_mul_left, tsum_zero, errorMass] using hu

/-- D02, lines 335–339. Moment 9/4 implies ordinary absolute summability. -/
theorem finite_mass (hm : Moment f (9/4) 1) : Summable f := by
  apply Summable.of_abs
  refine (moment_one.mp hm).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow
    (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num))

/-- D02, lines 335–339. Truncation in the supremum norm gives a
uniform multiplier error at every frequency. -/
theorem truncation_error (hs : Summable f) (L : ℝ) (k : Frequency d) :
    ‖fourier f k - truncated f L k‖ ≤ errorMass f L := by
  let g := fun x => if x ∈ box d L then f x else 0
  have hg : Summable g := summable_of_ne_finset_zero (s := box d L) fun x hx => by simp [g,hx]
  have he : fourier g k = truncated f L k := by
    rw [fourier, tsum_eq_sum (s := box d L) (fun x hx => by simp [g,hx])]
    exact sum_congr rfl fun x hx => by simp [g,hx]
  rw [← he]
  refine (difference hs hg k).trans (le_of_eq (tsum_congr fun x => ?_))
  by_cases hx : L < ‖x‖
  · simp [g,box,Metric.mem_closedBall,hx,not_le.mpr hx]
  simp [g,box,Metric.mem_closedBall,hx,le_of_not_gt hx]

/-- D02, lines 337–339. Uniform lower bound c/2 times the frequency
square outside the excluded ball. -/
theorem truncated_gap (hm : Moment f (9/4) 1) (hc : 0 < c)
    (hg : ∀ k ∈ torusBox d, c * frequencyNorm k ^ 2 ≤ (fourier f k).re) :
    ∀ᶠ L : ℝ in atTop, ∀ k ∈ torusBox d, 1/L ≤ frequencyNorm k →
      c/2 * frequencyNorm k ^ 2 ≤ (truncated f L k).re := by
  filter_upwards [(truncation_tail hm).eventually (gt_mem_nhds (half_pos hc)), eventually_ge_atTop 1]
    with L hL hl k hk hr
  have hp := zero_lt_one.trans_le hl
  have ht : 0 ≤ errorMass f L := tsum_nonneg fun _ => by split <;> simp
  have hq : L^2 ≤ L ^ (9/4 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hl (show (2:ℝ) ≤ 9/4 by norm_num)
  have he : errorMass f L ≤ c/2 * frequencyNorm k ^ 2 := by
    have hh := (mul_le_mul_of_nonneg_right hq ht).trans hL.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hr 2) (half_pos hc).le)
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm]
    exact hh
  have hb := (Complex.re_le_norm _).trans ((truncation_error (finite_mass hm) L k).trans he)
  rw [Complex.sub_re] at hb
  linarith [hg k hk]

/-- D02, lines 339–341. The directional derivatives are bounded by
the second moment independently of the truncation radius. -/
theorem second_uniform (hm : Moment f (9/4) 1) (i : Fin d) (L : ℝ) (k : Frequency d) :
    ‖iteratedDeriv 2 (fun t => truncated f L (k + Pi.single i t)) 0‖ ≤
      ∑' x, bracket x ^ 2 * |f x| := by
  rw [truncated, series_derivative]
  dsimp only [series]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_)
    ((Criterion.second_mass hm).sum_le_tsum (box d L) (fun x _ => by positivity)))
  intro x _
  have hh (a : Frequency d) : ‖character a x‖ = 1 := by simp [character, Complex.norm_exp]
  rw [norm_mul, hh, mul_one, multiplier, norm_mul, norm_pow, norm_mul, Complex.norm_I,
    one_mul, ← Complex.ofReal_intCast, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (Criterion.coordinate_bound x i) 2) (abs_nonneg _)

/-- D02, lines 339–341. The derivative at the origin cancels by pairing
each term with its reflection. Evenness is needed here (X07). -/
theorem first_zero (he : ∀ x, f (-x) = f x) (i : Fin d) (L : ℝ) :
    ∑ x ∈ box d L, multiplier i 1 f x = 0 := by
  have hn (x : Site d) (hx : x ∈ box d L) : -x ∈ box d L := by
    simpa [box, Metric.mem_closedBall] using hx
  have hh : ∑ x ∈ box d L, multiplier i 1 f x = - ∑ x ∈ box d L, multiplier i 1 f x := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun x _ => -x) hn (fun _ _ _ _ h => neg_injective h)
      (fun x hx => ⟨-x, hn x hx, neg_neg _⟩) ?_
    intro x _
    simp [multiplier,he]
  exact neg_eq_self.mp hh.symm

/-- D02, lines 339–341. The first derivative of each truncated even
multiplier is O(|k|) with an explicit constant uniform in L and i. -/
theorem first_uniform (hm : Moment f (9/4) 1) (he : ∀ x, f (-x) = f x)
    (i : Fin d) (L : ℝ) (k : Frequency d) :
    ‖iteratedDeriv 1 (fun t => truncated f L (k + Pi.single i t)) 0‖ ≤
      (d : ℝ) * frequencyNorm k * ∑' x, bracket x ^ 2 * |f x| := by
  rw [truncated, series_derivative]
  simp only [Pi.single_zero, add_zero, series]
  rw [
    ← sub_zero (∑ x ∈ box d L, multiplier i 1 f x * character k x), ← first_zero he i L,
    ← sum_sub_distrib]
  have hk : 0 ≤ frequencyNorm k := Real.sqrt_nonneg _
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    ((Criterion.second_mass hm).sum_le_tsum (box d L) (fun x _ => by positivity))
    (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have hc : ‖character k x - 1‖ ≤ d * (frequencyNorm k * bracket x) :=
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := Symbol.phase k x)).trans ((Real.norm_eq_abs _).le.trans
      (Criterion.phase_bound k x))
  rw [← mul_sub_one, norm_mul]
  have ha : ‖multiplier i 1 f x‖ ≤ |f x| * bracket x := by
    rw [multiplier, norm_mul, pow_one, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_intCast,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Criterion.coordinate_bound x i) (abs_nonneg _)
  exact (mul_le_mul ha hc (norm_nonneg _) (mul_nonneg (abs_nonneg _) (bracket_pos x).le)).trans
    (le_of_eq (by ring))

end C710.Deconvolution
