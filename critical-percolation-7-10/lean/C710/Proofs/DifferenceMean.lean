module

public import C710.Proofs.Differences
public import C710.Proofs.Reduction

@[expose] public section


/-! Averaging the Fourier difference over its step size in §2.1. -/

noncomputable section
namespace C710.Tails

open MeasureTheory

variable {d : ℕ} {S : Set (Site d)} {f : Site d → ℝ} {B L : ℝ}

/-- T05, lines 143–145. The sinc function stays strictly below one
outside the unit interval, uniformly in the frequency. -/
theorem sinc_gap : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ |t| → c ≤ 1 - Real.sinc t := by
  obtain ⟨a,ha,hm⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_isMaxOn
    ⟨1,le_rfl,by norm_num⟩ Real.continuous_sinc.continuousOn
  have hp : 0 < a := zero_lt_one.trans_le ha.1
  have hh : Real.sinc a < 1 := by
    rw [Real.sinc_of_ne_zero hp.ne', div_lt_one hp]
    exact Real.sin_lt hp
  refine ⟨min (1-Real.sinc a) (1/2), lt_min (by linarith) (by norm_num), fun t ht => ?_⟩
  rw [← show Real.sinc |t| = Real.sinc t by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, Real.sinc_neg]]
  rcases le_total |t| 2 with h|h
  · exact (min_le_left _ _).trans (sub_le_sub_left (hm (show |t| ∈ Set.Icc (1 : ℝ) 2 from
      ⟨ht,h⟩)) _)
  apply (min_le_right _ _).trans
  have he : Real.sinc |t| ≤ 1/2 := by
    rw [Real.sinc_of_ne_zero (by linarith), div_le_iff₀ (by linarith : 0 < |t|)]
    linarith [Real.sin_le_one |t|]
  linarith

/-- T05, lines 143–145. Integrate the chord square on the unit interval. -/
theorem loss_mean (t : ℝ) (ht : 1 ≤ |t|) :
    (∫ u in (0:ℝ)..1, loss (u*t)) = 2*(1-Real.sinc t) := by
  have hn : t ≠ 0 := by rintro rfl; norm_num at ht
  unfold loss
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (by exact continuous_const.intervalIntegrable _ _)
    (by exact (show Continuous fun u => Real.cos (u*t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_comp_mul_right Real.cos hn,
    integral_cos, Real.sinc_of_ne_zero hn]
  simp [div_eq_mul_inv, mul_comm]

/-- T05, lines 143–145. Integrate (loss−2c)² ≥ 0 to get a uniform
positive lower bound on the average fourth power of the chord. -/
theorem chord_average : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ |t| →
    c ≤ ∫ u in (0:ℝ)..1, loss (u*t) ^ 2 := by
  obtain ⟨c,hc,hs⟩ := sinc_gap
  refine ⟨4*c^2, by positivity, fun t ht => ?_⟩
  have hi : Continuous (fun u => loss (u*t)) := by unfold loss; fun_prop
  have hh := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun u => 4*c*loss (u*t) - 4*c^2) (g := fun u => loss (u*t)^2)
    zero_le_one ((show Continuous _ by unfold loss; fun_prop).intervalIntegrable _ _)
    ((hi.pow 2).intervalIntegrable _ _) (fun u _ => by nlinarith [sq_nonneg (loss (u*t) - 2*c)])
  rw [intervalIntegral.integral_sub (f := fun u => 4*c*loss (u*t))
    ((continuous_const.mul hi).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    loss_mean t ht, intervalIntegral.integral_const, smul_eq_mul] at hh
  nlinarith [mul_le_mul_of_nonneg_left (hs t ht) hc.le]

/-- T05, lines 143–145. Rescale the interval of h to [0,1]. The
integrated weight is at least one on the coordinate tail. -/
theorem coordinates_of_difference (hf : Summable f) (hL : 0 < L)
    (ht : ∀ (i : Fin d) (h : ℝ), 0 ≤ h → h ≤ 1/L → squaredDifference f i h ≤ B/L^3)
    {c : ℝ} (hc : 0 < c) (hm : ∀ t : ℝ, 1 ≤ |t| → c ≤ ∫ u in (0:ℝ)..1, loss (u*t)^2) :
    CoordinateBounds f (B/c) L := by
  intro i
  let W := fun (x : Site d) (u : ℝ) => loss (u*((x i : ℝ)/L))^2
  have hi (x) : Continuous (W x) := by unfold W loss; fun_prop
  refine ⟨fun x => (∫ u in (0:ℝ)..1, W x u) / c, fun x =>
    div_nonneg (intervalIntegral.integral_nonneg zero_le_one
      (fun u _ => sq_nonneg _)) hc.le, fun x hx => ?_, fun s => ?_⟩
  · rw [one_le_div hc]
    apply hm
    rw [abs_div, abs_of_pos hL, one_le_div hL, ← Int.norm_eq_abs]
    exact hx
  have hi' (x) : IntervalIntegrable (fun u => W x u * f x ^ 2) volume 0 1 :=
    ((hi x).mul continuous_const).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun u => ∑ x ∈ s, W x u * f x ^ 2) (g := fun _ => B/L^3)
    zero_le_one ((continuous_finsetSum s (fun x _ => (hi x).mul continuous_const)).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun u hu => by
      refine le_trans ?_ (ht i (u/L) (div_nonneg hu.1 hL.le)
        (div_le_div_of_nonneg_right hu.2 hL.le))
      simpa only [W, div_mul_eq_mul_div, ← mul_div_assoc] using weighted_difference hf i (u/L) s)
  rw [intervalIntegral.integral_finsetSum (f := fun x u => W x u * f x ^ 2) (fun x _ => hi' x),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hh
  simp_rw [intervalIntegral.integral_mul_const] at hh
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_right_comm B c]
  exact div_le_div_of_nonneg_right hh hc.le

end C710.Tails
