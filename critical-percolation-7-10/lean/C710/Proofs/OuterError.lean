module

public import C710.Proofs.ShellSum

@[expose] public section


/-! Weighted multiplier error from the spatial five-thirds moment. -/

noncomputable section
namespace C710.TailError

open MeasureTheory Filter Lace Deconvolution Finset
open scoped ENNReal Topology

variable {d : ℕ} {f : Site d → ℝ} {t s L M : ℝ}

open Tails

def outside (f : Site d → ℝ) (s L : ℝ) (x : Site d) :=
  L^s * (if L < ‖x‖ then f x else 0)

/-- D03, lines 343–346. Weighted spatial tail majorizes the coefficients
after multiplication by L^s. -/
theorem outside_mass (hs : 0 ≤ s) (hL : 1 ≤ L) (hw : weightedLp f s) :
    Mass (outside f s L) (∑' x, |bracket x ^ s * f x| ^ (5/3 : ℝ)) := by
  have he (x : Site d) : |outside f s L x| ^ (5/3 : ℝ) ≤
      |bracket x ^ s * f x| ^ (5/3 : ℝ) := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
    unfold outside
    split
    next hx =>
      rw [abs_mul,abs_mul,abs_of_nonneg (weight_nonneg _ _),
        abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (zero_le_one.trans hL)
        (hx.le.trans (le_add_of_nonneg_left zero_le_one)) hs) (abs_nonneg _)
    simp
    positivity
  have hu := (show Summable _ from hw).of_nonneg_of_le
    (fun x => Real.rpow_nonneg (abs_nonneg _) _) he
  exact ⟨hu,hu.tsum_le_tsum he hw⟩

theorem outside_sum (hf : Summable f) (s L : ℝ) : Summable (outside f s L) := by
  have h := (hf.indicator {x | L < ‖x‖}).mul_left (L^s)
  unfold outside
  simpa only [Set.indicator,Set.mem_ofPred_eq] using h

/-- D03, lines 343–346. The transformed tail is exactly the truncation
error times L^s, without an origin or boundary correction. -/
theorem outside_transform (hf : Summable f) (s L : ℝ) (k : Frequency d) :
    fourier (outside f s L) k = (L^s : ℝ) *
      (fourier f k - truncated f L k) := by
  let g := fun x => if x ∈ box d L then f x else 0
  have hg : Summable g := summable_of_ne_finset_zero (s := box d L) fun x hx => by simp [g,hx]
  have he : fourier g k = truncated f L k := by
    rw [fourier,tsum_eq_sum (s := box d L) (fun x hx => by simp [g,hx])]
    exact sum_congr rfl fun x hx => by simp [g,hx]
  rw [← he,fourier,fourier,fourier,
    ← (summable_series hf k).tsum_sub (summable_series hg k),← tsum_mul_left]
  apply tsum_congr
  intro x
  by_cases hx : L < ‖x‖
  · simp [g,outside,hx,Deconvolution.box,Metric.mem_closedBall,not_le.mpr hx,mul_assoc]
  simp [g,outside,hx,Deconvolution.box,Metric.mem_closedBall,le_of_not_gt hx]

/-- D03, lines 343–346. For each L one integrable majorant controls
the scaled outer error against the fourth-order singularity. -/
theorem outer_control (hd : 7 ≤ d) (hs : 0 ≤ s) (hf : Summable f) (hw : weightedLp f s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L ≥ 1, ∃ g : Frequency d → ℝ, Integrable g (torusMeasure d) ∧
      (∀ k, 0 ≤ g k) ∧ (∀ k ∈ torusBox d, 1/L ≤ frequencyNorm k →
        ‖fourier f k - truncated f L k‖ * (‖k‖^4)⁻¹ ≤ g k * L^(-s)) ∧
      (∫ k, g k ∂torusMeasure d) ≤ A := by
  let M := ∑' x, |bracket x ^ s * f x| ^ (5/3 : ℝ)
  have hm : 0 ≤ M := tsum_nonneg fun _ => by positivity
  have hp : 0 ≤ peakMass d := mul_nonneg ENNReal.toReal_nonneg (integral_nonneg profile_nonneg)
  refine ⟨( (M+1)*peakMass d + 16^4*M )*2, by positivity,fun L hL => ?_⟩
  obtain ⟨g,hi,hn,hg,ha⟩ := weighted_bound hd (outside_sum hf s L) (outside_mass hs hL hw) hm hL
  refine ⟨g,hi,hn,fun k hk hr => ?_,ha⟩
  have h := hg k hk hr
  have h₀ := zero_lt_one.trans_le hL
  rw [outside_transform hf,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos h₀ _),mul_assoc] at h
  rw [Real.rpow_neg h₀.le,← div_eq_mul_inv (g k),le_div_iff₀ (Real.rpow_pos_of_pos h₀ _),mul_comm _ (L^s)]
  exact h

end C710.TailError
