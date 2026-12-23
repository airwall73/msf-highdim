module

public import C710.Proofs.OuterError

@[expose] public section


/-! The little-o gain in D03, by applying the shell estimate to
arbitrarily large fixed multiples of the spatial tail. -/

noncomputable section
namespace C710.TailError

open MeasureTheory Filter Lace Deconvolution Finset
open scoped ENNReal Topology

variable {d : ℕ} {f : Site d → ℝ} {t s L M : ℝ}

open Tails

/-- D03, lines 343–346. The 5/3 mass of any fixed multiple of the
scaled tail tends to zero by summability of the weighted coefficients. -/
theorem outside_small (hs : 0 ≤ s) (hw : weightedLp f s) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, Mass (fun x => B * outside f s L x) 1 := by
  let g := fun (L : ℝ) (x : Site d) => |B * outside f s L x| ^ (5/3 : ℝ)
  have h (x : Site d) : Tendsto (fun L => g L x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ‖x‖] with L hL
    simp [g,outside,not_lt.mpr hL,Real.zero_rpow]
  have hu : Summable (fun x => |B * (bracket x ^ s * f x)| ^ (5/3 : ℝ)) := by
    simp_rw [abs_mul B,Real.mul_rpow (abs_nonneg B) (abs_nonneg _)]
    exact (show Summable _ from hw).mul_left _
  have hle : ∀ᶠ L : ℝ in atTop, ∀ x, ‖g L x‖ ≤ |B * (bracket x ^ s * f x)| ^ (5/3 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with L hL x
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g L x by unfold g; positivity)]
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
    rw [abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold outside
    split
    next hx =>
      rw [abs_mul,abs_mul,abs_of_nonneg (weight_nonneg _ _),
        abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (zero_le_one.trans hL)
        (hx.le.trans (le_add_of_nonneg_left zero_le_one)) hs) (abs_nonneg _)
    simp
    positivity
  have ht := tendsto_tsum_of_dominated_convergence (f := g) hu h hle
  simp only [tsum_zero] at ht
  filter_upwards [hle,ht.eventually (gt_mem_nhds zero_lt_one)] with L hL hlt
  exact ⟨Summable.of_norm_bounded hu hL,hlt.le⟩

/-- D03, lines 343–346. The outer L¹ majorant can have arbitrarily
small mass after the factor L^(-s) is taken out. -/
theorem outer_small (hd : 7 ≤ d) (hs : 0 ≤ s) (hf : Summable f)
    (hw : weightedLp f s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∃ g : Frequency d → ℝ, Integrable g (torusMeasure d) ∧
      (∀ k, 0 ≤ g k) ∧ (∀ k ∈ torusBox d, 1/L ≤ frequencyNorm k →
        ‖fourier f k - truncated f L k‖ * (‖k‖^4)⁻¹ ≤ g k * L^(-s)) ∧
      (∫ k, g k ∂torusMeasure d) ≤ ε := by
  let C := ((1+1)*peakMass d + 16^4*1)*2
  have hp : 0 ≤ peakMass d := mul_nonneg ENNReal.toReal_nonneg (integral_nonneg profile_nonneg)
  have hc : 0 < C := by unfold C; positivity
  let B := C/ε
  have hb : 0 < B := div_pos hc he
  filter_upwards [outside_small hs hw B,eventually_ge_atTop 1] with L hm hL
  have h₀ := zero_lt_one.trans_le hL
  obtain ⟨g,hi,hn,hg,ha⟩ := weighted_bound hd ((outside_sum hf s L).mul_left B) hm zero_le_one hL
  refine ⟨fun k => g k/B,hi.div_const _,fun k => div_nonneg (hn k) hb.le,?_,?_⟩
  · intro k hk hr
    have h := hg k hk hr
    have hu : fourier (fun x => B * outside f s L x) k = (B:ℂ) * fourier (outside f s L) k := by
      simp only [fourier,Complex.ofReal_mul,mul_assoc,tsum_mul_left]
    rw [hu,outside_transform hf,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hb,abs_of_pos (Real.rpow_pos_of_pos h₀ _),
      mul_assoc,mul_assoc] at h
    rw [Real.rpow_neg h₀.le,← div_eq_mul_inv (g k/B),
      le_div_iff₀ (Real.rpow_pos_of_pos h₀ _),mul_comm _ (L^s),le_div_iff₀ hb,mul_comm _ B]
    exact h
  rw [integral_div]
  apply (div_le_div_of_nonneg_right (show (∫ k, g k ∂torusMeasure d) ≤ C from ha) hb.le).trans
  exact le_of_eq (by unfold B; field_simp)

end C710.TailError
