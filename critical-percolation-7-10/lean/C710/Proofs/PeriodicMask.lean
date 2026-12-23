module

public import C710.Proofs.Wrap
public import C710.Proofs.Directional

@[expose] public section


/-! A smooth periodic cutoff and the actual quotient on all of frequency space. -/
noncomputable section
namespace C710.Deconvolution.Wrap

open Real Filter Topology Jet
open scoped ContDiff

variable {d : ℕ} {k : Frequency d} {L : ℝ} {N F : Site d → ℝ}

theorem model_smooth (L : ℝ) : ContDiff ℝ ∞ ((smooth d).χ L) := by
  have he : param (d := d) L = fun k => (L^2 * (∑ i, k i ^ 2) - 1) / 3 := by
    funext k
    unfold param frequencyNorm
    rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply smoothTransition.contDiff.comp
  rw [he]
  fun_prop

theorem value_smooth (hL : 1 ≤ L) : ContDiff ℝ ∞ (value (d := d) L) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  exact ((model_smooth L).comp (contDiff_id.sub
    (contDiff_const (c := shift (offset k))))).contDiffAt.congr_of_eventuallyEq
      (local_value hL (representative k))

/-- D03 and D06, lines 341–343 and 357–364. Periodic extension of
the same cutoff, including all the derivatives on the faces. -/
def cutoff (d : ℕ) : Cutoff d where
  χ L := value (max 1 L)
  cont L := (value_smooth (le_max_left ..)).continuous
  bound L hL k hk := by
    rw [max_eq_right hL,(on_box hL hk).eq_of_nhds]
    exact (smooth d).bound L hL k hk
  inner L hL k hk ht := by
    rw [max_eq_right hL,(on_box hL hk).eq_of_nhds]
    exact (smooth d).inner L hL k hk ht
  outer L hL k hk ht := by
    rw [max_eq_right hL,(on_box hL hk).eq_of_nhds]
    exact (smooth d).outer L hL k hk ht

def mask (L : ℝ) (k : Frequency d) := ((cutoff d).χ L k : ℂ)

theorem mask_eq (hL : 1 ≤ L) (k : Frequency d) : mask L k = (value L k : ℂ) := by
  simp [mask,cutoff,max_eq_right hL]

theorem mask_smooth (L : ℝ) : ContDiff ℝ ∞ (mask (d := d) L) := by
  change ContDiff ℝ ∞ (fun k : Frequency d => (value (max 1 L) k : ℂ))
  exact Complex.ofRealCLM.contDiff.comp (value_smooth (le_max_left ..))

theorem trunc_smooth (f : Site d → ℝ) (L : ℝ) : ContDiff ℝ ∞ (truncated f L) := by
  have hc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  unfold truncated series character
  fun_prop

theorem trunc_periodic (f : Site d → ℝ) (L : ℝ) (x : Site d) (k : Frequency d) :
    truncated f L (k + shift x) = truncated f L k := by
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  rw [character,character,Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ i, x i * y i,?_⟩
  simp only [Pi.add_apply,shift,add_mul,Finset.sum_add_distrib,Complex.ofReal_add]
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [mul_add]
  simp only [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mask_zero (hL : 1 ≤ L) (hk : k ∈ torusBox d) (hr : frequencyNorm k < 1/L) :
    mask L =ᶠ[𝓝 k] (0 : Frequency d → ℂ) := by
  have hc : Continuous (frequencyNorm (d := d)) := by unfold frequencyNorm; fun_prop
  filter_upwards [on_box hL hk,hc.continuousAt.eventually (gt_mem_nhds hr)] with u hu ht
  rw [mask_eq hL,hu,Pi.zero_apply]
  have he : (smooth d).χ L u = 0 := by
    apply smoothTransition.zero_of_nonpos
    unfold param
    have h := (lt_div_iff₀ (zero_lt_one.trans_le hL)).mp ht
    have ha : 0 ≤ L * frequencyNorm u := mul_nonneg (zero_le_one.trans hL) (Real.sqrt_nonneg _)
    nlinarith
  rw [he,Complex.ofReal_zero]

end C710.Deconvolution.Wrap
