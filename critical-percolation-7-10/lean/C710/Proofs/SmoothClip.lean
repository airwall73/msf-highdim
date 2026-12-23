module

public import C710.Proofs.PeriodicMask
public import C710.Proofs.LowJet

@[expose] public section


/-! Periodic integration by parts for the truncated quotient. -/
noncomputable section
namespace C710.Deconvolution.Wrap

open Real Filter Topology Jet
open scoped ContDiff

variable {d : ℕ} {k : Frequency d} {L c : ℝ} {N F : Site d → ℝ}

def Gap (F : Site d → ℝ) (L c : ℝ) : Prop :=
  0 < c ∧ ∀ k ∈ torusBox d, 1/L ≤ frequencyNorm k →
    c * frequencyNorm k ^ 2 ≤ (truncated F L k).re

theorem Gap.normalized (h : Gap F L c) (hk : k ∈ torusBox d) (hr : 1/L ≤ frequencyNorm k)
    (hp : 0 < frequencyNorm k) (i : Fin d) :
    c ≤ ‖scaled (frequencyNorm k) (frequencyNorm k ^ 2)⁻¹
      (Jet.line i k (truncated F L)) 0‖ := by
  rw [scaled_norm hp.le (by positivity),pow_zero,mul_one,iteratedDeriv_zero]
  simp only [Jet.line,Pi.single_zero,add_zero]
  rw [le_inv_mul_iff₀ (by positivity),mul_comm]
  exact (h.2 k hk hr).trans (Complex.re_le_norm _)

theorem periodic_clip (hL : 1 ≤ L) (N F : Site d → ℝ) (x : Site d) (k : Frequency d) :
    clipped N F (cutoff d) L (k + shift x) = clipped N F (cutoff d) L k := by
  simp only [clipped,cutoff,max_eq_right hL,periodic hL,trunc_periodic]

/-- D06, lines 357–364. After cutting out the origin, every zero of
the truncated denominator lies in a neighbourhood of exact vanishing. -/
theorem clip_smooth (hL : 1 ≤ L) (h : Gap F L c) (N : Site d → ℝ) :
    ContDiff ℝ ∞ (clipped N F (cutoff d) L) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases he : truncated F L k ≠ 0
  · have hc := (mask_smooth L (d := d)).contDiffAt (x := k)
    exact hc.mul ((trunc_smooth N L).contDiffAt.mul
      ((trunc_smooth F L).contDiffAt.inv he)) |>.congr_of_eventuallyEq
      (.of_forall fun z => by simp [clipped,mask,div_eq_mul_inv])
  have hk := representative k
  have hr : frequencyNorm (k - shift (offset k)) < 1/L := by
    by_contra! ht
    have hh := h.2 _ hk ht
    have hz : truncated F L (k - shift (offset k)) = 0 := by
      rw [← trunc_periodic F L (offset k),sub_add_cancel]
      exact not_not.mp he
    rw [hz,Complex.zero_re] at hh
    have hp := lt_of_lt_of_le (by positivity : 0 < 1/L) ht
    exact (mul_pos h.1 (pow_pos hp _)).not_ge hh
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  have ht := (mask_zero hL hk hr).comp_tendsto
    ((continuous_id.sub (continuous_const (y := shift (offset k)))).tendsto k)
  filter_upwards [ht] with u hu
  rw [← sub_add_cancel u (shift (offset k)),periodic_clip hL]
  change mask L (u - shift (offset k)) * _ = _
  change mask L (u - shift (offset k)) = 0 at hu
  rw [hu,zero_mul]

/-- D10, lines 379–381. The full derivative chain of the clipped
quotient satisfies the existing periodic integration-by-parts tests. -/
theorem clip_steps (hL : 1 ≤ L) (h : Gap F L c) (N : Site d → ℝ) (i : Fin d) (j : ℕ) :
    let U := directional i (clipped N F (cutoff d) L)
    PeriodicStep i (U j) (U (j+1)) := by
  apply periodic_chain (clip_smooth hL h N)
  intro k
  have he : k + Pi.single i π = k + Pi.single i (-π) + shift (Pi.single i 1) := by
    ext l
    by_cases hl : l = i <;> simp [shift,hl]
    ring
  rw [he,periodic_clip hL]

end C710.Deconvolution.Wrap
