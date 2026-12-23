module

public import C710.Proofs.MaskBounds
public import C710.Proofs.SmoothClip

@[expose] public section


/-! Quantitative quotient rule for the actual periodic truncation. -/

noncomputable section
namespace C710.Deconvolution.Wrap

open Jet Criterion Filter Topology
open scoped ContDiff

variable {d : ℕ} {N F : Site d → ℝ} {c L : ℝ}

theorem factors_nonneg (N F : Site d → ℝ) (L : ℝ) (i : Fin d) (k : Frequency d) (j : ℕ) :
    0 ≤ factors N F L i k j := by
  have hr : 0 ≤ frequencyNorm k := Real.sqrt_nonneg _
  unfold factors size
  positivity

/-- D06, lines 357–364. For each derivative order n, the pointwise
bound after multiplication by r^(n+2) is a constant times one product
of r^(j−2) times high derivatives, of total order at most n. -/
theorem quotient_bound (hd : 7 ≤ d) (hn : Lace.Moment N (9/4) 1) (hf : LowDerivatives F)
    (hc : 0 < c) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L ≥ 1, Gap F L c → ∀ (i : Fin d) (k : Frequency d),
      k ∈ torusBox d → 1/L ≤ frequencyNorm k →
      Term (factors N F L i k) n C (frequencyNorm k ^ (n+2) *
        ‖directional i (clipped N F (cutoff d) L) n k‖) := by
  obtain ⟨A,hA,ha⟩ := numerator_orders hd hn
  obtain ⟨B,hB,hb⟩ := positive_orders hf
  obtain ⟨D,hD,hd'⟩ := mask_bound d n
  let K := A + B + D + c⁻¹
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨C,hC,h⟩ := clipped_rule hK n
  refine ⟨C,hC,?_⟩
  intro L hL hg i k hk hr
  have hp := lt_of_lt_of_le (by positivity : 0 < 1/L) hr
  have hin : c⁻¹ ≤ K := by unfold K; linarith
  have hn' := ha L i k hk hp (factors N F L i k) (fun j =>
    mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
  have hf' := hb L i k hp (factors N F L i k) (fun j =>
    mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))
  rw [← at_zero (clip_smooth hL hg N)]
  have hle : (n : ℕ∞ω) ≤ ∞ := by simp
  have hc' := inv_pos.mpr hc
  refine h _ _ (Jet.line i k (mask L)) (Jet.line i k (truncated N L))
    (Jet.line i k (truncated F L)) hp (factors_nonneg N F L i k)
    ((line_smooth (mask_smooth L) i k).of_le hle).contDiffAt
    ((line_smooth (trunc_smooth N L) i k).of_le hle).contDiffAt
    ((line_smooth (trunc_smooth F L) i k).of_le hle).contDiffAt
    (fun j hj => (hd' L hL i k hk j hj).trans (by unfold K; linarith))
    (fun j _ => (hn' j).increase (by unfold K; linarith) (factors_nonneg ..))
    (fun j _ hpos => (hf' j hpos).increase (by unfold K; linarith) (factors_nonneg ..)) ?_
  exact (inv_mul_cancel₀ hc.ne').ge.trans
    (mul_le_mul hin (hg.normalized hk hr hp i) hc.le hK)

end C710.Deconvolution.Wrap
