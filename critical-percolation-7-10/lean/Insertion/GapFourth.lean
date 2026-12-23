module

public import Insertion.TrackEnd

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The four-line return bounds the sum of squares of the two-line convolution. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

theorem four_origin (h : Zone p j) : reduced p 4 0 ≤ 42/100 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 42/100),
    ← show convPow (U p) 4 0 = ENNReal.ofReal (reduced p 4 0) from congrFun (reduced_eq h.sub _) _]
  have ht := (ReturnCertificate.Sharp.interval 4 4 (by decide) (by decide)).2
  norm_num [ReturnCertificate.Sharp.high] at ht
  rcases h.ir with rfl|hf
  · apply (powers_initial (by decide : 4 ≤ 4) _).trans
    apply ENNReal.ofReal_le_ofReal
    norm_num [alpha]
    linarith only [ht]
  have hv := Continuation.v_price h.sub hf (by decide : 2*4 < 10) 4 0
  have hh := pow_mono (puncture_step p) 4 0
  unfold smeared at hh
  rw [pow_scale,powers_mix,← ENNReal.ofReal_pow z_pos] at hh
  apply hh.trans
  apply (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ z_pos h.degree_p 4)) hv).trans
  rw [← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hc : Orbit.cost 4 4 0 ≤ coeff 4 4 0 := delay_bound (m:=2) (by decide) (by decide) _
  norm_num [alpha]
  linarith only [ht,hc]

theorem square_legs (h : Zone p j) (D : Finset Point) :
    ∑ a ∈ D, reduced p 2 a ^ 2 ≤ 42/100 := by
  apply le_trans _ (four_origin h)
  rw [← ENNReal.ofReal_le_ofReal_iff (reduced_nn _ _ _),
    ← show convPow (U p) 4 0 = ENNReal.ofReal (reduced p 4 0) from congrFun (reduced_eq h.sub _) _,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  have he : convPow (U p) 4 = conv (convPow (U p) 2) (convPow (U p) 2) := by
    rw [show convPow (U p) 4 = conv (conv (convPow (U p) 2) (U p)) (U p) from rfl,
      conv_assoc,Spread.pow_two]
  rw [he,conv]
  apply le_trans _ (ENNReal.sum_le_tsum D)
  refine sum_le_sum fun a _ => ?_
  simp only [zero_sub,reduced_eq h.sub,two_flip,sq,ENNReal.ofReal_mul (reduced_nn _ _ _)]
  exact le_rfl

theorem paired_legs (h : Zone p j) (D : Finset Point) :
    ∑ a ∈ D, puncture p a * reduced p 2 a ≤ closedPrice j := by
  simpa only [sub_zero] using (fold_at h.sub 2 D 0).trans (cube_origin h)

end C710.NoBLE.Directed.Spatial.Cut.Strip
