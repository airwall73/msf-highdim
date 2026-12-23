module

public import Insertion.SpanAverage

@[expose] public section


/-! M15–M16 (1569). The last factor created by summing a
weighted triangle over its gap is a four-leg return at a neighbour. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

theorem fourth_edge (h : Zone p j) (i : Dir) : reduced p 4 (edge i) ≤ 37/100 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 37/100),
    ← show convPow (U p) 4 (edge i) = ENNReal.ofReal (reduced p 4 (edge i)) from
      congrFun (reduced_eq h.sub _) _]
  rcases h.ir with rfl|hf
  · apply (powers_initial (by decide : 4 ≤ 4) _).trans
    rw [edge_green (by decide) _ (edge_mem i)]
    apply ENNReal.ofReal_le_ofReal
    have ht := (ReturnCertificate.Sharp.interval 4 5 (by decide) (by decide)).2
    norm_num [alpha,ReturnCertificate.Sharp.high] at ht ⊢
    linarith
  have hv := Continuation.v_price h.sub hf (by decide : 2*4 < 10) 4 (edge i)
  have hh := pow_mono (puncture_step p) 4 (edge i)
  unfold smeared at hh
  rw [pow_scale,powers_mix,← ENNReal.ofReal_pow z_pos] at hh
  apply hh.trans
  apply (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ z_pos h.degree_p 4)) hv).trans
  rw [← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have ht := c441 (Plaquette.ne_zero i)
  norm_num [Finite.val,alpha] at ht ⊢
  linarith

theorem fold_at (hp : p < pc nnSteps) (n : ℕ) (S : Finset Point) (x : Point) :
    ∑ d ∈ S, puncture p d * reduced p n (d-x) ≤ reduced p (n+1) x := by
  have ht := fold_open hp n S 0 x
  simp only [sub_zero] at ht
  apply le_trans _ ht
  refine sum_le_sum fun d _ => ?_
  have he := Prefixes.invariant_power (AddEquiv.neg Point) (F:=U p)
    (fun y => by simp [U,puncture_neg]) n (x-d)
  have hh : reduced p n (-(x-d)) = reduced p n (x-d) := congrArg ENNReal.toReal he
  rw [← neg_sub x d,hh]

end C710.NoBLE.Directed.Spatial.Cut.Strip
