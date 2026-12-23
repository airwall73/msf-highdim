module

public import Insertion.TraceCost

@[expose] public section


/-! N21, N24, lines 682–689 and 713–726. Coordinate product rule and its trace. -/
noncomputable section
namespace C710.Continuation.Derivative
open Orbit Numeric Finset Spectral Criterion Lace Deconvolution Deconvolution.Endpt Symbol

/-- Two derivatives on each coordinate line. -/
structure Twice where
  val : Wave → ℂ
  d : Wave → Axis → ℂ
  dd : Wave → Axis → ℂ
  first : ∀ k i, HasDerivAt (fun r : ℝ => val (k + Pi.single i r)) (d k i) 0
  second : ∀ k i, HasDerivAt (fun r : ℝ => d (k + Pi.single i r) i) (dd k i) 0

namespace Twice

def trace (f : Twice) (k : Wave) := ∑ i, f.dd k i

def transform {f : Point → ℝ} (hf : Spectral.Finite f) : Twice where
  val := fourier f
  d k i := raw f i k 1
  dd k i := raw f i k 2
  first k i := by
    simpa only [raw_zero,Pi.single_zero,add_zero] using hf.derivative (by decide : 0+1 ≤ 2) i k 0
  second k i := by
    simpa only [Pi.single_zero,add_zero] using hf.derivative (by decide : 1+1 ≤ 2) i k 0

def mul (f g : Twice) : Twice where
  val k := f.val k * g.val k
  d k i := f.d k i * g.val k + f.val k * g.d k i
  dd k i := f.dd k i * g.val k + f.val k * g.dd k i + 2 * (f.d k i * g.d k i)
  first k i := by
    simpa only [Pi.single_zero,add_zero] using! (f.first k i).mul (g.first k i)
  second k i := by
    have h := ((f.second k i).mul (g.first k i)).add ((f.first k i).mul (g.second k i))
    simp only [Pi.single_zero,add_zero] at h
    convert h using 1
    ring

theorem trace_mul (f g : Twice) (k : Wave) :
    (f.mul g).trace k = f.trace k * g.val k + f.val k * g.trace k +
      2 * ∑ i, f.d k i * g.d k i := by
  simp only [trace,mul,sum_add_distrib,← sum_mul,← mul_sum]

theorem d_eq {f g : Twice} (h : ∀ k, f.val k = g.val k) (k : Wave) (i : Axis) :
    f.d k i = g.d k i := by
  have h' := f.first k i
  simp_rw [h] at h'
  exact h'.unique (g.first k i)

theorem trace_eq {f g : Twice} (h : ∀ k, f.val k = g.val k) (k : Wave) :
    f.trace k = g.trace k := by
  refine sum_congr rfl (fun i _ => ?_)
  have h' := f.second k i
  simp_rw [d_eq h] at h'
  exact h'.unique (g.second k i)

end Twice

end C710.Continuation.Derivative
