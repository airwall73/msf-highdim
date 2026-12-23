module

public import Insertion.CutEvaluate
public import Insertion.CutNumbers

@[expose] public section


/-! M23L–M25 (1584–1592). The five stopped-event tests imply all
four leading coefficient comparisons including the conversion tails. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

theorem head_single {u : Orders} {r q a : ℝ} {s : Series}
    (h : ∀ S : Finset Point, ∑ x ∈ S, u 0 x ≤ r)
    (ht : r + s.rest q 1 ≤ a) : Head u 1 s q a := by
  refine ⟨fun _ => r,fun n hn => by rw [show n = 0 by omega]; exact h,?_⟩
  simpa using ht

theorem head_pair {u : Orders} {r v q a : ℝ} {s : Series}
    (h₀ : ∀ S : Finset Point, ∑ x ∈ S, u 0 x ≤ r)
    (h₁ : ∀ S : Finset Point, ∑ x ∈ S, u 1 x ≤ v)
    (ht : r + v + s.rest q 2 ≤ a) : Head u 2 s q a := by
  refine ⟨fun n => if n = 0 then r else v,?_,?_⟩
  · intro n hn
    interval_cases n
    · exact h₀
    exact h₁
  simpa [sum_range_succ] using ht

open C710.NoBLE.Directed.Spatial.Cut.Prices

theorem FiveTests.leading (t : FiveTests hp j) (h : Window p)
    (z : Bounds p (actual hp) (3/500)) {M R e S : ℝ} (f : Fits j M R e S) :
    Leading (figures j) z (linear p) (central p) M R e S := by
  obtain ⟨hr,hp',ha,hs⟩ := maximize t h
  refine ⟨head_single (center_price t z h) ?_, head_single (phi_price t z h) ?_,
    head_pair (den_zero_abs z t h) (den_one_abs t z h) ?_,
    head_pair (den_zero_signed z t h) (den_one_signed t z h) ?_⟩
  · exact (radius_eq t h).trans_le (hr.trans f.radius)
  · exact (phi_eq t h).trans_le (hp'.trans f.numerator)
  · exact (Prices.abs_le t h).trans (ha.trans f.absolute)
  exact (signed_le t h).trans (hs.trans f.signed)


end C710.NoBLE.Directed.Spatial.Cut
