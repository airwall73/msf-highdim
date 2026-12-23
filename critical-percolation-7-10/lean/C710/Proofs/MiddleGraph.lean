module

public import C710.Proofs.GraphSplit

@[expose] public section


/-! The remaining two-ended comparisons, at an interior crossing and at the right root. -/

noncomputable section
namespace C710.Isolation.Deco

open Marks Packing Routes Blocks
open scoped ENNReal

variable {d : ℕ} {D : Deco d} {dual : Bool} {s : Finset (Site d)} {w : Site d → ℝ}

variable {n i : ℕ}

/-- L16, lines 211–213 and 220–226. Expose the middle two pairs in
the order needed by Q and H. -/
theorem middle (D : Deco d) (n i : ℕ) (a b : Pair d) (x : Site d) :
    let K := D.chain n
    (K.P i ◇ K.Q i ◇ K.P (i+1)) a (shift x b) =
      ∑' u, ∑' v, D.rail (2*i+1) false a u * K.Q i u v *
        D.rail (2*(i+1)+1) false v (shift x b) := by
  simp only [join,← ENNReal.tsum_mul_right,straight]
  rw [ENNReal.tsum_comm]

/-- L16, lines 188–189 and 211–226. The first tag is either ut or vs.
The latter is absent from H and kills the entire identified term. -/
theorem middle_sum (hn : D.e ≠ D.f) (hi : i < n) (he : D.e.1 = 2*i+2) (a b : Pair d) :
    let K := D.chain n
    represents (realizes D.S D.p dual D.a D.b s w) .bqb (some .bhb)
      (∑' x, testLine dual s w x * (K.P i ◇ K.Q i ◇ K.P (i+1)) a (shift x b)) := by
  dsimp only
  let k := 2*i+1
  let j := 2*i+2
  let l := 2*(i+1)+1
  have hkj : k ≠ j := by unfold k j; omega
  have hkl : k ≠ l := by unfold k l; omega
  have hjl : j ≠ l := by unfold j l; omega
  have hq := bqb_sum (dual := dual) (s := s) (w := w) hn k j l hkj hkl hjl he a b
  have h := ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun u =>
    D.crossing_sum hi u (testLine dual s w x) (D.rail k false a u)
      (fun v => D.rail l false v (shift x b))
  simp_rw [D.middle n i a b,← ENNReal.tsum_mul_left]
  by_cases hf : D.e = (2*i+2,true)
  · apply hq.two (zero_bhb (D := D))
    simpa only [ite_eq_left hf,add_zero] using h
  have hf' : D.e = (j,false) := by
    refine Prod.ext he ?_
    cases hx : D.e.2
    · rfl
    exact (hf (Prod.ext he hx)).elim
  apply hq.two (bhb_sum hn k j l hkj hkl hjl hf' a b)
  simpa only [ite_eq_right hf,ENNReal.tsum_add] using h

end C710.Isolation.Deco
