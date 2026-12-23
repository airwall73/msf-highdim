module

public import C710.Proofs.DeletedIncrement

@[expose] public section


/-! Integrated form of the deleted triple comparison. -/
noncomputable section
namespace C710.Punctured

open MeasureTheory Percolation Coupling Pivotal Deletion Orbit Triangle Numeric StartingPoint Diagrams
open scoped ENNReal

variable {p q : unitInterval} {x y : Point}

theorem enlarge (hp : p ≤ q) (x y : Point) : kernel p x y ≤ positiveTau nnSteps q (y-x) := by
  apply le_trans _ (Diagrams.tau_mono hp (y-x))
  rw [← unrestricted nn]
  apply measure_mono
  intro u hu
  apply SimpleGraph.Reachable.mono _ hu
  apply SimpleGraph.fromEdgeSet_mono
  rw [Set.sdiff_empty]
  exact Set.sdiff_subset

theorem product {a b c d e f x y z u v w : ℝ≥0∞}
    (ha : a ≤ d+u) (hb : b ≤ e+v) (hc : c ≤ f+w)
    (hd : d ≤ x) (he : e ≤ y) (hb' : b ≤ y) (hc' : c ≤ z) :
    a*b*c ≤ d*e*f + u*y*z + x*v*z + x*y*w := by
  calc
    _ ≤ (d+u)*b*c := mul_le_mul' (mul_le_mul' ha le_rfl) le_rfl
    _ = d*b*c + u*b*c := by ring
    _ ≤ d*(e+v)*c + u*y*z := add_le_add (mul_le_mul' (mul_le_mul' le_rfl hb) le_rfl)
      (mul_le_mul' (mul_le_mul' le_rfl hb') hc')
    _ = d*e*c + d*v*c + u*y*z := by ring
    _ ≤ d*e*(f+w) + x*v*z + u*y*z := add_le_add (add_le_add (mul_le_mul' le_rfl hc)
      (mul_le_mul' (mul_le_mul' hd le_rfl) hc')) le_rfl
    _ = d*e*f + u*y*z + x*v*z + d*e*w := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' (mul_le_mul' hd he) le_rfl)

theorem sum_form (f g h : PositiveKernel 10) :
    (∑' x, ∑' y, f x * g (y-x) * h (neighbour-y)) = conv (conv f g) h neighbour := by
  rw [ENNReal.tsum_comm,conv]
  exact tsum_congr fun _ => ENNReal.tsum_mul_right

/-- DELT, lines 597–602. Telescope the three factors of the deleted
matrix product. Each difference is bounded by the same unrestricted
four-line diagram. No interchange of differentiation and summation is needed. -/
theorem triple_change (hp : p ≤ q) (hb : Tails.ConnectionBK nnSteps q) :
    cubeEntry (kernel q) ≤ cubeEntry (kernel p) +
      3 * (amount p q * conv J (convPow (positiveTau nnSteps q) 4) neighbour) := by
  let f := positiveTau nnSteps q
  let h := fun x => amount p q * conv J (convPow f 2) x
  have ht (x y : Point) : kernel q 0 x * kernel q x y * kernel q y neighbour ≤
      kernel p 0 x * kernel p x y * kernel p y neighbour +
      h x * f (y-x) * f (neighbour-y) + f x * h (y-x) * f (neighbour-y) +
      f x * f (y-x) * h (neighbour-y) := by
    simpa only [sub_zero] using product (change_bound hb p 0 x) (change_bound hb p x y)
      (change_bound hb p y neighbour) (enlarge hp 0 x) (enlarge hp x y)
      (enlarge (le_refl q) x y) (enlarge (le_refl q) y neighbour)
  apply (ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => ht x y).trans_eq
  simp only [ENNReal.tsum_add]
  rw [sum_form h f f,sum_form f h f,sum_form f f h,conv_comm f h,conv_assoc h f f,
    conv_comm (conv f f) h,← Spread.pow_two]
  have he : conv h (convPow f 2) = fun x => amount p q * conv J (convPow f 4) x := by
    unfold h
    rw [conv_scale,conv_assoc,Prefixes.add_steps]
  rw [he]
  change cubeEntry (kernel p) + _ + _ + _ = _
  unfold f
  ring

/-- DELT, line 602. The unrestricted comparison can be averaged over
neighbours. The resulting two-step Fourier integrand is nonnegative. -/
theorem at_neighbour (hp : p < pc nnSteps) (hf : Inversion.FourierCeiling nnSteps p A) :
    conv J (convPow (positiveTau nnSteps p) 4) neighbour ≤
      ENNReal.ofReal (A^4 * walkIntegral nnSteps 4) := by
  have hh := Prefixes.neighbour p 4 1 (show neighbour ∈ nnSteps from unit_mem 0)
  rw [Prefixes.next p 4 1,Prefixes.V,Spread.pow_one] at hh
  rw [hh]
  exact two_step hp hf 0

end C710.Punctured
