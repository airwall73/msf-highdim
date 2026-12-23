module

public import Insertion.StripSlice
public import Insertion.StripTail
public import Insertion.StripShift

@[expose] public section


/-! M17–M19 (1571–1575). At every order N ≥ 2 the extra history
can use 25/37 of the directed mass column and 199/200 of its shifted
moment column. Record the dependence on the two root sums explicitly. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.NoBLE.Finite Finite.Extra

def rate (j : Fin 6) (n : ℕ) (k : Fin 5) : ℝ := atOrder (inputs j) n k

theorem move (k : ℝ) (x : Point) :
    k * displaced firstDir x ≤ (k+1)*(R x+k) := by
  have h := Origin.point k (edge firstDir - x)
  rw [displaced,show edge firstDir - x - edge firstDir = -x by abel,
    ← neg_sub x (edge firstDir)] at h
  change k*R (-(x-edge firstDir)) ≤ (k+1)*(R (-x)+k) at h
  rw [R_neg,R_neg] at h
  exact h

theorem extra_prices (hp : p < pc nnSteps) (j : Fin 6) (n : ℕ) (s : Finset Point) :
    ∃ t u : Finset Point,
    (∑ x ∈ s, slice hp (n+1) firstDir x) - (25/37) * rate j n 1 ≤
      ((∑ x ∈ t, |(actual hp (n+2)).xi.fn x|) - rate j n 0)/20 ∧
    20 * shiftFactor n * ((∑ x ∈ s, slice hp (n+1) firstDir x * displaced firstDir x) -
      (199/200) * rate j n 3) ≤ (shiftFactor n+1) *
      (((∑ x ∈ u, |(actual hp (n+2)).xi.fn x| * R x) - rate j n 2) +
        shiftFactor n * ((∑ x ∈ t, |(actual hp (n+2)).xi.fn x|) - rate j n 0)) := by
  obtain ⟨t,ht⟩ := slice_total hp (n+1) s
  obtain ⟨u,hu⟩ := slice_moment hp (n+1) s
  refine ⟨t,u,?_,?_⟩
  · unfold rate
    linarith only [ht,(costs j n).1]
  let k := shiftFactor n
  have hk : 0 < k := factor_pos n
  let f := slice hp (n+1) firstDir
  have hh : k*(∑ x ∈ s, f x * displaced firstDir x) ≤
      (k+1) * ((∑ x ∈ s, f x * R x) + k * ∑ x ∈ s, f x) := by
    rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun x _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (move k x) (show 0 ≤ f x from slice_nn _ _ _ _)]
  have hb := mul_le_mul_of_nonneg_left (add_le_add hu
    (mul_le_mul_of_nonneg_left ht hk.le)) (by positivity : 0 ≤ k+1)
  have hc : (k+1)*(rate j n 2 + k*rate j n 0) ≤ k*(199/10)*rate j n 3 := budget j n
  change 20*k*((∑ x ∈ s, f x * displaced firstDir x) - _) ≤ (k+1) * _
  dsimp only [f,k] at hh hb hc ⊢
  linarith only [hh,hb,hc]
end C710.NoBLE.Directed.Spatial.Cut.Strip
