module

public import Insertion.CutDirectedZero

@[expose] public section


/-! M16–M19, lines 1569 and 1571–1575. Recover the origin moment
from the shifted moment and the directed mass, at every positive order. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Origin

theorem point (k : ℝ) (x : Point) :
    k * euclidean x^2 ≤ (k+1)*(displaced firstDir x+k) := by
  rw [show displaced firstDir x+k = euclidean (x-edge firstDir)^2 +
      k*euclidean (edge firstDir)^2 by rw [Plaquette.unit_sq,mul_one]; rfl]
  simp only [euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Pi.sub_apply,Int.cast_sub,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    nlinarith only [sq_nonneg ((x i:ℝ)-(edge firstDir i:ℝ)-k*(edge firstDir i:ℝ))]

theorem moment {k m r a : ℝ} (hk : 0 < k) (s : Finset Point) (f : K)
    (hm : (∑ x ∈ s, |f.fn x| * 1) ≤ m)
    (hr : (∑ x ∈ s, |f.fn x| * displaced firstDir x) ≤ r)
    (ha : (k+1)*(r+k*m) ≤ k*a) :
    ∑ x ∈ s, |f.fn x| * euclidean x^2 ≤ a := by
  apply le_of_mul_le_mul_left _ hk
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left
    (add_le_add hr (mul_le_mul_of_nonneg_left hm hk.le)) (by positivity)) ha)
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun x _ => by
    linarith only [mul_le_mul_of_nonneg_left (point k x) (abs_nonneg (f.fn x))]

theorem first (j : Fin 6) :
    (2+1)*(Finite.lowOne j 3+2*Finite.lowOne j 1) ≤ 2*Finite.lowOne j 4 := by
  fin_cases j <;> norm_num [Finite.lowOne,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale]

open C710.NoBLE.Finite
open scoped NNReal

theorem ordered (m : Inputs) (n : ℕ) : (exactState m n).e ≤ (exactState m n).o := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h : vm (exactState m n).e m.D ≤ vm (exactState m n).o m.D :=
      fun _ => sum_le_sum fun i _ => mul_le_mul' le_rfl (ih i)
    simp only [exactState,Finite.step]
    split
    · exact h.trans (le_add_of_nonneg_right (fun _ => zero_le))
    exact add_le_add h le_rfl

theorem order_cost (m : Inputs) (n : ℕ) :
    let k := ((n+2+1:ℕ):ℝ)
    (k+1)*((atOrder m n 3:ℝ)+k*(atOrder m n 1:ℝ)) ≤ k*(atOrder m n 4:ℝ) := by
  let v := exactState m (n+1)
  let N := n+2
  let H := if N%2 = 0 then m.H3 else m.H2
  let W := mv H (vector m.E) + mv m.A (vector m.hE)
  let E := vector m.E
  let i := Finite.dot v.i (mv m.Ab E)
  let w := Finite.dot v.i W
  let o := if N%2 = 0 then v.e else v.o
  have ho : v.e ≤ o := by unfold o; split; exact le_rfl; exact ordered m _
  have hl : Finite.dot v.e E ≤ Finite.dot o E :=
    sum_le_sum fun j _ => mul_le_mul' (ho j) le_rfl
  change (((N+1:ℕ):ℝ)+1)*((((N+1:ℕ):ℝ≥0)*(Finite.dot v.e E + w):ℝ≥0) +
    ((N+1:ℕ):ℝ)*(i:ℝ)) ≤ ((N+1:ℕ):ℝ)*((((N+2:ℕ):ℝ≥0)*(Finite.dot o E + w+i):ℝ≥0):ℝ)
  push_cast
  have he : (Finite.dot v.e E : ℝ) ≤ (Finite.dot o E : ℝ) := hl
  apply le_trans (b:=((N:ℝ)+1+1)*(((N:ℝ)+1)*((Finite.dot o E:ℝ)+w) +
    ((N:ℝ)+1)*(i:ℝ)))
  · gcongr
  exact le_of_eq (by ring)

end Origin

end C710.NoBLE.Directed.Spatial.Cut
