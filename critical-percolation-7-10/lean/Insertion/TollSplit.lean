module

public import Insertion.TollPair

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Separate endpoint marks on the split lines. All internal displacements of a remaining mark are nonzero. -/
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

namespace Toll
variable {A : Finset Point} {H : Feed} {k l : ℝ}
variable (q : SpreadCost p A H k l)

def fixed (p : unitInterval) (k : ℝ) (w x g a b c : Point) :=
  (k*puncture p b*puncture p c*puncture p (c-b))*costAt p w x g a b c c

def marked (w x g a b c v : Point) :=
  (puncture p b*puncture p c*puncture p (c-b)*puncture p (v-b)*q.slope (c-v))*costAt p w x g a v c v +
  (k*puncture p v*puncture p (v-b)*puncture p c*puncture p (c-b))*costAt p w x g a b c v +
  (puncture p b*puncture p v*puncture p (c-v)*puncture p (c-b)*q.slope (c-v))*costAt p w x g a b c v +
  (puncture p b*puncture p c*puncture p (v-b)*puncture p (c-v)*q.slope (c-v))*costAt p w x g a b c v

def ticket (w x g a b c : Point) (V : Finset Point) :=
  4*fixed p k w x g a b c + ∑ v ∈ V, marked q w x g a b c v

theorem fixed_nn (hk : 0 ≤ k) (p : unitInterval) (w x g a b c : Point) :
    0 ≤ fixed p k w x g a b c :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hk (puncture_nn _ _)) (puncture_nn _ _))
    (puncture_nn _ _)) (costAt_nn _ _ _ _ _ _ _ _)

theorem marked_nn (w x g a b c v : Point) : 0 ≤ marked q w x g a b c v := by
  have hk := q.k0
  have hs : 0 ≤ q.slope (c-v) := q.pos _
  have hb : 0 ≤ puncture p b := puncture_nn _ _
  have hc : 0 ≤ puncture p c := puncture_nn _ _
  have hv : 0 ≤ puncture p v := puncture_nn _ _
  have hd : 0 ≤ puncture p (c-b) := puncture_nn _ _
  have ht : 0 ≤ puncture p (v-b) := puncture_nn _ _
  have hu : 0 ≤ puncture p (c-v) := puncture_nn _ _
  have he := costAt_nn p w x g a b c v
  have hf := costAt_nn p w x g a v c v
  unfold marked
  positivity

theorem ticket_nn (w x g a b c : Point) (V : Finset Point) : 0 ≤ ticket q w x g a b c V :=
  add_nonneg (mul_nonneg (by norm_num) (fixed_nn q.k0 _ _ _ _ _ _ _)) (sum_nonneg fun _ _ => marked_nn _ _ _ _ _ _ _ _)

variable {a t u : Point}

theorem fixed_eq (ht : u ≠ a ∧ t ≠ a ∧ t ≠ u) (p : unitInterval)
    (k : ℝ) (w x g : Point) :
    fixed p k w x g a (t-a) (u-a) = stay p k w x g a (t-a) (u-a) := by
  simp only [fixed,stay,sub_sub_sub_cancel_right,puncture,
    ite_eq_right (sub_ne_zero.mpr ht.2.1),ite_eq_right (sub_ne_zero.mpr ht.1),
    ite_eq_right (sub_ne_zero.mpr (Ne.symm ht.2.2))]

theorem marked_eq (ht : u ≠ a ∧ t ≠ a ∧ t ≠ u) (w x g : Point)
    {z : Point} (ha : z ≠ a) (hb : z ≠ t) (hc : z ≠ u) :
    marked q w x g a (t-a) (u-a) (z-a) = passMark q w x g a (t-a) (u-a) (z-a) := by
  simp only [marked,passMark,sub_sub_sub_cancel_right,puncture,
    ite_eq_right (sub_ne_zero.mpr ht.2.1),ite_eq_right (sub_ne_zero.mpr ht.1),
    ite_eq_right (sub_ne_zero.mpr (Ne.symm ht.2.2)),ite_eq_right (sub_ne_zero.mpr ha),
    ite_eq_right (sub_ne_zero.mpr hb),ite_eq_right (sub_ne_zero.mpr (Ne.symm hc))]

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
