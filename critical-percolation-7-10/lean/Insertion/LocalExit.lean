module

public import Insertion.LocalSquare

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Convolve the punctured and unpunctured exterior pairs without discarding the translation before the fourth power. -/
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

namespace Local
open Toll
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

theorem shifted_four (h : Zone p j) (D : Finset Point) (x : Point) :
    ∑ a ∈ D, reduced p 2 a * reduced p 2 (a-x) ≤ reduced p 4 x := by
  rw [← ENNReal.ofReal_le_ofReal_iff (reduced_nn _ _ _),
    ← show convPow (U p) 4 x = ENNReal.ofReal (reduced p 4 x) from congrFun (reduced_eq h.sub _) _,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (reduced_nn _ _ _) (reduced_nn _ _ _))]
  have he : convPow (U p) 4 = conv (convPow (U p) 2) (convPow (U p) 2) := by
    rw [show convPow (U p) 4 = conv (conv (convPow (U p) 2) (U p)) (U p) from rfl,
      conv_assoc,Spread.pow_two]
  rw [he,conv]
  apply le_trans _ (ENNReal.sum_le_tsum D)
  refine sum_le_sum fun a _ => ?_
  simp only [reduced_eq h.sub,ENNReal.ofReal_mul (reduced_nn _ _ _),
    show reduced p 2 (x-a) = reduced p 2 (a-x) by rw [← neg_sub a x,two_flip]]
  exact le_rfl

def kernel (p : unitInterval) (r w y : Point) :=
  if r = w then puncture p y + reduced p 2 y else fullBubble p y

def block (p : unitInterval) (r w : Point) (n : ℕ) (y : Point) :=
  if r = w then reduced p (n+1) y + reduced p (n+2) y else
    reduced p n y + 2*reduced p (n+1) y + reduced p (n+2) y

theorem one (h : Zone p j) (D : Finset Point) (r w x : Point) :
    ∑ a ∈ D, puncture p a * kernel p r w (x-a) ≤ block p r w 1 x := by
  have hh := open_two h.sub D 0 x
  have ht := fold_open h.sub 2 D 0 x
  have hu := trace_atom (puncture_nn p) D x
  simp only [sub_zero,Nat.reduceAdd] at hh ht
  have ha (a) : atom (x-a) = atom (a-x) := by simp [atom,sub_eq_zero,eq_comm]
  by_cases hd : r = w
  · simp only [kernel,block,ite_eq_left hd,mul_add,sum_add_distrib]
    exact add_le_add hh ht
  simp only [kernel,block,Nat.reduceAdd,ite_eq_right hd,fullBubble,K_delta,ha,reduce_one,mul_add,sum_add_distrib]
  linarith only [ht,hu,hh]

theorem two (h : Zone p j) (D : Finset Point) (r w x : Point) :
    ∑ a ∈ D, reduced p 2 a * kernel p r w (x-a) ≤ block p r w 2 x := by
  have ht := shifted_four h D x
  have hh := fold_open h.sub 2 D x 0
  simp only [Nat.reduceAdd,zero_sub,two_flip,show reduced p 3 (-x) = reduced p 3 x by
      simpa only [zero_sub,sub_zero] using (limb_flip p 3 x 0).symm,
      mul_comm (puncture p _) (reduced p 2 _)] at hh
  have hu := trace_atom (reduced_nn p 2) D x
  have ha (a) : atom (x-a) = atom (a-x) := by simp [atom,sub_eq_zero,eq_comm]
  have he (a) : puncture p (x-a) = puncture p (a-x) := by rw [← neg_sub a x,puncture_neg]
  have hf (a) : reduced p 2 (x-a) = reduced p 2 (a-x) := by rw [← neg_sub a x,two_flip]
  by_cases hd : r = w
  · simp only [kernel,block,ite_eq_left hd,he,hf,mul_add,sum_add_distrib]
    exact add_le_add hh ht
  simp only [kernel,block,Nat.reduceAdd,ite_eq_right hd,fullBubble,K_delta,ha,he,hf,mul_add,sum_add_distrib]
  linarith only [ht,hu,hh]

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
