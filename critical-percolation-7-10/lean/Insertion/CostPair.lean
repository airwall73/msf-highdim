module

public import Insertion.GapMass

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Square summability of the full bubble and its translates, with a uniform constant. -/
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

def fullBubble (p : unitInterval) (x : Point) := T p x + puncture p x + reduced p 2 x

theorem fb_nn (p : unitInterval) (x : Point) : 0 ≤ fullBubble p x :=
  add_nonneg (add_nonneg (T_nn _ _) (puncture_nn _ _)) (reduced_nn _ _ _)

theorem fb_large (p : unitInterval) (x : Point) : T p x ≤ fullBubble p x :=
  (le_add_of_nonneg_right (puncture_nn _ _)).trans (le_add_of_nonneg_right (reduced_nn _ _ _))

theorem fb_flip (p : unitInterval) (x : Point) : fullBubble p (-x) = fullBubble p x := by
  simp [fullBubble,even_T,puncture_neg,two_flip]

theorem fb_pair (h : Zone p j) (S : Finset Point) (x y : Point) :
    ∑ t ∈ S, T p (t-x) * T p (t-y) ≤ fullBubble p (y-x) := by
  have he (t) : T p (t-x) * T p (t-y) =
      (if t = y then T p (y-x) else 0) + T p (t-x)*puncture p (y-t) := by
    rw [← neg_sub y t,even_T]
    by_cases ht : t = y
    · subst t
      simp [show T p 0 = 1 by simp [K_delta,atom,puncture],puncture]
    simp [puncture,ht,sub_ne_zero.mpr (Ne.symm ht)]
  have hh := fold_full h.sub 1 S x y
  rw [reduce_one] at hh
  simp only [he,sum_add_distrib,fullBubble,add_assoc]
  exact add_le_add (atom_total _ _ (T_nn _ _)) hh

theorem fb_square (h : Zone p j) (S : Finset Point) :
    ∑ x ∈ S, fullBubble p x ^ 2 ≤ 4 := by
  have he (x) : fullBubble p x ^ 2 ≤ 2*atom x + 3*(puncture p x)^2*2 +
      3*reduced p 2 x ^ 2 := by
    rw [fullBubble,K_delta]
    by_cases hx : x = 0
    · subst x
      simp only [atom,ite_true,show puncture p 0 = 0 by simp [puncture]]
      nlinarith only [sq_nonneg (reduced p 2 0-1)]
    rw [atom,ite_eq_right hx]
    nlinarith only [sq_nonneg (puncture p x-reduced p 2 x)]
  apply (sum_le_sum fun x _ => he x).trans
  have hh : ∑ x ∈ S, atom x ≤ 1 := atom_total _ _ zero_le_one
  have ht := open_square h S 0
  simp only [sub_zero] at ht
  simp only [sum_add_distrib,← sum_mul,← mul_sum]
  linarith only [hh,ht,square_legs h S]

theorem fb_join (h : Zone p j) (S : Finset Point) (x y : Point) :
    ∑ b ∈ S, fullBubble p (b-x)*fullBubble p (b-y) ≤ 4 := by
  have hh (a) : ∑ b ∈ S, fullBubble p (b-a)^2 ≤ 4 := by
    simpa only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply] using
      fb_square h (S.map (Equiv.subRight a).toEmbedding)
  have he := sum_nonneg (s:=S) fun b _ => sq_nonneg (fullBubble p (b-x)-fullBubble p (b-y))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum] at he
  linarith only [he,hh x,hh y]

theorem weighted_join (h : Zone p j) (S : Finset Point) (x y : Point) :
    ∑ b ∈ S, T p (b-x)*T p (b-y)*R (b-x) ≤ 1 := by
  have he := weighted_pair h.sub h.hi h.weight (S.map (Equiv.subRight x).toEmbedding) (y-x)
  rw [sum_map] at he
  apply le_trans _ (he.trans ((quote_prices j).2.2.1.trans (by norm_num)))
  refine sum_le_sum fun b _ => ?_
  simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,sub_sub_sub_cancel_right,
    show T p (y-b) = T p (b-y) by rw [← neg_sub b y,even_T]]
  exact le_of_eq (by ring)

end C710.NoBLE.Directed.Spatial.Cut.Strip
