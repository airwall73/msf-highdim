module

public import Insertion.TollPair

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Retain all three deleted atoms of the split triangle when summing internal and exterior pairs. -/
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

theorem small (h : Zone p j) (x : Point) :
    puncture p x ≤ 7/100 ∧ reduced p 2 x ≤ 9/100 ∧ reduced p 3 x ≤ 81/1000 := by
  by_cases hx : x = 0
  · subst x
    exact ⟨by norm_num [puncture],bubble_zero h,(cube_origin h).trans (closed_max _)⟩
  refine ⟨by rw [puncture,ite_eq_right hx]; exact h.win.small 0 _ (Ne.symm hx),
    (price_two_out h hx).trans (by norm_num),(cube_tight h hx).trans ?_⟩
  fin_cases j <;> norm_num [tripleOff,alpha,d,L,rowFourier,Continuation.outer,Numeric.endpoint,pTwo,width]

theorem open_join (h : Zone p j) (B : Finset Point) (x y : Point) :
    ∑ b ∈ B, puncture p (b-x)*puncture p (b-y) ≤ reduced p 2 (y-x) := by
  apply le_trans _ (open_two h.sub B x y)
  exact sum_le_sum fun b _ => by rw [← neg_sub b y,puncture_neg]

theorem slide (h : Zone p j) (D : Finset Point) (x : Point) :
    ∑ a ∈ D, reduced p 2 a * reduced p 2 (a-x) ≤ 42/100 := by
  have he := square_legs h (D.map (Equiv.subRight x).toEmbedding)
  simp only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply] at he
  have ht := sum_nonneg (s:=D) fun a _ => sq_nonneg (reduced p 2 a - reduced p 2 (a-x))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum] at ht
  linarith only [he,ht,square_legs h D]

theorem trace_atom {f : Test} (hf : 0 ≤ f) (D : Finset Point) (x : Point) :
    ∑ a ∈ D, f a * atom (a-x) ≤ f x := by
  by_cases he : x ∈ D
  · rw [sum_eq_single_of_mem x he fun y _ hy => by simp [atom,sub_eq_zero,hy]]
    simp [atom]
  rw [sum_eq_zero fun a ha => by simp [atom,sub_eq_zero,show a ≠ x from fun hx => he (hx ▸ ha)]]
  exact hf x

theorem exit_one (h : Zone p j) (D : Finset Point) (x : Point) :
    ∑ b ∈ D, puncture p b * fullBubble p (b-x) ≤ 331/1000 := by
  have he := open_join h D 0 x
  simp only [sub_zero] at he
  simp only [fullBubble,K_delta,mul_add,sum_add_distrib]
  obtain ⟨a,b,c⟩ := small h x
  linarith only [a,b,c,he,trace_atom (puncture_nn p) D x,fold_at h.sub 2 D x]

theorem exit_two (h : Zone p j) (D : Finset Point) (x : Point) :
    ∑ b ∈ D, reduced p 2 b * fullBubble p (b-x) ≤ 672/1000 := by
  have he := fold_open h.sub 2 D x 0
  simp only [Nat.reduceAdd,zero_sub,two_flip,show reduced p 3 (-x) = reduced p 3 x by
      simpa only [zero_sub,sub_zero] using (limb_flip p 3 x 0).symm,mul_comm (puncture p _) (reduced p 2 _)] at he
  simp only [fullBubble,K_delta,mul_add,sum_add_distrib]
  obtain ⟨_,b,c⟩ := small h x
  linarith only [b,c,he,trace_atom (reduced_nn p 2) D x,slide h D x]

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
