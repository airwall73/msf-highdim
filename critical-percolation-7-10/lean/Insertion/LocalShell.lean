module

public import Insertion.LocalSquare

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Average the mass of the exterior pair. When the endpoints agree, one of the two factors has its atom removed. -/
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
variable {A : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}
def shell (p : unitInterval) (r w b : Point) :=
  (∑ i, (if r = w then puncture p (r-w-b-edge i) + reduced p 2 (r-w-b-edge i)
    else fullBubble p (r-w-b-edge i)))/20

theorem shell_nn (p : unitInterval) (r w b : Point) : 0 ≤ shell p r w b :=
  div_nonneg (sum_nonneg fun _ _ => ite_nonneg (add_nonneg
    (puncture_nn _ _) (reduced_nn _ _ _)) (fb_nn _ _)) (by norm_num)

theorem flat (h : Zone p j) (A : Finset Point) (r w b : Point) :
    ∑ i, ∑ a ∈ active A r i, joint p w (next i r) a b ≤ 20*shell p r w b := by
  rw [shell,← mul_div_assoc,mul_comm (20:ℝ),mul_div_cancel_right₀ _ (by norm_num : (20:ℝ) ≠ 0)]
  refine sum_le_sum fun i _ => ?_
  let y := next i r - b
  have hy : r-w-b-edge i = y-w := by unfold y next; abel
  rw [hy]
  split
  next he =>
    subst r
    let S := active A w i
    have hh := open_join h S w y
    have hx := trace_atom (f:=fun a => puncture p (a-w)) (fun a => puncture_nn p (a-w)) S y
    apply le_trans _ (add_le_add hx hh)
    rw [← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    have hv : a ≠ w := (mem_erase.mp (mem_erase.mp ha).2).1
    rw [joint,show a+b-next i w=a-y by unfold y; abel,← mul_add,← K_delta,
      show puncture p (a-w) = T p (a-w) by simp [puncture,sub_ne_zero.mpr hv]]
  next he =>
    apply (joint_total h _ _ _ _).trans_eq
    rw [show b-(next i r-w) = -(y-w) by unfold y; abel,fb_flip]

theorem edgeValues (h : Zone p j) (i : Dir) :
    fullBubble p (0-edge i) ≤ 161/1000 := by
  have he : 0-edge i ≠ 0 := by simp [Plaquette.ne_zero]
  simp only [fullBubble,K_delta,atom,ite_eq_right he]
  linarith only [(small h (0-edge i)).1,price_two_out h he]

theorem uniform (h : Zone p j) (r w b : Point) :
    shell p r w b ≤ 161/1000 := by
  let d := r-w-b
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 20)).mpr
  apply le_trans (b:=adj (fullBubble p) d)
  · refine sum_le_sum fun i _ => ?_
    split
    · exact (le_add_of_nonneg_left (T_nn _ _)).trans_eq (add_assoc _ _ _).symm
    exact le_rfl
  by_cases hd : d = 0
  · rw [hd]
    have hh := sum_le_sum (s:=univ) fun i _ => edgeValues h i
    rw [sum_const,nsmul_eq_mul,dir_count] at hh
    exact hh.trans_eq (mul_comm _ _)

  have hi (x) : fullBubble p x ≤ 2*pathPair p x + (109/100)*atom x := by
    by_cases he : x = 0
    · subst x
      simp only [fullBubble,atom,pathPair,ite_true,show T p 0 = 1 by simp [K_delta,atom,puncture],
        show puncture p 0 = 0 by simp [puncture]]
      linarith only [bubble_zero h]
    simp only [fullBubble,pathPair,K_delta,atom,ite_eq_right he]
    linarith only [show 0 ≤ reduced p 2 x from reduced_nn p 2 x]
  have hl : adj atom d ≤ 1 := by rw [adj_atom,level]; split <;> norm_num
  have he : pairRise j ≤ 4/1000 := by
    fin_cases j <;> norm_num [pairRise,Strip.d,Numeric.endpoint,pTwo,width,L,alpha]
  apply (sum_le_sum (s:=univ) fun i _ => hi (d-edge i)).trans
  simp only [sum_add_distrib,← mul_sum]
  have ha := pair_average h hd
  unfold adj at ha hl
  linarith only [ha,hl,he]

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
