module

public import Insertion.CostCut

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Improve the off-diagonal two-arm price using the punctured Green kernel. -/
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

set_option maxHeartbeats 3200000 in
theorem shell_two_out {x : Point} (hx : 2 ≤ l1 x) : coeff 2 2 x ≤ 199/10000 := by
  by_cases he : 4 ≤ l1 x
  · exact (green_loose (by decide) (by decide) 2 he).trans
      (by norm_num [shellCap,Shell.bound,Shell.row])
  apply (delayed_le (by decide) (by decide) 2 x (by omega)).trans
  rcases show l1 x = 2 ∨ l1 x = 3 by omega with ht|ht <;>
    norm_num [ht,delayed,shellCap,Shell.bound,Shell.row,high,max_def]

theorem price_two_out (h : Zone p j) {x : Point} (hx : x ≠ 0) :
    reduced p 2 x ≤ 21/1000 := by
  have ha := clean_increase h (n:=1) (by decide) x
  have hb := off_cost h (n:=3) (l:=2) (x:=x) (by decide)
    (by norm_num : (0:ℝ) ≤ 82042/10^6) ((c321 hx).trans (by norm_num [Finite.val]))
  have he : cleanPower 2 x ≤ 1787/100000 := by
    by_cases hs : 2 ≤ l1 x
    · have hh := (cut_down x).1
      have ht := washed_nn 1 x
      rw [first_clean] at ht
      rw [washed,ite_eq_right hx,show bare 2 x = alpha^2*coeff 2 2 x by rw [bare,ite_eq_right hx,refPower]] at hh
      norm_num [alpha] at hh
      linarith only [shell_two_out hs,hh,ht]
    have hn : l1 x ≠ 0 := mt l1_eq_zero.mp hx
    obtain ⟨i,rfl⟩ := Motion.edge_range (z:=x) ⟨by omega,by omega⟩
    exact (clean_edge i).1.trans (by norm_num)
  have hd : d j ≤ 787/100000 := by
    fin_cases j <;> norm_num [d,Continuation.outer,Numeric.endpoint,pTwo,width]
  norm_num [L,alpha] at ha hb
  linarith only [ha,hb,he,hd]

theorem fine_fork_pair (h : Zone p j) {t a : Point} (ha : t ≠ a) (A : Finset Point) :
    ∑ u ∈ A, openLine p a u * openLine p t u ≤ 21/1000 := by
  have ht := fold_open h.sub 1 A a t
  rw [reduce_one] at ht
  apply le_trans _ (ht.trans (price_two_out h (sub_ne_zero.mpr ha)))
  refine sum_le_sum fun u _ => ?_
  rw [openLine,openLine,← neg_sub t u,puncture_neg]

def fine_fixedMass (p : unitInterval) (x a t : Point) := T p (t-x)*openLine p t a*(21/1000)
def fine_fixedMarks (p : unitInterval) (j : Fin 6) (x a t : Point) :=
  twiceLine p x t * openLine p t a * (21/1000) +
    T p (t-x) * (twiceLine p t a * (21/1000) + 2 * openLine p t a * tripleOff j)

theorem fine_fork_total (h : Zone p j) {t a : Point} (ha : t ≠ a) (x : Point) (A : Finset Point) :
    (∑ u ∈ A, forkMass p x a t u) ≤ fine_fixedMass p x a t ∧
    (∑ u ∈ A, forkMarks p x a t u) ≤ fine_fixedMarks p j x a t := by
  have hx := fine_fork_pair h ha A
  have ht : 0 ≤ T p (t-x) := T_nn _ _
  have hu := openLine_nn p t a
  constructor
  · simp only [forkMass, mul_assoc,← mul_sum,fine_fixedMass]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hu) ht
  have he (u) : forkMarks p x a t u =
      twiceLine p x t * openLine p t a * (openLine p a u * openLine p t u) +
      T p (t-x) * (twiceLine p t a * (openLine p a u * openLine p t u) +
        openLine p t a * (openLine p t u * twiceLine p a u) +
        openLine p t a * (openLine p a u * twiceLine p t u)) := by
    unfold forkMarks
    ring
  simp only [he,sum_add_distrib,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (mul_nonneg (twiceLine_nn _ _ _) hu))
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hx (twiceLine_nn _ _ _))
      (mul_le_mul_of_nonneg_left (fork_cube h ha.symm A) hu))
      (mul_le_mul_of_nonneg_left (fork_cube h ha A) hu)) ht)).trans_eq (by unfold fine_fixedMarks; ring)

def fine_totalMass (p : unitInterval) (v : Point) :=
  (puncture p v + reduced p 2 v) * (21/1000)
def fine_totalMarks (p : unitInterval) (j : Fin 6) (v : Point) :=
  reduced p 3 v * (21/1000) + (reduced p 2 v + reduced p 3 v) * (21/1000) +
    2 * (puncture p v + reduced p 2 v) * tripleOff j

theorem fine_fixed_total (h : Zone p j) (x a : Point) (S : Finset Point) :
    (∑ t ∈ S, fine_fixedMass p x a t) ≤ fine_totalMass p (a-x) ∧
    (∑ t ∈ S, fine_fixedMarks p j x a t) ≤ fine_totalMarks p j (a-x) := by
  have hf := fold_full h.sub 1 S x a
  rw [reduce_one] at hf
  have hg := fold_full h.sub 2 S x a
  have ht := fold_open h.sub 2 S a x
  have he : ∑ t ∈ S, twiceLine p x t * openLine p t a ≤ reduced p 3 (a-x) := by
    have hh := Prefixes.invariant_power (AddEquiv.neg Point) (F:=U p)
      (fun y => by simp [U,puncture_neg]) 3 (x-a)
    have hv : reduced p 3 (-(x-a)) = reduced p 3 (x-a) := congrArg ENNReal.toReal hh
    rw [neg_sub] at hv
    rw [hv]
    apply le_trans _ ht
    refine sum_le_sum fun t _ => ?_
    rw [twiceLine,openLine,← neg_sub x t,two_flip,← neg_sub t a,puncture_neg,mul_comm]
  constructor
  · unfold fine_fixedMass fine_totalMass
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hf (by norm_num)
  have hu (t : Point) : fine_fixedMarks p j x a t =
      twiceLine p x t * openLine p t a * (21/1000) + (T p (t-x)*reduced p 2 (a-t)) * (21/1000) +
      2*(T p (t-x)*puncture p (a-t))*tripleOff j := by
    unfold fine_fixedMarks twiceLine openLine
    ring
  have hn := (reduced_nn _ _ _).trans (cube_tight h (Plaquette.ne_zero firstDir))
  simp only [hu,sum_add_distrib,← sum_mul,← mul_sum]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right he (by norm_num))
    (mul_le_mul_of_nonneg_right hg (by norm_num)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) hn)

end C710.NoBLE.Directed.Spatial.Cut.Strip
