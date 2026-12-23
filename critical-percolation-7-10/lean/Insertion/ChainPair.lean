module

public import Insertion.ChainCaps

@[expose] public section


/-! M17–M19 (1159–1205, 1571–1575). The two terminal rows are
linear combinations of a deleted connection and an open two-leg
cost. Keep the deletion at the new source on the first term. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor

def legPair (p : unitInterval) (m t : ℝ) : Feed := fun i u b =>
  if b = u then 0 else
  restricted p (touch {u}) (next i u) b * m +
  (puncture p (b-next i u) + reduced p 2 (b-next i u)) * t

def samePair (j : Fin 6) (m t : ℝ) :=
  coreMass j*m + 1064/1000*(neighborPair j+nearPrice j)*t

def offPair (j : Fin 6) (m t : ℝ) :=
  1064/1000*(pAverage j*m + fAverage j*t)

variable {m t : ℝ}

theorem legPair_nn (p : unitInterval) (hm : 0 ≤ m) (ht : 0 ≤ t) : 0 ≤ legPair p m t := by
  intro i u b
  rw [legPair]
  split
  · exact le_rfl
  exact add_nonneg (mul_nonneg (res_nn _ _ _ _) hm)
    (mul_nonneg (add_nonneg (puncture_nn _ _) (reduced_nn _ _ _)) ht)

theorem legPair_same (h : Zone p j) (hw : pinned p j) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (A : Finset Point) (B : Config) (u : Point) (i : Dir) :
    (p:ℝ)*arrive p A (legPair p m t) B u u i ≤ samePair j m t /20 := by
  have h₁ := pinned_pair h hw i u A
  have he : next i u-u = edge (rev i) := by rw [next,opposite]; abel
  have h₂ := open_two h.sub A u (next i u)
  have h₃ := fold_open h.sub 2 A u (next i u)
  rw [he] at h₂ h₃
  have h₄ := mul_le_mul h.rate (add_le_add (h₂.trans (paired_neighbor h _))
    (h₃.trans (cube_edge h (edge_mem _))))
    (add_nonneg (sum_nonneg fun _ _ => mul_nonneg (puncture_nn _ _) (puncture_nn _ _))
      (sum_nonneg fun _ _ => mul_nonneg (puncture_nn _ _) (reduced_nn _ _ _))) (by norm_num)
  have hh (b : Point) :
      (if b = next i u then 0 else restricted p (B ∪ touch {next i u}) u b * legPair p m t i u b)
      ≤ restricted p (touch {next i u}) u b * restricted p (touch {u}) (next i u) b * m +
        (puncture p (b-u) * puncture p (next i u-b) +
          puncture p (b-u) * reduced p 2 (next i u-b)) * t := by
    have hn := add_nonneg (mul_nonneg (mul_nonneg (res_nn p (touch {next i u}) u b)
      (res_nn p (touch {u}) (next i u) b)) hm)
      (mul_nonneg (add_nonneg (mul_nonneg (puncture_nn p (b-u)) (puncture_nn p (next i u-b)))
        (mul_nonneg (puncture_nn p (b-u)) (reduced_nn p 2 (next i u-b)))) ht)
    split
    · exact hn
    rw [legPair]
    split
    · rw [mul_zero]; exact hn
    rename_i hb
    have hc : restricted p (B ∪ touch {next i u}) u b ≤ restricted p (touch {next i u}) u b :=
      measureReal_mono fun _ hg => extend
        (Set.sdiff_subset_sdiff Set.Subset.rfl Set.subset_union_right) hg
    rw [mul_add,← mul_assoc,← mul_assoc _ (_+_),← mul_add,← neg_sub (next i u) b,
      puncture_neg,two_flip]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (res_nn _ _ _ _)) hm)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (restrict_open p _ (Ne.symm hb))
        (add_nonneg (puncture_nn _ _) (reduced_nn _ _ _))) ht)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=A) fun b _ => hh b) p.property.1).trans
  simp only [sum_add_distrib,← sum_mul,samePair]
  linarith only [mul_le_mul_of_nonneg_right h₁ hm,mul_le_mul_of_nonneg_right h₄ ht]

theorem legPair_off (h : Zone p j) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (A : Finset Point) (B : Config) (u z : Point) (i : Dir) :
    arrive p A (legPair p m t) B u z i ≤ pathPair p (next i u-z) * m +
      openF p (next i u-z)*t := by
  by_cases he : next i u = z
  · subst z
    simp only [pathPair,openF,sub_self,ite_true,zero_mul,add_zero]
    refine sum_nonpos fun b _ => ?_
    split
    · exact le_rfl
    rename_i hb
    rw [contact_zero p B (Ne.symm hb),zero_mul]
  have hh (b : Point) :
      (if b = next i u then 0 else restricted p (B ∪ touch {next i u}) z b * legPair p m t i u b)
      ≤ T p (b-z) * puncture p (next i u-b) * m +
        (T p (b-z) * puncture p (next i u-b) + T p (b-z) * reduced p 2 (next i u-b)) * t := by
    have hn := add_nonneg (mul_nonneg (mul_nonneg (T_nn p (b-z)) (puncture_nn p (next i u-b))) hm)
      (mul_nonneg (add_nonneg (mul_nonneg (T_nn p (b-z)) (puncture_nn p (next i u-b)))
        (mul_nonneg (T_nn p (b-z)) (reduced_nn p 2 (next i u-b)))) ht)
    split
    · exact hn
    rename_i hb
    rw [legPair]
    split
    · rw [mul_zero]; exact hn
    have hc : restricted p (B ∪ touch {next i u}) z b ≤ T p (b-z) :=
      (res_tau _ _ _ _).trans_eq (Lace.translate nn p _ _)
    rw [mul_add,← mul_assoc,← mul_assoc _ (_+_),← mul_add,← neg_sub (next i u) b,
      puncture_neg,two_flip]
    refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul hc ?_ (res_nn _ _ _ _) (T_nn _ _)) hm)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
        (add_nonneg (puncture_nn _ _) (reduced_nn _ _ _))) ht)
    rw [← puncture_neg,neg_sub]
    exact restrict_open p _ (Ne.symm hb)
  have h₁ := fold_full h.sub 1 A z (next i u)
  rw [reduce_one] at h₁
  have h₂ := fold_full h.sub 2 A z (next i u)
  apply (sum_le_sum (s:=A) fun b _ => hh b).trans
  simp only [sum_add_distrib,← sum_mul,pathPair,openF,ite_eq_right (sub_ne_zero.mpr he),sidesCost]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ hm)
    (mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂]) ht)

end C710.NoBLE.Directed.Spatial.Cut.Strip
