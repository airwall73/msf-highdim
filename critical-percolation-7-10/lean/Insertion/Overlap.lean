module

public import Insertion.Unimodal
public import Insertion.Fibres

@[expose] public section


/-! S06, lines 461–468. Translating the filled ball by a coordinate
unit removes exactly one point in each nonempty fibre. -/

noncomputable section
namespace C710.BallCount
open Numeric Lace Finset
variable {d R : ℕ}

def rest (i : Fin (d+1)) (y : Site (d+1)) : Site d := fun j => y (i.succAbove j)

def edge (i : Fin (d+1)) (R : ℕ) (z : Site d) : Site (d+1) :=
  i.insertNth (-((R-l1 z : ℕ):ℤ)) z

theorem parts (i : Fin (d+1)) (y : Site (d+1)) :
    l1 y = (y i).natAbs + l1 (rest i y) := by
  unfold l1
  rw [Fin.sum_univ_succAbove _ i]
  rfl

theorem parts_shift (i : Fin (d+1)) (y : Site (d+1)) :
    l1 (Pi.single i 1-y) = (1-y i).natAbs + l1 (rest i y) := by
  rw [parts i]
  simp [l1,rest,Fin.succAbove_ne]

theorem lost (i : Fin (d+1)) (R : ℕ) :
    ((fibres (d+1) R).filter (fun y => R < l1 (Pi.single i 1-y))).card = size d R := by
  have he (z : Site d) : rest i (edge i R z) = z := by
    funext j
    simp [rest,edge]
  have ha (z : Site d) : edge i R z i = -((R-l1 z : ℕ):ℤ) := by simp [edge]
  have hb : size d R = (fibres d R).card := Set.ncard_eq_toFinset_card _ (fullBall_finite d R)
  rw [hb,eq_comm]
  refine card_bij (fun z _ => edge i R z) ?_ ?_ ?_
  · intro z hz
    rw [mem_fibres] at hz
    rw [mem_filter,mem_fibres,parts i,parts_shift,he,ha]
    omega
  · intro z _ w _ h
    exact (he z).symm.trans ((congrArg (rest i) h).trans (he w))
  · intro y hy
    rw [mem_filter,mem_fibres,parts i,parts_shift] at hy
    refine ⟨rest i y,(mem_fibres _).mpr (by omega),?_⟩
    unfold edge
    apply Fin.insertNth_eq_iff.mpr
    exact ⟨by omega,rfl⟩

theorem unit_overlap (i : Fin (d+1)) (R : ℕ) :
    convolution (filled (d+1) R) (filled (d+1) R) (Pi.single i 1) =
      (size (d+1) R:ℝ) - size d R := by
  rw [convolution,tsum_eq_sum (s := fibres (d+1) R)]
  · rw [← lost i R, ← sum_boole]
    have hs : (size (d+1) R:ℝ) = ∑ _ ∈ fibres (d+1) R, (1:ℝ) := by
      simp [size, fibres, Set.ncard_eq_toFinset_card _ (fullBall_finite _ _)]
    rw [hs,← sum_sub_distrib]
    refine sum_congr rfl fun y hy => ?_
    have hl := (mem_fibres _).mp hy
    by_cases ht : l1 (Pi.single i 1-y) ≤ R
    · simp [filled,hl,ht,not_lt.mpr ht]
    · simp [filled,hl,ht,lt_of_not_ge ht]
  · intro y hy
    rw [mem_fibres] at hy
    simp [filled,hy]

theorem overlap_le {x : Site (d+1)} (hx : x ≠ 0) (R : ℕ) :
    convolution (filled (d+1) R) (filled (d+1) R) x ≤
      (size (d+1) R:ℝ) - size d R := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  rw [← unit_overlap i]
  apply (filled_decreasing _ _ |>.conv (filled_decreasing _ _) (filled_sum _ _) (filled_sum _ _)).global
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Pi.single_eq_same, Int.natAbs_one]
    omega
  · simp [hj]

theorem triple_le_zero (d R : ℕ) (x : Site d) :
    let B := filled d R
    convolution (convolution B B) B x ≤ convolution (convolution B B) B 0 := by
  exact (filled_powers d R 2).2.global (x := x) (y := 0) (by simp)

end C710.BallCount
