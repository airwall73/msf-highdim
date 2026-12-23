module

public import Insertion.RationalGrid
public import Insertion.HeatRows

@[expose] public section


/-! A11, lines 861–896. After proving the analytic tails, the cosine
tables, the global gap and the rounding direction, each remaining input
is a triple of natural number inequalities. The right sides are the
integer totals independently reproduced by ball_check.py. -/

namespace C710.BallCount.Grid

/-- A11, lines 886–896. Period 18, 9 coordinates, nonzero modes only. -/
def Sums9 : Prop :=
  totalCost 9 3 18 1158 1 cos18 ≤ 232218765989700947121498001 ∧
  totalCost 9 3 18 1158 2 cos18 ≤ 294817010440107336699309954 ∧
  totalCost 9 3 18 1158 3 cos18 ≤ 431432285676668221856932808

theorem certificate9 (h : Sums9) :
    Certificate 8 3 18 (3) 540 1016 1291 2077 := by
  have hm := degrees.2.2
  have hs : Separated 9 3 18 := by
    rw [Separated,hm]
    norm_num
  have short := total_bound (by decide : 0 < 3) hm valid18 hs 540
  refine ⟨(add_le_add (short 0 h.1) tails9.1).trans ?_,
    (add_le_add (short 1 h.2.1) tails9.2.1).trans ?_,
    (add_le_add (short 2 h.2.2) tails9.2.2).trans ?_⟩ <;>
    norm_num [timeWeight, Nat.factorial]

/-- A11, lines 886–896. Period 30, 8 coordinates, nonzero modes only. -/
def Sums8 : Prop :=
  totalCost 8 3 30 832 1 cos30 ≤ 1115534760165571006770693790 ∧
  totalCost 8 3 30 832 2 cos30 ≤ 1538662435142772802562204165 ∧
  totalCost 8 3 30 832 3 cos30 ≤ 2756604677779818981501720581

theorem certificate8 (h : Sums8) :
    Certificate 7 3 30 (51/20) 775 1475 2035 3884 := by
  have hm := degrees.2.1
  have hs : Separated 8 3 30 := by
    rw [Separated,hm]
    norm_num
  have short := total_bound (by decide : 0 < 3) hm valid30 hs 775
  refine ⟨(add_le_add (short 0 h.1) tails8.1).trans ?_,
    (add_le_add (short 1 h.2.1) tails8.2.1).trans ?_,
    (add_le_add (short 2 h.2.2) tails8.2.2).trans ?_⟩ <;>
    norm_num [timeWeight, Nat.factorial]

/-- A11, lines 886–896. Period 48, 7 coordinates, nonzero modes only. -/
def Sums7 : Prop :=
  totalCost 7 4 48 2240 1 cos48 ≤ 400547165747079004530219063 ∧
  totalCost 7 4 48 2240 2 cos48 ≤ 630720448770742561631481016 ∧
  totalCost 7 4 48 2240 3 cos48 ≤ 1667778089777837258870119354

theorem certificate7 (h : Sums7) :
    Certificate 6 4 48 (231/100) 1136 592 934 3559 := by
  have hm := degrees.1
  have hs : Separated 7 4 48 := by
    rw [Separated,hm]
    norm_num
  have short := total_bound (by decide : 0 < 4) hm valid48 hs 1136
  refine ⟨(add_le_add (short 0 h.1) tails7.1).trans ?_,
    (add_le_add (short 1 h.2.1) tails7.2.1).trans ?_,
    (add_le_add (short 2 h.2.2) tails7.2.2).trans ?_⟩ <;>
    norm_num [timeWeight, Nat.factorial]

end C710.BallCount.Grid
