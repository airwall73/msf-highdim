module

public import Insertion.ShellColumns
public import Insertion.ShellTables

@[expose] public section


/-! Q07 and N14–N15, lines 562–574 and 1611–1638.
The positive comparison at each length covers every endpoint of
the specified shell, including all shifts in the three-step average. -/
namespace C710.Continuation

open Shell Shell.Tables StartingPoint WalkBridge Orbit

theorem far_zero : PairBudget 0 (825/10^6) :=
  ⟨237678017/10^12,5863745382/10^12,by norm_num,by norm_num,
    fun _ hx => Sheet.power_bound r280_ok hx (by decide) (by decide) (by decide) (by decide),
    fun _ hx => Sheet.power_bound r360_ok hx (by decide) (by decide) (by decide) (by decide)⟩

theorem far_one : PairBudget 1 (9449/10^6) :=
  ⟨3017241357/10^12,64314982616/10^12,by norm_num,by norm_num,
    fun _ hx => Sheet.power_bound r380_ok hx (by decide) (by decide) (by decide) (by decide),
    fun _ hx => Sheet.power_bound r460_ok hx (by decide) (by decide) (by decide) (by decide)⟩

theorem singleton : alpha^2 * walkPrefix 6 0 ≤ initial 0 := by
  have h := Sheet.weighted_one r106_ok (x := 0) (by simp [l1]) (by decide) (by simp)
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg alpha)).trans (by norm_num [initial,alpha])

theorem small_zero (x : Site 10) (hne : x ≠ 0) (hu : l1 x ≤ 7) :
    alpha * (euclidean x^2 * coeff 1 0 x) ≤ initial 1 := by
  have ha : 0 ≤ alpha := by norm_num [alpha]
  have hl : 1 ≤ l1 x := Nat.pos_of_ne_zero (mt Numeric.l1_eq_zero.mp hne)
  generalize hx : l1 x = k at hl hu
  interval_cases k
  · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_zero r010_ok hx
        (by decide) (by decide)) ha).trans
      (by norm_num [initial,alpha])
  · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_zero r020_ok hx
        (by decide) (by decide)) ha).trans
      (by norm_num [initial,alpha])
  · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_zero r030_ok hx
        (by decide) (by decide)) ha).trans
      (by norm_num [initial,alpha])
  · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_zero r040_ok hx
        (by decide) (by decide)) ha).trans
      (by norm_num [initial,alpha])
  · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_zero r050_ok hx
        (by decide) (by decide)) ha).trans
      (by norm_num [initial,alpha])
  · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_zero r060_ok hx
        (by decide) (by decide)) ha).trans
      (by norm_num [initial,alpha])
  · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_zero r070_ok hx
        (by decide) (by decide)) ha).trans
      (by norm_num [initial,alpha])

set_option maxHeartbeats 1500000 in
theorem small_one (l : Fin 4) (x : Site 10) (hne : x ≠ 0) (hu : l1 x ≤ 7) :
    alpha^2 * walkPrefix l.val x ≤ initial l.succ.succ := by
  have hl : 1 ≤ l1 x := Nat.pos_of_ne_zero (mt Numeric.l1_eq_zero.mp hne)
  generalize hx : l1 x = k at hl hu
  fin_cases l
  · interval_cases k
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r110_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r120_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r130_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r140_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r150_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r160_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r170_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
  · interval_cases k
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r111_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r121_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r131_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r141_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r151_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r161_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r171_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
  · interval_cases k
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r112_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r122_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r132_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r142_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r152_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r162_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r172_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
  · interval_cases k
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r113_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r123_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r133_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r143_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r153_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r163_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])
    · exact (mul_le_mul_of_nonneg_left (Sheet.weighted_one r173_ok hx
          (by decide) (by simp)) (sq_nonneg alpha)).trans
        (by norm_num [initial,alpha])

theorem checked_table : InitialTable :=
  ⟨singleton,small_zero,small_one,far_zero,far_one⟩

theorem checked_shells : WalkShells := checked_table.shells

end C710.Continuation
