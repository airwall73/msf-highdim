module

public import C710.Proofs.GreenEnclosures

@[expose] public section


/-! The first Green function at the origin for the deleted-edge resolvent. -/
noncomputable section
namespace C710.ReturnCertificate

open Finset Orbit Returns

/-- R18, lines 622 and 644. An odd walk cannot return to zero. -/
theorem count_odd (d n : ℕ) (hn : n % 2 = 1) : count d n 0 = 0 := by
  induction d generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [count]
  | succ d ih =>
    rw [count_split,interleave]
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    by_cases he : ∃ j, i = 2*j
    · obtain ⟨j,rfl⟩ := he
      rw [show Fin.tail (0 : Site (d+1)) = (0 : Site d) from rfl, ih _ (by omega)]
      simp
    simp [line_other i (not_exists.mp he)]

theorem even_rate (n c : ℕ) (hc : (2*n).choose n * table n 10 = c) :
    coeff 0 (2*n) 0 = (c:ℝ)/20^(2*n) := by rw [coeff_count,count_zero,hc]

theorem odd_rate (n : ℕ) (hn : n % 2 = 1) : coeff 0 n 0 = 0 := by
  rw [coeff_count,count_odd _ _ hn,Nat.cast_zero,zero_div]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
/-- R18, line 644. The exact returns through time twelve bound S₁
below. The nonnegative time-thirteen remainder for S₂ bounds it above. -/
theorem first_bound : 105946/100000 < coeff 1 0 0 ∧ coeff 1 0 0 < 105959/100000 := by
  have p0 := even_rate 0 1 (by decide +kernel)
  have p1 := odd_rate 1 (by decide +kernel)
  have p2 := even_rate 1 20 (by decide +kernel)
  have p3 := odd_rate 3 (by decide +kernel)
  have p4 := even_rate 2 1140 (by decide +kernel)
  have p5 := odd_rate 5 (by decide +kernel)
  have p6 := even_rate 3 102800 (by decide +kernel)
  have p7 := odd_rate 7 (by decide +kernel)
  have p8 := even_rate 4 12310900 (by decide +kernel)
  have p9 := odd_rate 9 (by decide +kernel)
  have p10 := even_rate 5 1797279120 (by decide +kernel)
  have p11 := odd_rate 11 (by decide +kernel)
  have p12 := even_rate 6 304004778000 (by decide +kernel)
  have r (i : ℕ) := recursion (n := 0) (by decide) i (0 : Point)
  have t (i : ℕ) := recursion (n := 1) (by decide) i (0 : Point)
  have hl := green_pos (show 1 ≤ 4 by decide) 13 (0 : Point)
  have hu := green_pos (show 2 ≤ 4 by decide) 13 (0 : Point)
  have hs := second_bound
  have r0 := r 0
  have t0 := t 0
  have r1 := r 1
  have t1 := t 1
  have r2 := r 2
  have t2 := t 2
  have r3 := r 3
  have t3 := t 3
  have r4 := r 4
  have t4 := t 4
  have r5 := r 5
  have t5 := t 5
  have r6 := r 6
  have t6 := t 6
  have r7 := r 7
  have t7 := t 7
  have r8 := r 8
  have t8 := t 8
  have r9 := r 9
  have t9 := t 9
  have r10 := r 10
  have t10 := t 10
  have r11 := r 11
  have t11 := t 11
  have r12 := r 12
  have t12 := t 12
  clear r t
  norm_num at *
  constructor <;> linarith

end C710.ReturnCertificate
