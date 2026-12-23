module

public import Insertion.StripGrowthBox
public import Insertion.StripEarly

@[expose] public section


/-! M17–M19, lines 1571–1575. The available shift allowance can
absorb a twentieth of the root estimate after moving the origin. -/
noncomputable section
namespace C710.NoBLE.Finite.Extra
open Finset
open scoped NNReal
variable {m : Inputs} {n : ℕ}

theorem long (j : Fin 6) (n : ℕ) :
    15*((n:ℝ)+6) * (atOrder (inputs j) (n+2) 0:ℝ) ≤
      (atOrder (inputs j) (n+2) 2:ℝ) := by
  let m := inputs j
  let C := if (n+2)%2 = 0 then m.C1 else m.C2
  let H := if (n+2+2)%2 = 0 then m.H3 else m.H2
  have he : pays m C H := by
    unfold C H
    rw [show (n+2+2)%2 = (n+2)%2 by omega]
    split; exact (terminal j).1; exact (terminal j).2
  have hv := wide (improved j) (boxes j).2 n
  have ht := covers he (v:=exactState m (n+2)) hv
  let v := exactState m (n+2+1)
  have hr : 15 * (dot v.p (Y m):ℝ) ≤ (dot v.w (vector m.E):ℝ) + dot v.p (W m H) := by
    have hh : 15 * dot v.p (Y m) ≤ dot v.w (vector m.E)+dot v.p (W m H) := ht
    exact_mod_cast hh
  change 15*((n:ℝ)+6) * (dot v.p (Y m):ℝ) ≤
    ((((n+2+2+2:ℕ):ℝ≥0)*(dot v.w (vector m.E)+dot v.p (W m H)):ℝ≥0):ℝ)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (n:ℝ)+6)]

theorem later (j : Fin 6) (n : ℕ) :
    10 * ((atOrder (inputs j) (n+2) 2:ℝ) + 9 * (atOrder (inputs j) (n+2) 0:ℝ)) ≤
      9 * (199/10) * (atOrder (inputs j) (n+2) 3:ℝ) := by
  have hc := (costs j (n+2)).2
  push_cast at hc
  have ha (x a b c : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (h : 37*(x+2+3)*b ≤ 500*(x+2+4)*c) (ht : 15*(x+6)*a ≤ b) :
      10*(b+9*a) ≤ 9*(199/10)*c := by
    have hs : 37*b ≤ 600*c := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < x+6)
      linarith only [h,mul_nonneg hx hb]
    linarith only [hs,ht,mul_nonneg hx ha,hb]
  exact ha _ _ _ _ (Nat.cast_nonneg n) (by positivity) (by positivity) hc (long j n)

def shiftFactor (n : ℕ) : ℝ := if n = 0 then 6 else 9

theorem factor_pos (n : ℕ) : 0 < shiftFactor n := by unfold shiftFactor; split <;> norm_num

theorem budget (j : Fin 6) (n : ℕ) :
    (shiftFactor n + 1) * ((atOrder (inputs j) n 2:ℝ) +
      shiftFactor n * (atOrder (inputs j) n 0:ℝ)) ≤
      shiftFactor n * (199/10) * (atOrder (inputs j) n 3:ℝ) := by
  match n with
  | 0 => simpa only [shiftFactor,ite_true,show (6:ℝ)+1 = 7 by norm_num] using early j
  | 1 => simpa only [shiftFactor,ite_eq_right (by decide : (1:ℕ) ≠ 0),show (9:ℝ)+1 = 10 by norm_num] using second j
  | n+2 =>
    rw [shiftFactor,ite_eq_right (by omega),show (9:ℝ)+1 = 10 by norm_num]
    exact later j n
end C710.NoBLE.Finite.Extra
