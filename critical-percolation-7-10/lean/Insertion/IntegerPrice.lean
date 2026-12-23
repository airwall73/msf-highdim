module

public import Insertion.IntegerProduct

@[expose] public section


/-! A11, lines 891–896. A one-sided integer division implements the
outward rounding of a single mode in units of 2^(-60). -/

namespace C710.BallCount.Grid.Fast
open Polynomial

def up (n d : ℕ) := (n+d-1)/d

def bound (h E U G : ℕ) := up (2^60 * U^2 * E^h) (E^2 * G^h)

def charge (m R h : ℕ) (x : State) :=
  let c := center R x
  let E := m*unit^R
  let r := R*m*unit^(R-1)
  let U := (c.pos-c.neg)+(c.neg-c.pos)+r
  let G := E+c.neg-(c.pos+r)
  bound h E U G

theorem up_le (n d : ℕ) (hd : 0 < d) : ⌈(n:ℚ)/d⌉₊ ≤ up n d := by
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have hl : n ≤ up n d * d := by
    have he := Nat.div_add_mod (n+d-1) d
    have hm := Nat.mod_lt (n+d-1) hd
    unfold up
    rw [mul_comm]
    omega
  exact_mod_cast hl

theorem bound_le (h E U G : ℕ) {j δ : ℚ} (he : 0 < E) (hj : j+δ < 1)
    (hu : (U:ℚ) = (|j|+δ)*E) (hg : (G:ℚ) = (1-(j+δ))*E) :
    ⌈2^60 * ((|j|+δ)^2 * (1-(j+δ))⁻¹^h)⌉₊ ≤ bound h E U G := by
  have hp : 0 < 1-(j+δ) := sub_pos.mpr hj
  have hg' : 0 < G := by
    have : (0:ℚ) < G := by rw [hg]; positivity
    exact_mod_cast this
  have ha := up_le (2^60 * U^2 * E^h) (E^2 * G^h) (by positivity)
  apply le_trans _ ha
  apply le_of_eq
  congr 1
  push_cast
  rw [hu,hg,mul_pow,mul_pow,inv_pow]
  field_simp
  ring

theorem abs_diff (u v : ℕ) :
    (((u-v)+(v-u):ℕ):ℚ) = |(u:ℚ)-v| := by
  rcases le_total u v with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem charge_le {m R : ℕ} (hm : 0 < m) (hr : R = 3 ∨ R = 4) {p : ℚ[X]} {x : State}
    (hx : Fits R x p) (h : ℕ) : rounded m R h p ≤ charge m R h x := by
  let j := quotient m R p
  let δ := (R:ℚ)/unit
  let c := center R x
  let E := m*unit^R
  let r := R*m*unit^(R-1)
  have hunit : 0 < unit := by unfold unit; positivity
  have he : 0 < E := by unfold E; positivity
  have hc : c.val = j*E := by
    rw [show c = center R x from rfl,center_eq hr hx]
    unfold j quotient E
    push_cast
    field_simp
  have hd : (r:ℚ) = δ*E := by
    unfold r E δ
    push_cast
    rcases hr with rfl|rfl <;> norm_num [unit] <;> ring
  change (if j+δ < 1 then ⌈2^60 * ((|j|+δ)^2 * (1-(j+δ))⁻¹^h)⌉₊ else 0) ≤
    bound h E ((c.pos-c.neg)+(c.neg-c.pos)+r) (E+c.neg-(c.pos+r))
  split
  next hj =>
    apply bound_le _ _ _ _ he hj
    · rw [Nat.cast_add,abs_diff,← Diff.val,hc,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℚ) E),hd,add_mul]
    · have hge : c.pos+r ≤ E+c.neg := by
        have hlt := mul_lt_mul_of_pos_right hj (by exact_mod_cast he : (0:ℚ) < E)
        have : (c.pos:ℚ)+r ≤ E+c.neg := by
          unfold Diff.val at hc
          linarith
        exact_mod_cast this
      rw [Nat.cast_sub hge,Nat.cast_add,Nat.cast_add,hd]
      unfold Diff.val at hc
      linarith
  next => exact Nat.zero_le _

end C710.BallCount.Grid.Fast
