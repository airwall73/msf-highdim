module

public import Insertion.RationalGrid

@[expose] public section


/-! A09–A11, lines 889–896. Truncated polynomial multiplication in
degree three or four. Coefficients are differences of naturals so that
the reduction of the arithmetic certificate uses only natural operations. -/
namespace C710.BallCount.Grid.Fast
open Polynomial Finset

structure Diff where
  pos : ℕ
  neg : ℕ

def Diff.val (x : Diff) : ℚ := x.pos - (x.neg:ℚ)

def Diff.plus (x y : Diff) : Diff := ⟨x.pos+y.pos,x.neg+y.neg⟩
def Diff.times (x y : Diff) : Diff :=
  ⟨x.pos*y.pos + x.neg*y.neg, x.pos*y.neg + x.neg*y.pos⟩
def Diff.scale (x : Diff) (m : ℕ) : Diff := ⟨x.pos*m,x.neg*m⟩

theorem Diff.add_val (x y : Diff) : (x.plus y).val = x.val + y.val := by
  simp [plus,val]; ring

theorem Diff.mul_val (x y : Diff) : (x.times y).val = x.val * y.val := by
  simp [times,val]; ring

theorem Diff.scale_val (x : Diff) (m : ℕ) : (x.scale m).val = x.val * m := by
  simp [scale,val]; ring

structure State where
  a : Diff
  b : Diff
  c : Diff
  e : Diff

def start : State := ⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩

def part (w : ℕ → ℕ) (P k j : ℕ) : Diff :=
  (Diff.mk (entry P w k j) unit).scale (2*unit^(j-1))

def advance (w : ℕ → ℕ) (P k : ℕ) (x : State) : State :=
  let u := part w P k 1
  let v := part w P k 2
  let z := part w P k 3
  ⟨x.a.plus u,
   (x.b.plus (x.a.times u)).plus v,
   ((x.c.plus (x.b.times u)).plus (x.a.times v)).plus z,
   (((x.e.plus (x.c.times u)).plus (x.b.times v)).plus (x.a.times z)).plus (part w P k 4)⟩

def center (R : ℕ) (x : State) : Diff :=
  let t := ((x.a.scale unit).plus x.b).scale unit |>.plus x.c
  if R = 3 then t else (t.scale unit).plus x.e

/-- Coefficient j has denominator 2^(25j). -/
structure Fits (R : ℕ) (x : State) (p : ℚ[X]) : Prop where
  zero : p.coeff 0 = 1
  one : x.a.val = p.coeff 1 * unit
  two : x.b.val = p.coeff 2 * unit^2
  three : x.c.val = p.coeff 3 * unit^3
  four : R = 4 → x.e.val = p.coeff 4 * unit^4

theorem fits_start (R : ℕ) : Fits R start 1 := by
  constructor <;> simp [start,Diff.val, coeff_one]

theorem expand (p : ℚ[X]) (R P k : ℕ) (w : ℕ → ℕ) :
    p * factor R P w k = p + ∑ j ∈ range R,
      p * C (2*((entry P w k (j+1):ℚ)/unit-1)) * X^(j+1) := by
  rw [factor,mul_add,mul_one,← mul_assoc, mul_sum]
  apply congrArg (p + ·)
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,map_ofNat]
  ring

set_option maxHeartbeats 1200000
theorem fits_advance {R : ℕ} {x : State} {p : ℚ[X]} (hr : R = 3 ∨ R = 4)
    (h : Fits R x p) (P k : ℕ) (w : ℕ → ℕ) :
    Fits R (advance w P k x) (p * factor R P w k) := by
  rw [expand]
  rcases hr with rfl | rfl
  · constructor
    case four => simp
    all_goals
      simp only [sum_range_succ, sum_range_zero, zero_add, coeff_add, coeff_mul_X_pow', coeff_mul_C]
      try simp only [advance, part, Diff.add_val, Diff.mul_val, Diff.scale_val, h.one, h.two, h.three]
      norm_num [Diff.val,unit,h.zero] <;> ring
  · have h4 := h.four rfl
    constructor
    case' four => intro _
    all_goals
      simp only [sum_range_succ, sum_range_zero, zero_add, coeff_add, coeff_mul_X_pow', coeff_mul_C]
      try simp only [advance, part, Diff.add_val, Diff.mul_val, Diff.scale_val, h.one, h.two, h.three, h4]
      norm_num [Diff.val,unit,h.zero] <;> ring

theorem center_eq {R : ℕ} {x : State} {p : ℚ[X]} (hr : R = 3 ∨ R = 4)
    (h : Fits R x p) :
    (center R x).val = (∑ j ∈ Icc 1 R, p.coeff j) * (unit:ℚ)^R := by
  rcases hr with rfl|rfl
  · rw [show Icc 1 3 = ({1,2,3} : Finset ℕ) by decide]
    simp [center, Diff.add_val, Diff.scale_val,h.one,h.two,h.three]
    ring
  · rw [show Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide]
    simp [center, Diff.add_val, Diff.scale_val,h.one,h.two,h.three,h.four rfl]
    ring

end C710.BallCount.Grid.Fast
