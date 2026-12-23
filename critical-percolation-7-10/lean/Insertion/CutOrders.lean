module

public import Insertion.CutTree

@[expose] public section


/-! N29, lines 749 and 1571–1577. The percolation lace kernels, with signs included. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Batch
variable {p : unitInterval}

def unitAt (n : ℕ) : K := if n = 0 then K.delta 1 else K.delta 0

def actual (hp : p < pc nnSteps) (n : ℕ) : Coefficients where
  xi := K.scale ((-1:ℝ)^n) (((tree hp none n).stopped hp).sub (unitAt n))
  psi i := K.scale ((-1:ℝ)^n / mu p)
    (((tree hp none n).outputAt hp i).sub (K.scale (mu p) (unitAt n)))
  directed i := K.scale ((-1:ℝ)^n) ((tree hp (some i) n).stopped hp)
  pi i j := K.scale ((-1:ℝ)^n) ((tree hp (some i) n).outputAt hp j)

theorem at_zero (hp : p < pc nnSteps) :
    (tree hp none 0).stopAt 0 = 1 := by
  change (Batch.singleton p root).stopAt 0 = _
  rw [single_stop,x_zero]

theorem exit_zero (hp : p < pc nnSteps) (i : Dir) :
    (tree hp none 0).exitAt i 0 = mu p := by
  change (Batch.singleton p root).exitAt i 0 = _
  rw [single_exit]
  exact (zero_sum hp i).tsum_eq

theorem x_pos (hp : p < pc nnSteps) (n : ℕ) (x : Point) :
    0 ≤ (tree hp none n).stopAt x - (unitAt n).fn x := by
  by_cases h : n = 0 ∧ x = 0
  · obtain ⟨rfl,rfl⟩ := h
    simp [unitAt,K.delta,atom,at_zero]
  have hh : (unitAt n).fn x = 0 := by
    by_cases hn : n = 0
    · simp [unitAt,hn,K.delta,atom,show x ≠ 0 from fun hx => h ⟨hn,hx⟩]
    simp [unitAt,hn,K.delta,atom]
  rw [hh,sub_zero]
  exact stop_nn _ _
theorem p_pos (hp : p < pc nnSteps) (i : Dir) (n : ℕ) (x : Point) :
    0 ≤ (tree hp none n).exitAt i x - mu p * (unitAt n).fn x := by
  by_cases h : n = 0 ∧ x = 0
  · obtain ⟨rfl,rfl⟩ := h
    simp [unitAt,K.delta,atom,exit_zero]
  have hh : (unitAt n).fn x = 0 := by
    by_cases hn : n = 0
    · simp [unitAt,hn,K.delta,atom,show x ≠ 0 from fun hx => h ⟨hn,hx⟩]
    simp [unitAt,hn,K.delta,atom]
  rw [hh,mul_zero,sub_zero]
  exact exit_nn _ _ _

theorem scaled_sign {f : K} (a : ℝ) (h : ∀ x, 0 ≤ f.fn x) :
    OneSign (K.scale a f) :=
  (le_total 0 a).imp (fun ha x => mul_nonneg ha (h x))
    (fun ha x => mul_nonpos_of_nonpos_of_nonneg ha (h x))

theorem psi_sign (hp : p < pc nnSteps) (n : ℕ) (i : Dir) :
    OneSign ((actual hp n).psi i) :=
  scaled_sign _ (p_pos hp i n)

theorem pi_sign (hp : p < pc nnSteps) (n : ℕ) (i j : Dir) :
    OneSign ((actual hp n).pi i j) :=
  scaled_sign _ ((tree hp (some i) n).exit_nn j)

theorem abs_xi (hp : p < pc nnSteps) (n : ℕ) (x : Point) :
    |(actual hp n).xi.fn x| = (tree hp none n).stopAt x - (unitAt n).fn x := by
  change |(-1:ℝ)^n * ((tree hp none n).stopAt x - (unitAt n).fn x)| = _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (x_pos hp n x)]

theorem abs_psi (hp : p < pc nnSteps) (h : 0 < mu p) (n : ℕ) (i : Dir) (x : Point) :
    mu p * |((actual hp n).psi i).fn x| =
      (tree hp none n).exitAt i x - mu p * (unitAt n).fn x := by
  change mu p * |(-1:ℝ)^n / mu p * ((tree hp none n).exitAt i x -
    mu p * (unitAt n).fn x)| = _
  rw [abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos h,abs_of_nonneg (p_pos hp i n x),
    ← mul_assoc,mul_one_div_cancel h.ne',one_mul]

theorem abs_directed (hp : p < pc nnSteps) (n : ℕ) (i : Dir) (x : Point) :
    |((actual hp n).directed i).fn x| = (tree hp (some i) n).stopAt x := by
  change |(-1:ℝ)^n * (tree hp (some i) n).stopAt x| = _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (stop_nn _ _)]

theorem abs_pi (hp : p < pc nnSteps) (n : ℕ) (i j : Dir) (x : Point) :
    |((actual hp n).pi i j).fn x| = (tree hp (some i) n).exitAt j x := by
  change |(-1:ℝ)^n * (tree hp (some i) n).exitAt j x| = _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (exit_nn _ _ _)]

end Cut

end C710.NoBLE.Directed.Spatial
