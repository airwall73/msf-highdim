module

public import Insertion.OuterMatrix

@[expose] public section


/-! M17–M19, lines 1571–1575. Collatz tests for both matrices in each box. -/
namespace C710.NoBLE.Finite

open Finset

def Vec.atFin (v : Vec) : Fin 3 → ℕ := ![v.x,v.y,v.z]
def Mat.atFin (m : Mat) : Fin 3 → Vec := ![m.x,m.y,m.z]

noncomputable def realMat (m : Mat) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ((m.atFin i).atFin j : ℝ) / scale

def total (v : Vec) := v.x+v.y+v.z

def small (m : Mat) := ∀ i, 8 * total (m.atFin i) ≤ scale
def bounded (m : Mat) := ∀ i, total (m.atFin i) ≤ 100*scale
def checks (m : Inputs) : Prop :=
  small m.B ∧ small m.D ∧ bounded m.A ∧ bounded (tr m.A) ∧ bounded m.Ab ∧
  bounded m.C1 ∧ bounded m.C2 ∧ bounded m.H2 ∧ bounded m.H3 ∧
  total m.P ≤ 100*scale ∧ total m.E ≤ 100*scale ∧ total m.I ≤ 100*scale ∧
  total m.hS ≤ 100*scale ∧ total m.hE ≤ 100*scale ∧ total m.hI ≤ 100*scale

instance (m : Inputs) : Decidable (checks m) := by unfold checks small bounded; infer_instance

theorem small_collatz {m : Mat} (h : small m) : Collatz (realMat m) := by
  let M := realMat m
  have hp (i j) : 0 ≤ M i j := by
    simp only [M,realMat,Matrix.of_apply,scale]
    positivity
  have hi (i) : ∑ j, M i j ≤ 1/8 := by
    simp only [M,realMat,Matrix.of_apply,← Finset.sum_div,Fin.sum_univ_three]
    have ha : 8 * (total (m.atFin i) : ℝ) ≤ scale := by exact_mod_cast h i
    simp only [total,Nat.cast_add] at ha
    simp only [Vec.atFin,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    rw [div_le_iff₀ (by norm_num [scale] : 0 < (scale:ℝ))]
    change ((m.atFin i).x:ℝ) + (m.atFin i).y + (m.atFin i).z ≤ 1/8*(scale:ℝ)
    linarith
  have power (n : ℕ) (i) : 0 ≤ ∑ j, (M^n) i j ∧ ∑ j, (M^n) i j ≤ (1/8:ℝ)^n := by
    induction n generalizing i with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
      simp only [pow_succ',Matrix.mul_apply]
      rw [sum_comm]
      simp only [← mul_sum]
      refine ⟨sum_nonneg (fun j _ => mul_nonneg (hp i j) (ih j).1),?_⟩
      apply le_trans _ (mul_le_mul_of_nonneg_right (hi i) (pow_nonneg
        (show (0:ℝ) ≤ 1/8 by norm_num) n))
      rw [sum_mul]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).2 (hp i j)
  have hl (i) : 1 ≤ witness M i := by
    have ha (n : ℕ) (_ : n ∈ range 20) : 0 ≤ (4:ℝ)^n * ∑ j, (M^n) i j :=
      mul_nonneg (by positivity) (power n i).1
    simpa [Matrix.one_apply,witness] using single_le_sum ha (show 0 ∈ range 20 by decide)
  have hu (i) : witness M i ≤ 2 := by
    apply le_trans (b := ∑ n ∈ range 20, (1/2:ℝ)^n)
    · exact sum_le_sum fun n _ => (mul_le_mul_of_nonneg_left (power n i).2
        (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n)).trans_eq (by rw [← mul_pow]; norm_num)
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    norm_num
  refine ⟨hp,fun i => ?_,fun i j => by change witness M i ≤ 10^4*witness M j; linarith [hl j,hu i]⟩
  have hh : (∑ j, M i j * witness M j) ≤ (∑ j, M i j) * 2 := by
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu j) (hp i j)
  exact hh.trans (by change (∑ j, M i j) * 2 ≤ witness M i / 4; linarith [hi i,hl i])

structure Verified (m : Inputs) (t : Five × Five) : Prop where
  sizes : checks m
  left : Collatz (realMat m.B)
  right : Collatz (realMat m.D)
  price : sums m = t

theorem verify {m : Inputs} {t : Five × Five} (hs : checks m) (ht : sums m = t) :
    Verified m t :=
  ⟨hs,small_collatz hs.1,small_collatz hs.2.1,ht⟩

theorem matrix0 : Verified m0 t0 := verify (by decide +kernel) initial_sums
theorem matrix1 : Verified m1 t1 := verify (by decide +kernel) row1_sums
theorem matrix2 : Verified m2 t2 := verify (by decide +kernel) row2_sums
theorem matrix3 : Verified m3 t3 := verify (by decide +kernel) row3_sums
theorem matrix4 : Verified m4 t4 := verify (by decide +kernel) row4_sums
theorem matrix5 : Verified m5 t5 := verify (by decide +kernel) row5_sums

end C710.NoBLE.Finite
