module

public import Insertion.ReservePool

@[expose] public section


/-! M17–M19, lines 1529–1533, 1571–1575. Compare an affine times geometric estimate with the matrix row by bounding successive differences. -/
noncomputable section
namespace C710.NoBLE.Finite.Floor.Reserve
open Finset Extra
open scoped NNReal
variable {m : Inputs} {j : Fin 6}

def accumulated (j : Fin 6) (n : ℕ) : ℝ := 2 * mark j + deposit j n

theorem increase (j : Fin 6) (n : ℕ) :
    accumulated j n + influx j ≤ accumulated j (n+1) := by
  have hg : (1:ℝ) ≤ growth j := by fin_cases j <;> norm_num [growth]
  unfold accumulated
  rw [deposit]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hg (NNReal.coe_nonneg (deposit j n))]

theorem geometric (j : Fin 6) (n : ℕ) :
    ((growth j:ℝ)-1)*(deposit j n:ℝ) = ((growth j:ℝ)^n-1) * influx j := by
  induction n with
  | zero => simp [deposit]
  | succ n ih =>
    rw [deposit,pow_succ]
    push_cast
    linarith only [congrArg (fun x : ℝ => (growth j:ℝ)*x) ih]

def curve (x y f : ℝ) (n : ℕ) := (x + (n:ℝ)*y)*f^n + 2/1000

theorem extend {x y f : ℝ} {t n : ℕ} (hf : 0 ≤ f) (hf' : f ≤ 1)
    (hy : 0 ≤ y) (ht : curve x y f t ≤ accumulated j t)
    (hi : curve x y f (t+1) ≤ curve x y f t + influx j) (hn : t ≤ n) :
    curve x y f n ≤ accumulated j n := by
  suffices curve x y f n ≤ accumulated j n ∧
      curve x y f (n+1) ≤ curve x y f n + influx j from this.1
  induction n,hn using Nat.le_induction with
  | base => exact ⟨ht,hi⟩
  | succ n hn ih =>
    refine ⟨ih.2.trans ((add_le_add ih.1 le_rfl).trans (increase j n)),?_⟩
    have ha := mul_le_mul_of_nonneg_left ih.2 hf
    have hb := mul_nonneg (sub_nonneg.mpr hf') (mul_nonneg hy (pow_nonneg hf (n+1)))
    have hc := mul_nonneg (sub_nonneg.mpr hf') (NNReal.coe_nonneg (influx j))
    simp only [curve,Nat.cast_succ,pow_succ] at ha hb ⊢
    linarith only [ha,hb,hc]

theorem bounds {s : ℝ} {n : ℕ} (hp : 0 ≤ s) (hs : s ≤ accumulated j n * decay j n) :
    ((n:ℝ)+3)*s ≤ (atOrder (inputs j) n 2:ℝ) ∧
    ((n:ℝ)+3)*(37/500 * s) ≤ (atOrder (inputs j) n 3:ℝ) := by
  have ht := NNReal.coe_le_coe.mpr (floor (lower j) (table j) (right j) n)
  push_cast at ht
  have ha : ((n:ℝ)+4)*s ≤ (atOrder (inputs j) n 2:ℝ) := by
    unfold decay accumulated at hs
    linarith only [ht,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (n:ℝ)+4)]
  refine ⟨by linarith only [ha,hp],?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+4)
  linarith only [(Extra.costs j n).2,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (n:ℝ)+3)]

end C710.NoBLE.Finite.Floor.Reserve
