module

public import Insertion.OrderEnvelope

@[expose] public section


/-! M17–M19, lines 1571–1575. Certify the complete matrix price as a scalar order test. -/
noncomputable section
namespace C710.NoBLE.Finite
open Finset
open scoped NNReal

/-- The contraction proof for the concrete 3 by 3 recurrence costs at
most 75(N+2) times the scalar power. A single word suffices to feed
the resulting majorant into the matrix rule for Computed. -/
def quarter : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1/4

theorem quarter_pow (n : ℕ) : (quarter^n) 0 0 = (1/4:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply,Fin.sum_univ_one,ih,pow_succ]
    rfl

theorem quarter_test : Collatz quarter := by
  have h : 0 ≤ witness quarter 0 := by
    unfold witness
    apply sum_nonneg
    intro i _
    rw [Fin.sum_univ_one,quarter_pow]
    positivity
  constructor
  · intro i j
    norm_num [quarter]
  · intro i
    fin_cases i
    simp [quarter,div_eq_mul_inv,mul_comm]
  · intro i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    linarith

def scalarWord : Blocks (Fin 1) where
  B := quarter
  D := quarter
  C _ := Matrix.of fun _ _ => 1
  left _ := 1
  right _ _ := 1
  b := quarter_test
  d := quarter_test
  cpos := fun _ _ _ => zero_le_one
  csum := by intro t i; norm_num [Fin.sum_univ_one]
  lpos := fun _ => zero_le_one
  lsum := by norm_num [Fin.sum_univ_one]
  rend := by intros; norm_num

theorem scalar_word (n : ℕ) : scalarWord.word n 0 = (1/4:ℝ)^n := by
  simp only [Blocks.word,scalarWord,Fin.sum_univ_one,quarter_pow,Nat.sub_zero,
    pow_zero,Matrix.one_apply,ite_true,Matrix.of_apply,one_mul,mul_one]

def matrixRate (m : Inputs) (i : Fin 5) (N : ℕ) : ℝ :=
  if N < 2 then 0 else (atOrder m (N-2) i:ℝ)

def matrixTotal (t : Five × Five) (i : Fin 5) : ℝ :=
  (values t.1 i:ℝ) + (values t.2 i:ℝ) + 2 * envelope 50

variable {m : Inputs} {t : Five × Five}

theorem matrix_prefix (h : Enclosed m t) (i : Fin 5) :
    ∑ n ∈ range 50, matrixRate m i n ≤ (values t.1 i:ℝ) + (values t.2 i:ℝ) := by
  have hh := add_le_add (NNReal.coe_le_coe.mpr (h.1 i)) (NNReal.coe_le_coe.mpr (h.2 i))
  simp only [evenSum,oddSum,Finset.sum_apply,NNReal.coe_sum,ite_apply,Pi.zero_apply,
    ← sum_add_distrib] at hh
  rw [show 50 = 2+48 from rfl,sum_range_add]
  have he : ∑ n ∈ range 2, matrixRate m i n = 0 := by
    exact sum_eq_zero fun n hn => ite_eq_left (mem_range.mp hn)
  rw [he,zero_add]
  apply le_trans _ hh
  refine sum_le_sum fun n _ => ?_
  rw [matrixRate,ite_eq_right (by omega : ¬2+n < 2),Nat.add_sub_cancel_left]
  split <;> simp

theorem matrix_computed (ht : test m) (h : Enclosed m t) (i : Fin 5) :
    Computed (matrixRate m i) (matrixTotal t i) := by
  apply Computed.matrix
  refine ⟨fun n => ?_,add_le_add (matrix_prefix h i) le_rfl,1,scalarWord,?_⟩
  · unfold matrixRate; split <;> positivity
  intro N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  refine ⟨{0},singleton_subset_iff.mpr (mem_range.mpr (by omega)),?_⟩
  rw [sum_singleton,scalar_word,matrixRate,ite_eq_right (by omega : ¬n+2 < 2),Nat.add_sub_cancel]
  apply (order_direct ht n i).trans
  rw [pow_succ,mul_comm ((1/4:ℝ)^n),← mul_assoc]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [Nat.cast_nonneg (α:=ℝ) n]

end C710.NoBLE.Finite
