module

public import Insertion.CosTables
public import Insertion.BallRows

@[expose] public section


/-! A11, lines 886–896. Fold all modes to the half-table, and prove a
strict lower bound on the denominator before any finite summation. -/

namespace C710.BallCount.Grid
open Finset Geometry Symbol
variable {P d R : ℕ} [NeZero P] {w : ℕ → ℕ}

def fold (P k : ℕ) := min (k%P) (P-k%P)

theorem fold_le (P k : ℕ) [NeZero P] : fold P k ≤ P/2 := by
  unfold fold
  omega

theorem fold_cos (P k : ℕ) [NeZero P] :
    Real.cos (2*Real.pi*(fold P k : ℝ)/P) = Real.cos (2*Real.pi*k/P) := by
  have ht := Nat.mod_lt k (NeZero.pos P)
  have hp : (P:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne P
  have he : 2*Real.pi*(k:ℝ)/P =
      2*Real.pi*((k%P:ℕ):ℝ)/P + ((k/P:ℕ):ℝ)*(2*Real.pi) := by
    have h : (k:ℝ) = ((k%P:ℕ):ℝ)+P*((k/P:ℕ):ℝ) := by exact_mod_cast (Nat.mod_add_div k P).symm
    conv => lhs; rw [h]
    field_simp
  rw [he,Real.cos_add_nat_mul_two_pi,fold]
  rcases le_total (k%P) (P-k%P) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,Nat.cast_sub ht.le, show 2*Real.pi*((P:ℝ)-↑(k%P))/P =
    2*Real.pi - 2*Real.pi*↑(k%P)/P by field_simp, Real.cos_two_pi_sub]

def entry (P : ℕ) (w : ℕ → ℕ) (k j : ℕ) := w (fold P (k*j))

noncomputable def sample (w : ℕ → ℕ) (x : Node d P) (i : Fin d) (j : ℕ) :=
  decode (entry P w (x i).val j)

omit [NeZero P] in
theorem sample_zero (hw : Valid P w) (x : Node d P) (i : Fin d) :
    sample w x i 0 = 1 := by
  simp [sample, entry, fold, hw.zero, decode, unit]
  norm_num

theorem sample_bound (hw : Valid P w) (x : Node d P) (i : Fin d) (j : ℕ) :
    |sample w x i j| ≤ 1 := by
  have h := hw.bound _ (fold_le P ((x i).val*j))
  have h' : (w (fold P ((x i).val*j)):ℝ) ≤ 2*(unit:ℝ) := by exact_mod_cast h
  have hu : (0:ℝ) < unit := by unfold unit; positivity
  rw [sample,entry,decode,abs_le]
  constructor
  · linarith [show (0:ℝ) ≤ (w (fold P ((x i).val*j)):ℝ)/unit by positivity]
  · linarith [(div_le_iff₀ hu).mpr h']

theorem sample_error (hw : Valid P w) (x : Node d P) (i : Fin d) (j : ℕ) :
    |sample w x i j - angles (mode x) i j| ≤ 1/2^25 := by
  have h := hw.error _ (fold_le P ((x i).val*j))
  rw [fold_cos,Nat.cast_mul,show 2*Real.pi*((x i).val*(j:ℝ))/P =
    2*Real.pi*(x i).val/P*j by ring] at h
  exact h

/-- A single axis step already separates every nonzero mode from one. -/
theorem mode_loss {x : Node d P} (hx : x ∈ nodes d P) (hr : 0 < R) :
    8/(P:ℝ)^2 ≤ (1-stepSymbol (ballSteps d R) (mode x)) * degree (ballSteps d R) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (mem_erase.mp hx).1
  change x i ≠ 0 at hi
  have hu : Pi.single i 1 ∈ ballSteps d R := by
    simp [ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs]
    exact hr
  have hf := (ball_admissible d R hr).finite
  have hm := card_pos hf ⟨_,hu⟩
  have hp : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  let f := fold P (x i).val
  have hk : 1 ≤ f := by
    have hv := ZMod.val_lt (x i)
    have hv' : (x i).val ≠ 0 := by simpa using hi
    unfold f fold
    rw [Nat.mod_eq_of_lt hv]
    omega
  have hk' : (1:ℝ) ≤ f := by exact_mod_cast hk
  have hle : (2:ℝ)*f ≤ P := by
    have : f ≤ P/2 := fold_le _ _
    exact_mod_cast (show 2*f ≤ P by omega)
  have hπ := Real.pi_pos
  have harg : |2*Real.pi*f/P| ≤ Real.pi := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hp]
    nlinarith
  have h := Real.cos_le_one_sub_mul_cos_sq harg
  change Real.cos (2*Real.pi*(fold P (x i).val:ℝ)/P) ≤ _ at h
  rw [fold_cos] at h
  have hmin : 8/(P:ℝ)^2 ≤ 2/Real.pi^2 * (2*Real.pi*f/P)^2 := by
    field_simp
    nlinarith
  rw [step_eq hf,sub_mul,div_mul_cancel₀ _ hm.ne',one_mul]
  have hs : (degree (ballSteps d R):ℝ) = ∑ _ ∈ hf.toFinset, (1:ℝ) := by
    simp [degree, Set.ncard_eq_toFinset_card _ hf]
  rw [hs,← sum_sub_distrib]
  apply le_trans _ (single_le_sum (f := fun y => 1-Real.cos (phase (mode x) y))
    (fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)) (hf.mem_toFinset.mpr hu))
  rw [phase_unit]
  change _ ≤ 1-Real.cos (2*Real.pi*(x i).val/P)
  linarith

def Separated (d R P : ℕ) : Prop :=
  2*((R:ℝ)*(1/2^25)) * degree (ballSteps d R) < 8/(P:ℝ)^2

theorem checked_table (hr : 0 < R) (hw : Valid P w) (hs : Separated d R P) :
    ∀ x ∈ nodes d P, estimate R (sample w x) + R*(1/2^25:ℝ) < 1 := by
  intro x hx
  have he := estimate_error hr _ _ (sample_zero hw x) (fun i j _ => sample_bound hw x i j)
    (by norm_num : (0:ℝ) ≤ 1/2^25) (fun i j _ => sample_error hw x i j)
  have h := lt_of_lt_of_le hs (mode_loss hx hr)
  have hd := lt_of_mul_lt_mul_right h (Nat.cast_nonneg _)
  linarith [(abs_le.mp he).2]

end C710.BallCount.Grid
