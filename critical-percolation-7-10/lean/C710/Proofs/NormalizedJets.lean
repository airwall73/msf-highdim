module

public import C710.Proofs.NumeratorGain
public import C710.Proofs.JetStability

@[expose] public section


/-! Uniform estimates on the normalized jets at the punctured limit. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
variable {a b : ℝ} {L : ℕ → ℝ} {W : Frequency d → ℝ} {P V : Values}

def symbol (c : ℝ) (i : Fin d) (k : Frequency d) (l : ℕ) :=
  if l ≤ 2 then den (frequencyNorm k) l (model c i k l) else 0

def qjet (N F : Site d → ℝ) (i : Fin d) (L : ℕ → ℝ) (k : Frequency d) (j : ℕ) :=
  (frequencyNorm k : ℂ)^(j+2) * limit N F i L j k

theorem symbol_bound (hr : 0 < frequencyNorm k) (c : ℝ) (i : Fin d) (l : ℕ) :
    ‖symbol c i k l‖ ≤ 2 * |c| := by
  unfold symbol
  split
  next hl =>
    rw [den_norm hr]
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl|rfl|rfl
    · simp only [model,↓reduceIte,Nat.cast_zero,zero_sub,Real.rpow_neg hr.le,
        Real.rpow_two,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (frequencyNorm k))]
      rw [mul_left_comm,inv_mul_cancel₀ (by positivity)]
      linarith [abs_nonneg c]
    · have ht : |k i| ≤ frequencyNorm k := (norm_le_pi_norm k i).trans (Marked.norm_le k)
      norm_num [model,Real.rpow_neg_one,abs_mul]
      rw [inv_mul_le_iff₀ hr,mul_comm (frequencyNorm k)]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    · norm_num [model,abs_mul]
  next => rw [norm_zero]; positivity

theorem scale_recurrence (hp : Point N F i L k (W k) P V)
    (ht : Sequence N F i b L W) (hj : j ≤ d-2) :
    Jet.convolution (qjet N F i L k) (fun l => den (frequencyNorm k) l (V l)) j =
      rel (frequencyNorm k) j (P j) := by
  rw [(hp.converges ht _ hj).2,rel,Jet.convolution,Jet.convolution,mul_sum]
  apply sum_congr rfl
  intro l hl
  have hr : (frequencyNorm k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.pos.ne'
  have he : (frequencyNorm k:ℂ)^l * (frequencyNorm k:ℂ)^(j-l) =
      (frequencyNorm k:ℂ)^j := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hl))]
  unfold qjet den rel
  rw [pow_add,← he]
  field_simp

/-- D11–D12, lines 395–401. Both quotients have the same models for
their scaled coefficients. On the small-gain set the jets stay bounded. -/
structure Bounds (i : Fin d) (k : Frequency d) (a c A b y : ℝ) (q v : Values) : Prop where
  nonnegative : 0 ≤ y
  gap : b ≤ ‖v 0‖
  num : ∀ j ≤ d-2, ‖Jet.convolution q v j - numModel a j‖ ≤ A*y
  diff : ∀ j ≤ d-2, ‖v j - symbol c i k j‖ ≤ A*y
  bound : ∀ j ≤ d-2, ‖q j‖ ≤ A*(1+y)

theorem bounds (hd : 7 ≤ d) (h : Input N F a c) (ht : Sequence N F i b L W) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k P V, Point N F i L k (W k) P V →
      Bounds i k a c A b (gain k (W k)) (qjet N F i L k)
        (fun l => den (frequencyNorm k) l (V l)) := by
  obtain ⟨B,hB,hb⟩ := num_gain hd h ht
  obtain ⟨D,hD,hd'⟩ := den_gain hd h ht
  choose! C hC hq using fun j (hj : j ≤ d-2) => uniform hd h ht hj
  let E := ∑ j ∈ range (d-2+1), C j
  have hE : 0 ≤ E := sum_nonneg fun _ hj => hC _ (Nat.le_of_lt_succ (mem_range.mp hj))
  refine ⟨B+D+E,by positivity,?_⟩
  intro k P V hp
  have hr := hp.pos
  have hw := (hp.control 0).one
  have hy : 0 ≤ gain k (W k) := by unfold gain; positivity
  refine ⟨hy,?_,?_,?_,?_⟩

  · rw [hp.flow _ (by omega),raw_zero,den_norm hr,Nat.cast_zero,zero_sub,Real.rpow_neg hr.le,
      Real.rpow_two,le_inv_mul_iff₀ (by positivity)]
    exact le_trans (by nlinarith [mul_nonneg ht.positive.le (sq_nonneg (frequencyNorm k))])
      ((ht.gap k hp.box).trans (Complex.re_le_norm _))
  · intro j hj
    rw [scale_recurrence hp ht hj]
    exact (hb k P V hp j hj).trans (mul_le_mul_of_nonneg_right (by linarith) hy)
  · intro j hj
    exact (hd' k P V hp j hj).trans (mul_le_mul_of_nonneg_right (by linarith) hy)
  · intro j hj
    have hh : C j ≤ E := single_le_sum (f := C)
      (fun _ hl => hC _ (Nat.le_of_lt_succ (mem_range.mp hl)))
      (mem_range.mpr (Nat.lt_succ_of_le hj))
    rw [qjet,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    have hlim := (hp.converges ht j hj).1.norm.const_mul (frequencyNorm k ^ (j+2))
    apply le_of_tendsto hlim
    exact .of_forall fun n => (hq j hj k P V hp n).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end C710.Deconvolution.Endpt
