module

public import Insertion.ShellVerifier

@[expose] public section


/-! Q07. Verify a packed schedule and apply the transpose of the
walk recurrence to every finite sum of the length prices. -/
noncomputable section
namespace C710.Shell.Sheet

open ReturnCertificate Finset Orbit Triangle

variable {d : Sheet} {N m k l b n i : ℕ}

def U (d : Sheet) (N : ℕ) (n i : ℕ) : ℝ :=
  if n < N then d.early n i else (d.Q i).atReal ((n:ℝ)-N)/(n:ℝ)^2

theorem info (h : d.test N m k l b = true) :
    1 < N ∧ 0 < d.D ∧ d.early 1 1 * 10^12 ≤ 6*d.D*Nat.choose 10 k*b := by
  simp only [test,Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

theorem prefix_eq (h : d.test N m k l b = true) (hn : n ≤ N) (hi : i ≤ 11) :
    d.U N n i = d.early n i := by
  have hp := (info h).1
  rcases hn.eq_or_lt with rfl|ht
  · simp only [test,Bool.and_eq_true] at h
    have hh := of_decide_eq_true (read h.1.1.2 (show i < 12 by omega))
    have he : ((d.Q i).p0:ℝ) = (n:ℝ)^2*(d.early n i:ℝ) := by exact_mod_cast hh
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp [U,Poly.atReal,he,hn']
  rw [U,ite_eq_left ht]

theorem nonneg (h : d.test N m k l b = true) (n : ℕ) (hi : i ≤ 10) : 0 ≤ d.U N n i := by
  simp only [test,Bool.and_eq_true] at h
  have ht := read h.1.2 (show i < 11 by omega)
  unfold tailCheck at ht
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ht).1
  unfold U
  split
  · positivity
  next hn =>
    have hp : 0 ≤ (n:ℝ)-N := sub_nonneg.mpr (by exact_mod_cast le_of_not_gt hn)
    unfold Poly.atReal
    positivity

theorem before (h : d.test N m k l b = true) (hn : 1 ≤ n) (hn' : n < N) (hi : i ≤ 10) :
    ReturnCertificate.next (d.U N) n i + (if i = k then d.D * fee N m k l n else 0) ≤
      ((n:ℝ)+i)*d.U N n i := by
  simp only [ReturnCertificate.next,prefix_eq h (n := n+1) (i := i+1) (by omega) (by omega),
    prefix_eq h (n := n+1) (i := i-1) (by omega) (by omega),prefix_eq h (n := n) (i := i)
      hn'.le (by omega),fee,ite_eq_left hn']
  simp only [test,Bool.and_eq_true] at h
  have ht := read h.1.1.1 (show n-1 < N-1 by omega)
  rw [Nat.sub_add_cancel hn] at ht
  have hr := read ht (show i < 11 by omega)
  unfold row at hr
  dsimp only at hr
  rw [← show ((10-i:ℕ):ℝ) = 10-i by rw [Nat.cast_sub hi]; norm_num]
  have hd : (0:ℝ) < divisor m n := by exact_mod_cast divisor_pos m n
  split_ifs at * with he
  · have he' : (n+1:ℝ)*(((10-i:ℕ):ℝ)*d.early (n+1) (i+1)+i*(d.early (n+1) (i-1):ℝ))*
        divisor m n + 10*d.D*(charge m k l n:ℝ) ≤ 10*((n:ℝ)+i)*d.early n i*divisor m n := by
      exact_mod_cast of_decide_eq_true hr
    field_simp
    linarith
  · have he' : (n+1:ℝ)*(((10-i:ℕ):ℝ)*d.early (n+1) (i+1)+i*(d.early (n+1) (i-1):ℝ)) ≤
        10*((n:ℝ)+i)*d.early n i := by exact_mod_cast of_decide_eq_true hr
    linarith

theorem after (h : d.test N m k l b = true) (hn : N ≤ n) (hi : i ≤ 10) :
    ReturnCertificate.next (d.U N) n i + (if i = k then d.D * fee N m k l n else 0) ≤
      ((n:ℝ)+i)*d.U N n i := by
  have hN := (info h).1
  simp only [test,Bool.and_eq_true] at h
  have ht := read h.1.2 (show i < 11 by omega)
  unfold tailCheck at ht
  have hp : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hp' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr := sound (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ht).2) (sub_nonneg.mpr hp)
  have he (t : ℝ) : (d.left N m k i).atReal t =
      ((10-(i:ℝ))*(d.Q (i+1)).atReal (t+1) + i*(d.Q (i-1)).atReal (t+1)) +
      (if i = k then (target N d.D (flat m k)).atReal t else 0) := by
    by_cases h : i = k <;> simp [left,h,Poly.eval_plus,Poly.eval_scale,Poly.eval_shift]
  rw [he,Poly.eval_scale,eval_target] at hr
  push_cast at hr
  rw [show (N:ℝ)+((n:ℝ)-N) = n by ring,show (N:ℝ)+1+((n:ℝ)-N) = n+1 by ring,
    show (N:ℝ)+i+((n:ℝ)-N) = n+i by ring] at hr
  simp only [fee,ReturnCertificate.next,U,ite_eq_right (not_lt.mpr hn),
    ite_eq_right (show ¬n+1 < N by omega),Nat.cast_add,Nat.cast_one,top,Cubic.val,
    show (n:ℝ)+1-N = n-N+1 by ring]
  push_cast
  split_ifs at * <;> field_simp <;> linarith

theorem step (h : d.test N m k l b = true) (hn : 1 ≤ n) (hi : i ≤ 10) :
    ReturnCertificate.next (d.U N) n i + (if i = k then d.D * fee N m k l n else 0) ≤
      ((n:ℝ)+i)*d.U N n i := by
  rcases lt_or_ge n N with ht|ht
  · exact before h hn ht hi
  exact after h ht hi

end C710.Shell.Sheet
