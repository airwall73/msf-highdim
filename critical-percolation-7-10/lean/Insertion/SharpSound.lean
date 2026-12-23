module

public import Insertion.SharpGrid

@[expose] public section


/-! N25, lines 733–746 and 842–844. Clear n¹²(n+1)¹¹ and test every coefficient. -/
noncomputable section
namespace C710.ReturnCertificate.Sharp
open Filter Topology Finset Orbit

namespace Grid
open P
variable {d : Grid} {n k : ℕ}

theorem eval_target (d : Grid) (t : ℝ) :
    eval t d.target = reward d.h d.a d.b d.c (640+t) := by
  simp only [target,plus,smul,prod,eval,reward,price]
  push_cast
  ring

theorem eval_left (d : Grid) (k : ℕ) (t : ℝ) :
    eval t (d.left k) = (640+t)^12 *
      (((10-(k:ℝ))*eval (t+1) (d.Q (k+1)) + k*eval (t+1) (d.Q (k-1))) +
        if k = 0 then 10*(641+t)^11*reward d.h d.a d.b d.c (640+t) else 0) := by
  simp only [left,prod,power,plus,translate,smul,eval,apply_ite (eval t),eval_target]
  push_cast
  simp only [mul_zero,add_zero,mul_one,mul_assoc]

theorem eval_right (d : Grid) (k : ℕ) (t : ℝ) :
    eval t (d.right k) = 10*(640+(k:ℝ)+t)*(641+t)^11*eval t (d.Q k) := by
  simp only [right,prod,power,smul,eval]
  push_cast
  simp only [mul_zero,add_zero,mul_one,mul_assoc]

theorem scaled (n k u v w z : ℝ) (hn : 0 < n)
    (h : n^12 * ((10-k)*v + k*w + 10*(n+1)^11*z) ≤ 10*(n+k)*(n+1)^11*u) :
    (n+1)/10*((10-k)*(v/(n+1)^12)+k*(w/(n+1)^12)) + z ≤ (n+k)*(u/n^12) := by
  field_simp
  linarith only [h]

theorem after (h : d.test = true) (hn : 640 ≤ n) (hk : k ≤ 10) :
    next d.U n k + (if k = 0 then reward d.h d.a d.b d.c n else 0) ≤ ((n:ℝ)+k)*d.U n k := by
  simp only [test,Bool.and_eq_true] at h
  have ht := (Bool.and_eq_true _ _).mp (read h.2 (show k < 11 by omega))
  have hp : 640 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr := P.sound ht.2 (sub_nonneg.mpr hp)
  rw [eval_left,eval_right,show 640+((n:ℝ)-640) = n by ring,show 641+((n:ℝ)-640) = n+1 by ring,
    show 640+(k:ℝ)+((n:ℝ)-640) = n+k by ring] at hr
  simp only [next,U,ite_eq_right (not_lt.mpr hn),ite_eq_right (show ¬n+1 < 640 by omega),
    Nat.cast_add,Nat.cast_one,show (n:ℝ)+1-640 = n-640+1 by ring]
  apply scaled _ _ _ _ _ _ (by linarith)
  simpa only [mul_ite,mul_zero] using hr

theorem valid (h : d.test = true) : Test d.U d.h d.a d.b d.c where
  step n hn k hk := by
    rcases lt_or_ge n 640 with ht|ht
    · exact before h hn ht hk
    exact after h ht hk
  growth k hk := by
    simp only [test,Bool.and_eq_true] at h
    have ht := (Bool.and_eq_true _ _).mp (read h.2 (show k < 11 by omega))
    obtain ⟨C,hc,hh⟩ := P.growth (d.Q k) 15 (of_decide_eq_true ht.1)
    refine ⟨C,hc,?_⟩
    filter_upwards [eventually_ge_atTop 640] with n hn
    have hp : 640 ≤ (n:ℝ) := by exact_mod_cast hn
    have hp' : 0 < (n:ℝ) := by linarith
    have hl := hh ((n:ℝ)-640) n (by linarith) (by linarith) (by linarith)
    rw [U,ite_eq_right (not_lt.mpr hn),abs_div,abs_of_pos (pow_pos hp' _),
      div_le_iff₀ (pow_pos hp' _)]
    exact hl.trans_eq (by ring)

theorem upper (h : d.test = true) :
    d.h*coeff 1 0 0 + d.a*coeff 2 0 0 + 2*(d.b:ℝ)*coeff 3 0 0 + 6*(d.c:ℝ)*coeff 4 0 0 ≤
      reward d.h d.a d.b d.c 0 + d.early 1 1 := by
  have hh := (valid h).upper
  rw [prefix_eq h (n := 1) (k := 1) (by decide) (by decide)] at hh
  exact hh

end Grid

end C710.ReturnCertificate.Sharp
