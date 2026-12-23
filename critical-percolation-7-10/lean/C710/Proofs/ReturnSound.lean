module

public import C710.Proofs.ReturnVerifier

@[expose] public section


/-! Lift the finite integer checks into the real recurrence. -/
noncomputable section
namespace C710.ReturnCertificate

open MeasureTheory Filter Topology Finset Triangle Orbit

variable {n k : ℕ} {s : Face} {x : Point}

namespace Book

variable {d : Book}

theorem eval_left (d : Book) (k : ℕ) (t : ℝ) :
    (d.leftPoly k).atReal t =
      ((10-(k:ℝ))*(d.Q (k+1)).atReal (t+1) + k*(d.Q (k-1)).atReal (t+1)) +
        (if k = 0 then 10*(129+t)*price d.a d.b d.c (128+t) else 0) := by
  by_cases h : k = 0 <;>
    simp [leftPoly,h,Poly.eval_plus,Poly.eval_scale,Poly.eval_shift,Poly.eval_target]

theorem after (h : d.test = true) (hn : 128 ≤ n) (hk : k ≤ 10) :
    next d.U n k + (if k = 0 then price d.a d.b d.c n else 0) ≤ ((n:ℝ)+k)*d.U n k := by
  simp only [test,Bool.and_eq_true] at h
  have ht := read h.2 (show k < 11 by omega)
  unfold tailTest at ht
  have hp : 128 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp' : 0 < (n:ℝ) := by linarith
  have hr := Poly.sound (of_decide_eq_true ht) (sub_nonneg.mpr hp)
  rw [eval_left,Poly.eval_scale,show 128+((n:ℝ)-128) = n by ring,show 129+((n:ℝ)-128) = n+1 by ring] at hr
  push_cast at hr
  rw [show 128+(k:ℝ)+((n:ℝ)-128) = n+k by ring] at hr
  simp only [next,U,ite_eq_right (not_lt.mpr hn),ite_eq_right (show ¬n+1 < 128 by omega),
    Nat.cast_add,Nat.cast_one,show (n:ℝ)+1-128 = n-128+1 by ring]
  split_ifs at * <;> field_simp <;> linarith

/-- NB5, lines 842–844. From step 128 onward, clearing denominators
leaves two polynomials of degree at most seven with ordered coefficients. -/
theorem valid (h : d.test = true) : Valid d.U d.a d.b d.c where
  step n hn k hk := by
    rcases lt_or_ge n 128 with ht|ht
    · exact before h hn ht hk
    exact after h ht hk
  growth k _ := by
    obtain ⟨C,hc,hh⟩ := (d.Q k).bound
    refine ⟨C,hc,?_⟩
    filter_upwards [eventually_ge_atTop 128] with n hn
    have hp : 128 ≤ (n:ℝ) := by exact_mod_cast hn
    have hp' : 0 < (n:ℝ) := by linarith
    have ht := hh _ (sub_nonneg.mpr hp)
    rw [show 128+((n:ℝ)-128) = n by ring] at ht
    rw [U,ite_eq_right (not_lt.mpr hn),abs_div,abs_of_pos (pow_pos hp' _),
      div_le_iff₀ (pow_pos hp' _)]
    exact ht.trans_eq (by ring)

/-- NB5, lines 842–844. Check a signed test against the exact integral. -/
theorem upper (h : d.test = true) :
    d.a*coeff 2 0 0 + 2*(d.b:ℝ)*coeff 3 0 0 + 6*(d.c:ℝ)*coeff 4 0 0 ≤
      price d.a d.b d.c 0 + d.early 1 1 := by
  have hh := (valid h).upper
  rw [prefix_eq h (n := 1) (k := 1) (by decide) (by decide)] at hh
  exact hh

end Book
end C710.ReturnCertificate
