module

public import Insertion.BallRows

@[expose] public section


/-! A11, lines 863–875. Rational majorants for the two infinite-time
terms in the finite grid bound. The lower bound on g must apply to
the entire tail. Separate monotonicity of the finite polynomial would
go in the wrong direction. -/

noncomputable section
namespace C710.BallCount.Grid
open Finset

variable {c g T b E C G : ℝ} {d R n : ℕ}

theorem root_bound (ht : 0 < T) (hC : 0 < C) (hc : C ≤ c)
    (hb : 0 ≤ b) (hs : 1 ≤ b^2 * (4*(3141592/1000000)*C*T)) :
    Real.sqrt (Real.pi/c) / (2*Real.pi) / Real.sqrt T ≤ b := by
  have hc' := hC.trans_le hc
  have hp := Real.pi_pos
  have hπ : (3141592:ℝ)/1000000 ≤ Real.pi := by linarith [Real.pi_gt_d6]
  have hu : 1 ≤ b^2 * (4*Real.pi*c*T) := by
    apply hs.trans
    gcongr
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hc', mul_pow, mul_pow, Real.sq_sqrt ht.le]
  calc
    _ ≤ Real.pi * (b^2 * (4*Real.pi*c*T)) := le_mul_of_one_le_right hp.le hu
    _ = _ := by ring

def gaussianBudget (d n : ℕ) (b T : ℝ) : ℝ :=
  b^d / n.factorial * (T^(n+1) / ((d:ℝ)/2-(n+1:ℝ)))

theorem near_le (hd : 2*(n+1) < d) (ht : 0 < T) (hC : 0 < C) (hc : C ≤ c)
    (hb : 0 ≤ b) (hs : 1 ≤ b^2 * (4*(3141592/1000000)*C*T)) :
    nearError d n c T ≤ gaussianBudget d n b T := by
  have h := root_bound ht hC hc hb hs
  have he : (0:ℝ) < d/2-(n+1:ℝ) := by
    have h' : 2*((n:ℝ)+1) < d := by exact_mod_cast hd
    linarith
  rw [nearError, density, Real.rpow_sub ht, show (d:ℝ)/2 = 1/2*(d:ℝ) by ring,
    Real.rpow_mul_natCast ht.le, ← Real.sqrt_eq_rpow,
    show (n:ℝ)+1 = ((n+1:ℕ):ℝ) by simp, Real.rpow_natCast]
  calc
    _ = gaussianBudget d n (Real.sqrt (Real.pi/c) / (2*Real.pi) / Real.sqrt T) T := by
      rw [gaussianBudget,div_pow (Real.sqrt (Real.pi/c) / (2*Real.pi)) (Real.sqrt T),Nat.cast_add_one]
      ring
    _ ≤ _ := by
      unfold gaussianBudget
      have := hC.trans_le hc
      gcongr

/-- A reduced Taylor argument keeps the lower polynomial short. -/
theorem exp_lower {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v)
    (hs : v ≤ ∑ i ∈ range 7, timeWeight i (y/128)) (he : E ≤ v^128) :
    E ≤ Real.exp y := by
  have h : v ≤ Real.exp (y/128) := hs.trans (Real.sum_le_exp_of_nonneg (by positivity) 7)
  apply he.trans
  apply (pow_le_pow_left₀ hv h 128).trans_eq
  rw [← Real.exp_nat_mul, show ((128:ℕ):ℝ)*(y/128) = y by norm_num; ring]

def exponentialBudget (n : ℕ) (G T E : ℝ) : ℝ :=
  E⁻¹ * ∑ i ∈ range (n+1), (G⁻¹)^(n+1-i) * timeWeight i T

theorem cancel_term (hg : 0 < g) (i : ℕ) (hi : i ≤ n+1) :
    (g⁻¹)^(n+1) * timeWeight i (g*T) = (g⁻¹)^(n+1-i) * timeWeight i T := by
  rw [timeWeight, timeWeight, mul_pow,
    show (g⁻¹)^(n+1) = (g⁻¹)^(n+1-i) * (g⁻¹)^i by rw [← pow_add,Nat.sub_add_cancel hi]]
  simp only [inv_pow]
  field_simp

theorem far_le (ht : 0 < T) (hG : 0 < G) (hg : G ≤ g)
    (hE : 0 < E) (he : E ≤ Real.exp (G*T)) :
    farError n g T ≤ exponentialBudget n G T E := by
  have hg' := hG.trans_le hg
  rw [farError, Real.exp_neg, mul_assoc, mul_sum, exponentialBudget]
  have ha : E ≤ Real.exp (g*T) :=
    he.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hg ht.le))
  have hinv : (Real.exp (g*T))⁻¹ ≤ E⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hE ha
  apply mul_le_mul hinv _ _ (by positivity)
  · refine sum_le_sum fun i hi => ?_
    rw [cancel_term hg' i (mem_range.mp hi).le]
    unfold timeWeight
    gcongr
  · exact sum_nonneg fun i _ => by unfold timeWeight; positivity

/-- A11, lines 863–875. Only rational arithmetic remains after the
losses, variance, pairing count and exponential bounds are supplied. -/
theorem errors_le {a : ℝ} {m : ℕ} (hd : 2*(n+1) < d+1)
    (ht : 0 < T) (hm : degree (ballSteps (d+1) R) = m)
    (hC : 0 < C) (hc : C ≤ curvature d R a)
    (hb : 0 ≤ b) (hs : 1 ≤ b^2 * (4*(3141592/1000000)*C*T))
    (hG : 0 < G) (hg : G ≤ gap d R a)
    (hE : 0 < E) (he : E ≤ Real.exp (G*T)) :
    errors d R n a T ≤ gaussianBudget (d+1) n b T + (m:ℝ)⁻¹ * exponentialBudget n G T E := by
  rw [errors, hm]
  exact add_le_add (near_le hd ht hC hc hb hs)
    (mul_le_mul_of_nonneg_left (far_le ht hG hg hE he) (by positivity))

end C710.BallCount.Grid
