module

public import C710.Proofs.PointLimit
public import C710.Proofs.MatchedJet

@[expose] public section


/-! Dimensionless gains for the low multiplier derivatives. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
variable {a b : ℝ} {L : ℕ → ℝ} {W : Frequency d → ℝ} {P V : Values}

def gain (k : Frequency d) (w : ℝ) := frequencyNorm k ^ d * w
def rel (r : ℝ) (j : ℕ) (z : ℂ) := (r:ℂ)^j * z
def den (r : ℝ) (j : ℕ) (z : ℂ) := ((r:ℂ)^2)⁻¹ * rel r j z
def numModel (a : ℝ) (j : ℕ) : ℂ := if j = 0 then (a:ℂ) else 0

theorem Point.power (hp : Point N F i L k (W k) P V)
    {x : ℝ} (hx : 1/8 ≤ x) (hu : x ≤ d) :
    frequencyNorm k ^ x ≤ gain k (W k) := by
  have ht := hp.control 0
  have hh := absorb (β := x) (z := d) (t := 0) hp.pos ht.one ht.radial (by norm_num) hu
    (by linarith)
  simpa [gain] using hh

theorem Point.high (hd : 7 ≤ d) (hp : Point N F i L k (W k) P V)
    (ht : Sequence N F i b L W) (hl : 3 ≤ j) (hj : j ≤ d-2) :
    frequencyNorm k ^ ((j:ℝ)-2) * max ‖P j‖ ‖V j‖ ≤ gain k (W k) := by
  have hh := ((hp.pn j hj).norm.max (hp.vf j hj).norm).const_mul
    (frequencyNorm k ^ ((j:ℝ)-2))
  apply le_of_tendsto hh
  filter_upwards [ht.growth.eventually (eventually_ge_atTop (1/frequencyNorm k))] with n hn
  have he := high_product (j := fun _ : Fin 1 => j) hd le_rfl (order_lower hd)
    (order_eq hd).le hp.pos (ht.ge n) (by
      rw [div_le_iff₀ (zero_lt_one.trans_le (ht.ge n)),mul_comm]
      exact (div_le_iff₀ hp.pos).mp hn) (hp.control n)
    (fun _ => hl) (by simpa using hj)
  simpa [factors,size,poly,order,gain,Nat.sub_add_cancel (by omega : 2 ≤ d)] using he

theorem den_norm {r : ℝ} (hr : 0 < r) (j : ℕ) (z : ℂ) :
    ‖den r j z‖ = r ^ ((j:ℝ)-2) * ‖z‖ := by
  simp [den,rel,norm_pow,abs_of_pos hr,Real.rpow_sub hr,div_eq_mul_inv]
  ring

/-- D11, lines 393–396. All orders of the normalized denominator
differ from one common model by at most C r^d W. -/
theorem den_gain (hd : 7 ≤ d) (h : Input N F a c) (ht : Sequence N F i b L W) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k P V, Point N F i L k (W k) P V → ∀ j ≤ d-2,
      ‖den (frequencyNorm k) j (V j) -
        (if j ≤ 2 then den (frequencyNorm k) j (model c i k j) else 0)‖ ≤ A * gain k (W k) := by
  have ha : 0 ≤ remainderCost F := by
    unfold remainderCost
    exact mul_nonneg (by positivity) (tsum_nonneg fun x =>
      mul_nonneg (weight_nonneg _ _) (abs_nonneg _))
  refine ⟨1 + remainderCost F,by positivity,?_⟩
  intro k P V hp j hj
  have hr := hp.pos
  have hw := (hp.control 0).one
  have hg : 0 ≤ gain k (W k) := by unfold gain; positivity
  split
  next hlow =>
    have h₀ := raw_error hd h.mf hlow (matched h hlow i k)
    have hd' : (7:ℝ) ≤ d := by exact_mod_cast hd
    have hx := hp.power (x := 1/4) (by norm_num) (by linarith)
    rw [hp.flow _ hlow]
    unfold den rel
    rw [← mul_sub,← mul_sub,norm_mul,norm_mul,norm_inv,norm_pow,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (frequencyNorm k ^ 2)⁻¹)).trans ?_
    rw [show (9/4:ℝ) = 2+1/4 by norm_num,Real.rpow_add hr,Real.rpow_two]
    calc
      _ = remainderCost F * frequencyNorm k ^ (1/4:ℝ) := by field_simp
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one) hx (by positivity) (by positivity)
  next hhigh =>
    rw [sub_zero,den_norm hr]
    exact (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)).trans
      ((hp.high hd ht (by omega) hj).trans
        (le_mul_of_one_le_left hg (le_add_of_nonneg_right ha)))

end C710.Deconvolution.Endpt
