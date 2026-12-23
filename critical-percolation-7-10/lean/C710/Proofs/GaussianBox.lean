module

public import C710.Proofs.GaussianLine

@[expose] public section


/-! Gaussian majorization and its Fourier bound on the centred torus in §2.1. -/

noncomputable section
namespace C710.Gaussian

open Finset Real
open scoped Real

variable {L : ℝ} {d : ℕ}

/-- T01, lines 132–134. Absolute summability justifies factorization
of the Fourier sum on ℤ^d, even in the empty product case. -/
theorem tensor (f : Fin d → ℤ → ℂ) (hs : ∀ i, Summable (f i)) :
    HasSum (fun x : Site d => ∏ i, f i (x i)) (∏ i, ∑' n, f i n) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ht := ih (fun i => f i.succ) fun i => hs _
    have hs' := summable_mul_of_summable_norm (f := f 0)
      (g := fun x : Site d => ∏ i : Fin d, f i.succ (x i))
      (hs 0).norm ht.summable.norm
    have hh := (hs 0).hasSum.mul ht hs'
    apply (Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).hasSum_iff.mp
    simpa [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv_apply] using hh

/-- T01, line 132. A Gaussian of scale L with value exp(πd) at zero. -/
def majorant (L : ℝ) (x : Site d) : ℝ :=
  exp π ^ d * ∏ i, exp (-π * (L^2)⁻¹ * (x i : ℝ)^2)

/-- T01, line 132. It dominates one throughout the box. -/
theorem box (hL : 1 ≤ L) (x : Site d) (hx : ‖x‖ ≤ L) :
    1 ≤ majorant L x := by
  have h : exp π ^ d = ∏ _i : Fin d, exp π := by simp
  rw [majorant,h,← prod_mul_distrib]
  apply one_le_prod₀
  intro i _
  rw [← exp_add,Real.one_le_exp_iff]
  have hi : |(x i : ℝ)| ≤ L := by simpa only [Int.norm_eq_abs] using (norm_le_pi_norm x i).trans hx
  have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hh
  have h : (L^2)⁻¹ * (x i : ℝ)^2 ≤ 1 := by
    rw [← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    simpa using hh
  linarith [mul_le_mul_of_nonneg_left h pi_pos.le]

/-- T01, lines 132–134. The Fourier coefficient of the product is a
product of modulated Gaussian factors with the paper's normalization. -/
theorem factor (hL : 1 ≤ L) (k : Frequency d) :
    HasSum (fun x : Site d => (majorant L x : ℂ) * character k x)
      ((exp π : ℂ)^d * ∏ i, ∑' n, wave L (k i) n) := by
  have hh := (tensor (fun i => wave L (k i)) (fun i => wave_sum hL _)).mul_left
    ((exp π : ℂ)^d)
  refine hh.congr_fun fun x => ?_
  simp only [majorant,wave,character,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_prod,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum,prod_mul_distrib,
    mul_assoc]

/-- T01, lines 132–134. The majorant itself has a finite spatial sum. -/
theorem mass_finite (hL : 1 ≤ L) (d : ℕ) :
    Summable (majorant (d := d) L) := by
  have hh := (Complex.hasSum_re (factor hL (0 : Frequency d))).summable
  simpa [character] using hh

/-- T01, lines 133–134. The centred-torus estimate with explicit
constants C = (exp(π) mass)^d and c = 1/(8π). -/
theorem torus (hL : 1 ≤ L) {k : Frequency d} (hk : k ∈ torusBox d) :
    ‖fourier (majorant L) k‖ ≤ (exp π * mass)^d * L^d *
      exp (-(1/(8*π)) * L^2 * frequencyNorm k ^ 2) := by
  rw [fourier,(factor hL k).tsum_eq,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),norm_prod]
  have hm := prod_le_prod₀ (s := (univ : Finset (Fin d)))
    (fun i _ => norm_nonneg (∑' n, wave L (k i) n)) (fun i _ => wave_bound hL (abs_le.mpr ⟨hk.1 i,hk.2 i⟩))
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ exp π ^ d)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_sum,← Finset.mul_sum,
    frequencyNorm,sq_sqrt (by positivity)]
  ring

/-- T01, lines 132–134. Pointwise domination of the full box indicator,
including its complement. -/
theorem majorizes (hL : 1 ≤ L) (x : Site d) :
    (if ‖x‖ ≤ L then (1:ℝ) else 0) ≤ majorant L x := by
  split
  · exact box hL x ‹_›
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => (exp_pos _).le)

end C710.Gaussian
