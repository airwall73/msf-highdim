module

public import C710.Proofs.JetEquation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section


/-! D06 for actual derivatives at a point. -/
noncomputable section
namespace C710.Deconvolution.Jet

open Finset

variable {H : ℕ → ℝ} {n m : ℕ} {C B x y r : ℝ}
open Filter Topology

def scaled (r b : ℝ) (f : ℝ → ℂ) (j : ℕ) :=
  (b:ℂ) * (r:ℂ)^j * iteratedDeriv j f 0

theorem scaled_norm {b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (f : ℝ → ℂ) (j : ℕ) :
    ‖scaled r b f j‖ = b * r^j * ‖iteratedDeriv j f 0‖ := by
  simp [scaled,norm_pow,abs_of_nonneg hr,abs_of_nonneg hb]

theorem leibniz {a b : ℝ} {f g : ℝ → ℂ} (ha : a*b = 1)
    (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0) (r : ℝ) :
    scaled r 1 (f*g) n = convolution (scaled r a f) (scaled r b g) n := by
  rw [scaled,iteratedDeriv_mul hf hg,mul_sum,convolution]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : (a:ℂ) * b * ((r:ℂ)^j * r^(n-j)) = (r:ℂ)^n := by
    rw [← Complex.ofReal_mul,ha,Complex.ofReal_one,one_mul,← pow_add,Nat.add_sub_of_le hj']
  unfold scaled
  rw [Complex.ofReal_one,one_mul,← he]
  ring

theorem Term.increase (h : Term H n C x) (hh : ∀ j, 0 ≤ H j) (hc : C ≤ B) :
    Term H n B x := by
  obtain ⟨u,j,hj,hn,h⟩ := h
  exact ⟨u,j,hj,hn,h.trans (mul_le_mul_of_nonneg_right hc (prod_nonneg fun i _ => hh _))⟩

/-- D06, lines 357–364. Apply the quotient rule to the actual function
χ·(N/F). The denominator and its gap are scaled by r⁻². -/
theorem clipped_rule (hB : 0 ≤ B) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (H : ℕ → ℝ) (χ N F : ℝ → ℂ),
      0 < r → (∀ j, 0 ≤ H j) →
      ContDiffAt ℝ n χ 0 → ContDiffAt ℝ n N 0 → ContDiffAt ℝ n F 0 →
      (∀ j ≤ n, ‖scaled r 1 χ j‖ ≤ B) →
      (∀ j ≤ n, Scale H B j (scaled r 1 N j)) →
      (∀ j ≤ n, 0 < j → Scale H B j (scaled r (r^2)⁻¹ F j)) →
      1 ≤ B * ‖scaled r (r^2)⁻¹ F 0‖ →
      Term H n C (r^(n+2) * ‖iteratedDeriv n (χ * (N / F)) 0‖) := by
  let M (l : ℕ) := ∑ j ∈ range (l+1), (l.choose j : ℝ) * (B*B)
  have hm (l) : 0 ≤ M l := sum_nonneg fun _ _ => by positivity
  obtain ⟨C,hC,h⟩ := quotient (sum_nonneg (s := range (n+1)) (fun l _ => hm l)) hB n
  refine ⟨C,hC,?_⟩
  intro r H χ N F hr hH hχ hN hF hc hn hf h₀
  have hz : F 0 ≠ 0 := by
    intro he
    norm_num [scaled,he] at h₀
  let U := χ * (N / F)
  have hu : ContDiffAt ℝ n U 0 := by
    unfold U
    rw [div_eq_mul_inv]
    exact hχ.mul (hN.mul (hF.inv hz))
  have he : χ * N =ᶠ[𝓝 0] U * F := by
    filter_upwards [hF.continuousAt.eventually_ne hz] with z hz'
    simp [U,mul_assoc,div_mul_cancel₀ _ hz']
  have hl {l : ℕ} (hl : l ≤ n) : (l : WithTop ℕ∞) ≤ n := by exact_mod_cast hl
  suffices ht : Term H n C ‖scaled r (r^2) U n‖ by
    rw [scaled_norm hr.le (sq_nonneg _),mul_comm (r^2),← pow_add] at ht
    exact ht
  refine h H (scaled r 1 (χ*N)) (scaled r (r^2)⁻¹ F) (scaled r (r^2) U)
    n rfl hH ?_ ?_ hf h₀
  · intro l hln
    rw [leibniz (a := 1) (b := 1) (by norm_num) (hχ.of_le (hl hln)) (hN.of_le (hl hln))]
    exact (product hB hH (fun j hj => hc j (hj.trans hln))
      (fun j hj => hn j (hj.trans hln))).increase hH
      (single_le_sum (f := M) (fun j _ => hm j) (mem_range.mpr (by omega : l < n+1)))
  · intro l hln
    rw [← leibniz (mul_inv_cancel₀ (by positivity)) (hu.of_le (hl hln)) (hF.of_le (hl hln))]
    exact congrArg (fun a => (↑(1:ℝ):ℂ) * r^l * a) (he.iteratedDeriv_eq l)

end C710.Deconvolution.Jet
