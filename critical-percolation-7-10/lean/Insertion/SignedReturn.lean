module

public import C710.Proofs.FirstGreen

@[expose] public section


/-! N25, lines 733–746 and 842–844. Include the first Green power in the signed return tests. -/
noncomputable section
namespace C710.ReturnCertificate.Sharp
open Filter Topology Finset Orbit

def reward (h a b c t : ℝ) := h + price a b c t
def future (h a b c : ℝ) (n : ℕ) := h * coeff 1 n 0 + rest a b c n

theorem future_step (h a b c : ℝ) (n : ℕ) :
    future h a b c n - future h a b c (n+1) = reward h a b c n * coeff 0 n 0 := by
  unfold future reward
  rw [recursion (n := 0) (by decide) n]
  linear_combination rest_step a b c n

structure Test (U : Schedule) (h a b c : ℝ) : Prop where
  step : ∀ n ≥ 1, ∀ k ≤ 10, next U n k + (if k = 0 then reward h a b c n else 0) ≤
    ((n:ℝ)+k)*U n k
  growth : ∀ k ≤ 10, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |U n k| ≤ C*(n:ℝ)^3

variable {U : Schedule} {h a b c : ℝ}

theorem Test.summable (t : Test U h a b c) : Summable (fun n : ℕ => bill U n / n) := by
  simp only [bill,sum_div]
  apply summable_sum
  intro s _
  obtain ⟨C,hC,hh⟩ := t.growth s.card (card_bound s)
  apply Summable.of_norm_bounded_eventually_nat ((four_sum (vertex s)).mul_left (11*C))
  filter_upwards [hh,eventually_ge_atTop 1] with n hn hn'
  have ht : 0 < (n:ℝ) := by exact_mod_cast hn'
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hk : (s.card:ℝ) ≤ 10 := by exact_mod_cast card_bound s
  have hp := prob_pos n s
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (mul_nonneg hp (by positivity)),
    abs_of_pos ht,div_le_iff₀ ht]
  calc
    _ ≤ prob n s * (11*n) * (C*(n:ℝ)^3) := by
      have hh' : (n:ℝ)+s.card ≤ 11*n := by linarith
      gcongr
    _ = 11*C*((n:ℝ)*n*n*prob n s)*n := by ring
    _ ≤ 11*C*(((n:ℝ)+1)*(n+2)*(n+3)*prob n s)*n := by gcongr <;> linarith

theorem Test.increase (t : Test U h a b c) (n : ℕ) (hn : 1 ≤ n) :
    future h a b c n - bill U n ≤ future h a b c (n+1) - bill U (n+1) := by
  have hh (s : Face) := mul_le_mul_of_nonneg_left (t.step n hn s.card (card_bound s)) (prob_pos n s)
  have hs := sum_le_sum (s := univ) fun s _ => hh s
  simp only [mul_add (prob n _),sum_add_distrib,Finset.card_eq_zero,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true] at hs
  have he : prob n ∅ = coeff 0 n 0 := by rw [prob,show vertex (∅ : Face) = 0 by ext; simp [vertex]]
  rw [he,← forward] at hs
  simp only [← mul_assoc] at hs
  unfold bill at *
  linarith [future_step h a b c n]

theorem Test.upper (t : Test U h a b c) :
    h*coeff 1 0 0 + a*coeff 2 0 0 + 2*b*coeff 3 0 0 + 6*c*coeff 4 0 0 ≤
      reward h a b c 0 + U 1 1 := by
  obtain ⟨f,g,hf,hg,he⟩ := rest_split a b c
  have hf' : Tendsto (fun n => h*coeff 1 n 0 + f n) atTop (𝓝 0) := by
    simpa using (((decay (by decide : 1 ≤ 4) 0).const_mul h).add hf)
  have hh : future h a b c 1 - bill U 1 ≤ 0 := by
    apply error_nonpos hf' (hg.sub t.summable)
    intro n hn
    have hu : future h a b c 1 - bill U 1 ≤ future h a b c n - bill U n := by
      induction n,hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact ih.trans (t.increase n hn)
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    apply hu.trans_eq
    rw [future,he]
    field_simp
    ring
  have hz := future_step h a b c 0
  rw [Triangle.delta] at hz
  norm_num at hz
  rw [start_bill] at hh
  have he' : future h a b c 0 = h*coeff 1 0 0 + a*coeff 2 0 0 + 2*b*coeff 3 0 0 +
      6*c*coeff 4 0 0 := by
    simp [future,rest,z2,z3,z4]
    ring
  linarith

end C710.ReturnCertificate.Sharp
