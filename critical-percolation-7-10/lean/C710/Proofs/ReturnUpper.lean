module

public import C710.Proofs.ReturnPotential

@[expose] public section


/-! The exact upper bound certified by a schedule. -/
noncomputable section
namespace C710.ReturnCertificate

open MeasureTheory Filter Topology Finset Triangle Orbit

variable {n k : ℕ} {s : Face} {x : Point}

variable {U : Schedule} {a b c : ℝ}

theorem Valid.summable (h : Valid U a b c) : Summable (fun n : ℕ => bill U n / n) := by
  simp only [bill,sum_div]
  apply summable_sum
  intro s _
  obtain ⟨C,hC,hh⟩ := h.growth s.card (card_bound s)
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

/-- NB5, lines 842–844. A validated schedule bounds the linear combination
of actual integrals, including a negative multiple for the lower test. -/
theorem Valid.upper (h : Valid U a b c) :
    a*coeff 2 0 0 + 2*b*coeff 3 0 0 + 6*c*coeff 4 0 0 ≤ price a b c 0 + U 1 1 := by
  obtain ⟨f,g,hf,hg,he⟩ := rest_split a b c
  have hh : rest a b c 1 - bill U 1 ≤ 0 := by
    apply error_nonpos hf (hg.sub h.summable)
    intro n hn
    have hu : rest a b c 1 - bill U 1 ≤ rest a b c n - bill U n := by
      induction n,hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact ih.trans (h.increase hn)
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    apply hu.trans_eq
    rw [he]
    field_simp
    ring
  have hz := rest_step a b c 0
  rw [Triangle.delta] at hz
  norm_num at hz
  rw [start_bill] at hh
  have he' : rest a b c 0 = a*coeff 2 0 0 + 2*b*coeff 3 0 0 + 6*c*coeff 4 0 0 := by
    simp [rest,z2,z3,z4]
    ring
  linarith

end C710.ReturnCertificate
