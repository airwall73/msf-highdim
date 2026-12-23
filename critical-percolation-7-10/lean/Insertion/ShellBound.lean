module

public import Insertion.Balance
public import Insertion.ShellSound

@[expose] public section


/-! Q07, lines 1611–1638. Apply each price at every Boolean vertex
of the designated support size, and divide by the multiplicity.
Nonnegativity avoids any residual assumption at infinite time. -/
noncomputable section
namespace C710.Shell.Sheet
open ReturnCertificate Finset Orbit Triangle WalkBridge Filter Topology
open scoped ENNReal

variable {d : Sheet} {N m k l b : ℕ} {x : Point}

theorem debit (h : d.test N m k l b = true) (hx : l1 x = k) (n : ℕ) (hn : 1 ≤ n) :
    (d.D:ℝ) * Nat.choose 10 k * (fee N m k l n * P n x) ≤
      bill (d.U N) n - bill (d.U N) (n+1) := by
  have ha (s : Face) := mul_le_mul_of_nonneg_left (step h hn (card_bound s)) (prob_pos n s)
  have hs := sum_le_sum (s := univ) fun s _ => ha s
  simp only [mul_add (prob n _),sum_add_distrib,mul_ite,mul_zero,← sum_filter,← forward,
    ← mul_assoc] at hs
  let A := powersetCard k (univ : Face)
  have he : univ.filter (fun s : Face => s.card = k) = A := by ext; simp [A]
  rw [he] at hs
  have hb : (∑ _s ∈ A, P n x * d.D * fee N m k l n) ≤
      ∑ s ∈ A, prob n s * d.D * fee N m k l n := by
    refine sum_le_sum fun s hmem => ?_
    have hv := maximum x s ((mem_powersetCard.mp hmem).2.trans hx.symm) n
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))
      (fee_pos _ _ _ _ _)
  rw [sum_const,nsmul_eq_mul,show A.card = Nat.choose 10 k by simp [A,Axis]] at hb
  unfold bill at *
  simp only [← mul_add] at hs
  linarith

theorem charge_zero (h : d.test N m k l b = true) (hx : l1 x = k)
    (h0 : k = 0 → m = 1 ∧ l = 6) : fee N m k l 0 * P 0 x = 0 := by
  by_cases hz : x = 0
  · subst x
    have hk : k = 0 := by simpa [l1] using hx.symm
    obtain ⟨rfl,rfl⟩ := h0 hk
    have hn : 0 < N := lt_trans Nat.zero_lt_one (info h).1
    simp [fee,charge,hn]
  simp [P,hz]

theorem partial_price (h : d.test N m k l b = true) (hx : l1 x = k) (hk : k ≤ 10)
    (h0 : k = 0 → m = 1 ∧ l = 6) (t : ℕ) :
    ∑ n ∈ range t, fee N m k l n * P n x ≤ 6*(b:ℝ)/10^12 := by
  have hD : (0:ℝ) < d.D := by exact_mod_cast (info h).2.1
  have hC : (0:ℝ) < Nat.choose 10 k := by exact_mod_cast Nat.choose_pos hk
  have hu : (d.early 1 1:ℝ)*10^12 ≤ 6*d.D*(Nat.choose 10 k:ℝ)*b := by
    exact_mod_cast (info h).2.2
  cases t with
  | zero => simp; positivity
  | succ t =>
    rw [sum_range_succ',charge_zero h hx h0,add_zero]
    apply le_of_mul_le_mul_left _ (mul_pos hD hC)
    rw [mul_sum]
    have hsum := sum_le_sum (s := range t) fun i _ => debit h hx (i+1) (by omega)
    rw [sum_range_sub' (fun i => bill (d.U N) (i+1)),zero_add,start_bill,
      prefix_eq h (le_of_lt (info h).1) (by decide : 1 ≤ 11)] at hsum
    have hb : 0 ≤ bill (d.U N) (t+1) :=
      sum_nonneg fun s _ => mul_nonneg (mul_nonneg (prob_pos _ _) (by positivity))
        (nonneg h _ (card_bound s))
    exact hsum.trans ((sub_le_self _ hb).trans (by linarith))

theorem verify (h : d.test N m k l b = true) (hx : l1 x = k) (hk : k ≤ 10)
    (h0 : k = 0 → m = 1 ∧ l = 6) {F : ℕ → Point → ℝ} {a : ℝ}
    (hser : ENNReal.ofReal a = series F x) (hf : ∀ n, 0 ≤ F n x)
    (hp : ∀ n, 6 * F n x ≤ fee N m k l n * P n x) :
    a ≤ (b:ℝ)/10^12 := by
  have hr (t) : ∑ n ∈ range t, F n x ≤ (b:ℝ)/10^12 := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 6)
    rw [mul_sum]
    exact (sum_le_sum (fun n _ => hp n)).trans
      ((partial_price h hx hk h0 t).trans_eq (by ring))
  have hs := summable_of_sum_range_le hf hr
  have ht := le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hr)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (b:ℝ)/10^12)).mp
  rw [hser,series,← ENNReal.ofReal_tsum_of_nonneg hf hs]
  exact ENNReal.ofReal_le_ofReal ht

end C710.Shell.Sheet
