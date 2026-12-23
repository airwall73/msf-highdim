module

public import C710.Proofs.WalkData

@[expose] public section


/-! The separate high-derivative rate for the comparison walk. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}

/-- D12, lines 398–400. Finite support bounds every multiplier
derivative up to a fixed order, uniformly over the truncations. -/
theorem bounded_size {t : Finset (Site d)} (hf : ∀ x ∉ t, f x = 0) (i : Fin d) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ L k j, j ≤ m → size L i k j f ≤ B := by
  let D := fun j => ∑' x, ‖multiplier i j f x‖
  have hD (j) : 0 ≤ D j := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨1 + ∑ j ∈ range (m+1), D j, le_add_of_nonneg_right
    (sum_nonneg fun j _ => hD j),?_⟩
  intro L k j hj
  have hs : Summable (fun x => ‖multiplier i j f x‖) :=
    summable_of_ne_finset_zero (s := t) fun x hx => by simp [multiplier,hf x hx]
  calc
    size L i k j f ≤ ∑ x ∈ box d L, ‖multiplier i j f x‖ := by
      unfold size series
      refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
      rw [norm_mul,HY.unit_mode,mul_one]
    _ ≤ D j := hs.sum_le_tsum _ fun _ _ => norm_nonneg _
    _ ≤ _ := (single_le_sum (f := D) (fun n _ => hD n)
      (mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one)

/-- D12, lines 398–400. A nonempty product of high derivatives
in the reference quotient costs at most C r^(1−d) near zero.
The bound is uniform in L, including every box containing the support. -/
theorem reference_high {S : Set (Site d)} (h : Admissible S) (a c : ℝ) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L k, 0 < frequencyNorm k → frequencyNorm k ≤ 1 →
      ∀ {l : ℕ} (j : Fin l → ℕ), 1 ≤ l → (∀ t, 3 ≤ j t) → (∑ t, j t) ≤ d-2 →
      (frequencyNorm k ^ d)⁻¹ * (∏ t, factors (pointMass d a) (walkDen S c) L i k (j t))
        ≤ C * frequencyNorm k ^ (1-(d:ℝ)) := by
  obtain ⟨A,hA,ha⟩ := bounded_size (f := pointMass d a) (t := {0}) (by
    intro x hx; simp only [mem_singleton] at hx; simp [pointMass,hx]) i d
  obtain ⟨B,hB,hb⟩ := bounded_size (f := walkDen S c) (t := insert 0 h.finite.toFinset) (by
    intro x hx
    simp only [mem_insert,h.finite.mem_toFinset,not_or] at hx
    simp [walkDen,pointMass,hx.1,stepKernel,hx.2]) i d
  have hK : 1 ≤ A+B := by linarith
  refine ⟨(A+B)^d,by positivity,?_⟩
  intro L k hr hu l j hl hj hs
  have hl' : l ≤ d := by
    have hh : (∑ _t : Fin l, 1) ≤ ∑ t, j t :=
      sum_le_sum fun t _ => le_trans (by decide : 1 ≤ 3) (hj t)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hh
    omega
  have hprod : (∏ t, factors (pointMass d a) (walkDen S c) L i k (j t)) ≤
      ∏ _t : Fin l, frequencyNorm k * (A+B) := by
    refine prod_le_prod₀ (fun t _ => factors_nonneg _ _ _ _ _ _) (fun t _ => ?_)
    have hd : j t ≤ d := (single_le_sum (f := j) (fun _ _ => Nat.zero_le _)
      (mem_univ t)).trans (hs.trans (Nat.sub_le _ _))
    have hj' : (3:ℝ) ≤ j t := by exact_mod_cast hj t
    have hp := Real.rpow_le_rpow_of_exponent_ge hr hu (by linarith : (1:ℝ) ≤ (j t:ℝ)-2)
    rw [Real.rpow_one] at hp
    exact mul_le_mul hp (max_le ((ha L k _ hd).trans (by linarith))
      ((hb L k _ hd).trans (by linarith))) (by unfold size; positivity) hr.le
  rw [prod_const,card_univ,Fintype.card_fin,mul_pow] at hprod
  have hpow : frequencyNorm k ^ l ≤ frequencyNorm k := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hu (by exact_mod_cast hl : (1:ℝ) ≤ l)
  apply (mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul hpow
    (pow_le_pow_right₀ hK hl') (by positivity) hr.le)) (by positivity :
      0 ≤ (frequencyNorm k ^ d)⁻¹)).trans
  rw [Real.rpow_sub hr,Real.rpow_one,Real.rpow_natCast]
  exact le_of_eq (by ring)

end C710.Deconvolution.Endpt
