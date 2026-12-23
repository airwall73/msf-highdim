module

public import Insertion.Fibres

@[expose] public section


/-! A05, lines 867–871 and 879–882. A spectral gap off the inner box. -/
noncomputable section
namespace C710.BallCount

open Symbol Geometry Numeric Finset

variable {d R : ℕ} {a : ℝ}

theorem pair_cos (t u : ℝ) (hu : |u| ≤ Real.pi) :
    2*(1-Real.cos (u/2)) ≤ (1-Real.cos t) + (1-Real.cos (t+u)) := by
  have hn : 0 ≤ Real.cos (u/2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(abs_le.mp hu).1])
      (by linarith [(abs_le.mp hu).2])
  have he := Real.cos_add_cos t (t+u)
  rw [show (t-(t+u))/2 = -(u/2) by ring,Real.cos_neg] at he
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr (Real.cos_le_one ((t+(t+u))/2))) hn]

theorem pair_cost (i : Fin (d+1)) {k : Frequency (d+1)} (hk : k ∈ torusBox (d+1))
    (y : Site d) (j : ℕ) :
    2 * (1 - Real.cos (k i/2)) ≤
      ∑ b ∈ range 2, (1-Real.cos (phase k (endpoint R i ⟨y,j,b⟩))) := by
  have he : phase k (endpoint R i ⟨y,j,1⟩) = phase k (endpoint R i ⟨y,j,0⟩) + k i := by
    unfold phase
    rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove (fun t =>
      k t * ((endpoint R i ⟨y,j,0⟩ t : ℤ) : ℝ)) i]
    simp only [endpoint,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    push_cast
    ring
  rw [sum_range_succ, sum_range_one, he]
  exact pair_cos _ _ (abs_le.mpr ⟨hk.1 i,hk.2 i⟩)

theorem loss_sum (hr : 0 < R) (i : Fin (d+1))
    {k : Frequency (d+1)} (hk : k ∈ torusBox (d+1)) :
    (pairs d R : ℝ) * (2 * (1-Real.cos (k i/2))) ≤
      ∑ x ∈ (ball_admissible (d+1) R hr).finite.toFinset, (1 - Real.cos (phase k x)) := by
  let L := fun x => 1 - Real.cos (phase k x)
  have hsub : (cells d R).image (endpoint R i) ⊆
      (ball_admissible (d+1) R hr).finite.toFinset := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (Set.Finite.mem_toFinset _).mpr (cell_mem i hz)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := L) hsub
    fun x _ _ => sub_nonneg.mpr (Real.cos_le_one _))
  rw [sum_image (endpoints_unique i),cells,sum_sigma,← pair_count d R hr,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [sum_product, ← nsmul_eq_mul, ← card_range (quota R (l1 y)), ← sum_const,card_range]
  exact sum_le_sum fun j _ => pair_cost i hk y j

/-- The explicit gap g in lines 867–871. -/
def gap (d R : ℕ) (a : ℝ) :=
  2/(degree (ballSteps (d+1) R) : ℝ) * (1-Real.cos (a/(2*R))) * pairs d R

theorem outer_gap (hr : 0 < R) (ha : 0 < a) {k : Frequency (d+1)}
    (hk : k ∈ torusBox (d+1)) (hout : a/R < ‖k‖) :
    gap d R a ≤ 1-stepSymbol (ballSteps (d+1) R) k := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast hr
  obtain ⟨i,hi⟩ : ∃ i, a/R < |k i| := by
    by_contra! hh
    exact hout.not_ge ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ a/R)).mpr
      fun j => by simpa only [Real.norm_eq_abs] using hh j)
  have hu : |k i| ≤ Real.pi := abs_le.mpr ⟨hk.1 i,hk.2 i⟩
  have hc : Real.cos (k i/2) ≤ Real.cos (a/(2*R)) := by
    rw [← Real.cos_abs (k i/2),abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    rw [show a/(2*R) = a/R/2 by ring]
    linarith
  have h := loss_sum hr i hk
  have hf := (ball_admissible (d+1) R hr).finite
  have hm := card_pos hf (show (ballSteps (d+1) R).Nonempty from ⟨Pi.single 0 1, by
    simpa [ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs] using (show 1 ≤ R from hr)⟩)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hf] at h
  have hc' := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (pairs d R))
  rw [gap,step_eq hf]
  field_simp
  unfold degree at *
  linarith only [h,hc']

end C710.BallCount
