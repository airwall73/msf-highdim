module

public import C710.Proofs.CriticalTransform
public import C710.Proofs.GeneratingWalk

@[expose] public section


/-! Selecting the subcritical sequence inside the interval of Proposition 1.2. -/

noncomputable section
namespace C710.Criterion

open Lace Filter Topology Percolation
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {a : unitInterval} {C : ℝ} {ρ : ℝ≥0∞}

/-- G15, lines 102 and 504. A coarse strictly positive threshold valid
without first deriving a lower bound on the degree. -/
theorem pc_pos (h : Admissible S) : 0 < (pc S : ℝ) := by
  let m : ℝ := degree S
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine lt_of_lt_of_le (show 0 < 1/(m+1) by positivity) ?_
  simp only [pc, criticalProb]
  refine le_csInf ⟨1, Or.inr rfl⟩ ?_
  rintro r (⟨hr, ht⟩ | h₁)
  · by_contra! hl
    let p : unitInterval := ⟨r,hr⟩
    have hh : ((degree S - 1 : ℕ) : ℝ) * (p : ℝ) < 1 := by
      rw [mul_comm]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (show ((degree S - 1 : ℕ) : ℝ) ≤ m+1 from
          (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (le_add_of_nonneg_right zero_le_one)) hr.1)
        ((lt_div_iff₀ (by positivity : 0 < m+1)).mp hl)
    have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg (Nat.cast_nonneg _) p.property.1) hh).const_mul ((degree S : ℝ) * (p : ℝ))
    rw [mul_zero] at hu
    exact ht.not_ge (ge_of_tendsto hu (Eventually.of_forall (PathCount.theta_bound h p)))
  · rw [Set.mem_singleton_iff] at h₁
    rw [h₁, div_le_iff₀ (by positivity)]
    linarith

/-- IF and IB, lines 114–120. Both estimates on one open interval of
actual bond probabilities, with the exact constants from the criterion. -/
structure Window (S : Set (Site d)) (a : unitInterval) (C : ℝ) (ρ : ℝ≥0∞) : Prop where
  below : a < pc S
  positive : 0 < C
  rate : ρ < 1
  bounds : ∀ q : unitInterval, a < q → q < pc S → fourierBound S q C ∧ blockBound S q ρ

/-- IF and IB, lines 114–120. Restrict a left neighborhood in z to
one in p. The original lower endpoint can be negative. -/
theorem window_of_z (hd : 7 ≤ d) (h : Admissible S) {z₀ : ℝ} (hz : z₀ < zc S)
    (hC : 0 < C) (hr : ρ < 1)
    (hb : ∀ q : unitInterval, z₀ < z S q → z S q < zc S →
      fourierBound S q C ∧ blockBound S q ρ) : ∃ a, Window S a C ρ := by
  have hm := Symbol.card_pos h.finite (steps_exist (by omega) h)
  have ht : max 0 z₀ / degree S < (pc S : ℝ) := by
    rw [div_lt_iff₀ hm, mul_comm]
    exact max_lt (mul_pos hm (pc_pos h)) hz
  let a : unitInterval := ⟨_,div_nonneg (le_max_left 0 z₀) hm.le, ht.le.trans (pc S).property.2⟩
  refine ⟨a,ht,hC,hr,fun q hq hq' => hb q ?_ (mul_lt_mul_of_pos_left hq' hm)⟩
  rw [z, mul_comm]
  exact (le_max_right _ _).trans_lt ((div_lt_iff₀ hm).mp hq)

/-- LAB, line 312. The sharpness consequence required here is divergence
of susceptibility along an increasing subcritical sequence. -/
def Divergence (S : Set (Site d)) : Prop :=
  ∀ p : ℕ → unitInterval, StrictMono p → (∀ n, p n < pc S) →
    Tendsto p atTop (𝓝 (pc S)) → Tendsto (fun n => ∑' x, tau S (p n) x) atTop atTop

/-- LAB and T04, lines 309–312. Choose the sequence in the common
window. Only susceptibility divergence comes from sharpness. -/
theorem approach_window (hd : 7 ≤ d) (h : Admissible S) (hw : Window S a C ρ)
    (hdv : Divergence S) : ∃ p : ℕ → unitInterval, Approach S p ∧
      ∀ n, a < p n ∧ p n < pc S := by
  have hm := Symbol.card_pos h.finite (steps_exist (by omega) h)
  obtain ⟨p,hp,hb,ht⟩ := exists_seq_strictMono_tendsto' hw.below
  exact ⟨p, ⟨fun n => mul_lt_mul_of_pos_left (hb n).2 hm,
    fun _ _ hij => mul_lt_mul_of_pos_left (hp hij) hm,
    (tendsto_subtype_rng.mp ht).const_mul _, hdv p hp (fun n => (hb n).2) ht⟩, hb⟩

end C710.Criterion
