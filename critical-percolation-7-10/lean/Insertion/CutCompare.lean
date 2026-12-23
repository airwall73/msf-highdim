module

public import Insertion.CutOrders

@[expose] public section


/-! N29, lines 749 and 1577. Positive comparisons for the two direction-indexed coefficients. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

variable {p : unitInterval}

theorem psi_le (hp : p < pc nnSteps) (h : 0 < mu p) (n : ℕ) (i : Dir) (x : Point) :
    |((actual hp n).psi i).fn x| ≤ ((p:ℝ) / mu p) * |(actual hp n).xi.fn x| := by
  apply le_of_mul_le_mul_left _ h
  rw [abs_psi hp h,abs_xi hp,← mul_assoc,mul_div_cancel₀ _ h.ne']
  by_cases h' : n = 0 ∧ x = 0
  · obtain ⟨rfl,rfl⟩ := h'
    simp [exit_zero,at_zero,unitAt,K.delta,atom]
  have he : (unitAt n).fn x = 0 := by
    by_cases hn : n = 0
    · simp [unitAt,hn,K.delta,atom,show x ≠ 0 from fun hx => h' ⟨hn,hx⟩]
    simp [unitAt,hn,K.delta,atom]
  rw [he,mul_zero,sub_zero,sub_zero]
  exact Batch.exit_le _ _ _

theorem pi_le (hp : p < pc nnSteps) (n : ℕ) (i j : Dir) (x : Point) :
    |((actual hp n).pi i j).fn x| ≤ (p:ℝ) * |((actual hp n).directed i).fn x| := by
  rw [abs_pi,abs_directed]
  exact Batch.exit_le _ _ _

theorem compare {f g : ℕ → K} {a c : ℝ} (hc : 0 ≤ c) (h : Bound f a)
    (he : ∀ n x, |(g n).fn x| ≤ c * |(f n).fn x|) : Bound g (c*a) := by
  obtain ⟨u,hu,hf⟩ := h
  refine ⟨_,hu.scale hc,fun n => ?_⟩
  have ht := (g n).sum.abs.tsum_le_tsum (he n) ((f n).sum.abs.mul_left c)
  rw [tsum_mul_left] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (hf n) hc)

theorem from_masses (hp : p < pc nnSteps) (h : 0 < (p:ℝ)) (hu : (p:ℝ) ≤ 3/50)
    (hx : Bound (fun n => (actual hp n).xi) (3/100))
    (hi : ∀ i, Bound (fun n => (actual hp n).directed i) (3/500)) :
    Bounds p (actual hp) (3/500) := by
  have hm := mu_positive hp h
  refine ⟨⟨_,hx⟩,fun i => ⟨_,compare (div_nonneg h.le hm.le) hx
    (fun n => psi_le hp hm n i)⟩,hi,fun i j => compare h.le (hi i)
      (fun n => pi_le hp n i j),?_⟩
  have hp' : (p:ℝ) < 1 := by linarith
  have hm' : mu p ≤ (p:ℝ) := by
    rw [mu_formula]
    apply mul_le_of_le_one_right h.le
    rw [div_le_one (sub_pos.mpr hp')]
    have he := (raw_mass hp (true,0)).unique (zero_sum hp (true,0))
    rw [mu_formula] at he
    have he' := mul_left_cancel₀ h.ne' he
    rw [← div_le_one (sub_pos.mpr hp'),← he']
    exact sub_le_self _ measureReal_nonneg
  linarith

end Cut

end C710.NoBLE.Directed.Spatial
