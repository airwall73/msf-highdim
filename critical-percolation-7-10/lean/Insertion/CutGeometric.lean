module

public import Insertion.CutNorm
public import Insertion.CutPrices

@[expose] public section


/-! N29, lines 749, 1577–1584. Spatial geometric bounds before taking any Fourier transforms. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open K
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

/-- Common interval for the six parameter boxes, lines 576 and 758–769. -/
structure Range (p : unitInterval) : Prop where
  lo : 0 < (p:ℝ)
  hi : (p:ℝ) ≤ 3/50

theorem Range.mu_cap (h : Range p) (hp : p < pc nnSteps) : mu p ≤ 3/50 := by
  rw [← (zero_sum hp (true,0)).tsum_eq,(raw_mass hp (true,0)).tsum_eq]
  apply le_trans _ h.hi
  exact mul_le_of_le_one_right h.lo.le (sub_le_self _ measureReal_nonneg)

theorem inv_size (hp : p < pc nnSteps) {v : Family} {a : ℝ} (h : ∀ i, (v i).size ≤ a)
    (i : Dir) : (inverse p v i).size ≤ a/(1-mu p) := by
  obtain ⟨hl,hu⟩ := mu_range hp
  have hd : 0 < 1 - mu p^2 := by nlinarith
  rw [inverse,size_scale,abs_of_pos (inv_pos.mpr hd)]
  refine (mul_le_mul_of_nonneg_left (triangle_sub _ _) (inv_pos.mpr hd).le).trans ?_
  rw [size_push,size_scale,abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (h i) (mul_le_mul_of_nonneg_left (h (rev i)) hl)) (inv_pos.mpr hd).le).trans_eq ?_
  have hu' := sub_pos.mpr hu
  field_simp
  ring

theorem iter_size {b : Coefficients} (hp : p < pc nnSteps) {I : ℝ}
    (hi : ∀ i j, (b.pi i j).size ≤ (p:ℝ)*I) {v : Family} {a : ℝ}
    (h : ∀ i, (v i).size ≤ a) (n : ℕ) (i : Dir) :
    (((step p b)^[n] (inverse p v)) i).size ≤ a/(1-mu p)*ratio p I^n := by
  induction n generalizing i with
  | zero => rw [pow_zero,mul_one]; exact inv_size hp h i
  | succ n ih =>
    rw [Function.iterate_succ_apply',step]
    have he (k) : (K.scale (-1) (tensor (b.pi k) ((step p b)^[n] (inverse p v)))).size ≤
        20*((p:ℝ)*I)*(a/(1-mu p)*ratio p I^n) := by
      rw [size_scale,abs_neg,abs_one,one_mul]
      exact size_tensor (hi k) ih
    apply (inv_size hp he i).trans_eq
    unfold ratio
    rw [pow_succ]
    ring

theorem MassTests.xi {j : Fin 6} (t : MassTests hp j) :
    Bound (fun n => (actual hp n).xi) (3/100) :=
  bind (Finite.root_price j) (a:=11/400) (by norm_num) t.rootLow t.rootHigh

theorem MassTests.lead_bound (t : MassTests hp j)
    (h : Bounds p (actual hp) (3/500)) (hr : Range p) (i : Dir) :
    (lead p h.full i).size ≤ 31/500 := by
  have hm := mu_positive hp hr.lo
  have hb : Bound (fun n => (actual hp n).psi i) ((p:ℝ)/mu p*(3/100)) :=
    compare (div_nonneg hr.lo.le hm.le) t.xi (fun n => psi_le hp hm n i)
  have hs : (h.full.psi i).size ≤ _ := size_summed hb (h.psi i).choose_spec.joint
  rw [lead,size_scale,abs_of_pos hm]
  apply (mul_le_mul_of_nonneg_left ((triangle _ _).trans (add_le_add le_rfl hs)) hm.le).trans
  rw [size_delta,abs_one,mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ hm.ne']
  linarith [hr.hi,hr.mu_cap hp]

theorem MassTests.output_bound (t : MassTests hp j)
    (h : Bounds p (actual hp) (3/500)) (hr : Range p)
    {v : Family} {a : ℝ} (hv : ∀ i, (v i).size ≤ a) (n : ℕ) :
    (output p h.full n v).size ≤ 4/3 * a * (1/125:ℝ)^n := by
  have ha := (positive _).trans (hv (true,0))
  have hi (i j) : (h.full.pi i j).size ≤ (p:ℝ)*(3/500) :=
    size_summed (h.pi i j) (h.pi i j).joint
  apply (size_tensor (t.lead_bound h hr) (iter_size hp hi hv n)).trans
  rw [← mul_assoc]
  have hm := sub_pos.mpr (mu_range hp).2
  have hm' := hr.mu_cap hp
  have hq : ratio p (3/500) ≤ 1/125 := by
    rw [ratio,div_le_iff₀ hm]
    linarith [hr.hi]
  have hlo := (h.diagrams.price hp).1
  apply mul_le_mul _ (pow_le_pow_left₀ hlo hq n) (pow_nonneg hlo _) (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ hm]
  nlinarith [mul_le_mul_of_nonneg_right hm' ha]

end Cut

end C710.NoBLE.Directed.Spatial
