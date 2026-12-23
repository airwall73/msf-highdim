module

public import C710.Proofs.ExponentialDecay
public import C710.Proofs.ParameterContinuity
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section


/-! Polynomially weighted continuity in the counting norm. -/
noncomputable section
namespace C710.Bootstrap

open MeasureTheory Filter Topology Finset
open scoped ENNReal

open Percolation.LatticeModels

variable {p a : unitInterval} {d : ℕ}

theorem radius_cost (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => (2*(n:ℝ)+1)^10 * ((1+(n:ℝ))^k * Real.exp (-c * n))) := by
  have hh := (Real.summable_pow_mul_exp_neg_nat_mul (10+k) hc).comp_injective
    (show Function.Injective Nat.succ from Nat.succ_injective)
  refine (hh.mul_left ((2:ℝ)^10 * Real.exp c)).of_nonneg_of_le (fun _ => by positivity) ?_
  intro n
  simp only [Function.comp_apply,Nat.cast_succ]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith : 2*(n:ℝ)+1 ≤ 2*(n+1:ℝ)) 10) (by positivity :
      0 ≤ (1+(n:ℝ))^k * Real.exp (-c*n))).trans
  rw [show -c*(n:ℝ) = c + -c*(n+1:ℝ) by ring,Real.exp_add,mul_pow,pow_add,add_comm (1:ℝ)]
  exact le_of_eq (by ring)

/-- E01, line 543. Summability with every polynomial weight.
The finite fibre at radius n is bounded by the entire box of that radius. -/
theorem weighted_sum (hp : p < pc nnSteps) (k : ℕ) :
    Summable (fun x => bracket x ^ k * tau nnSteps p x) := by
  obtain ⟨c,hc,he⟩ := exponential hp
  let g := fun n : ℕ => (2*(n:ℝ)+1)^10 * ((1+(n:ℝ))^k * Real.exp (-c * n))
  have hg : Summable g := radius_cost k hc
  apply summable_of_sum_le (c := ∑' n, g n) (fun x =>
    mul_nonneg (pow_nonneg (by unfold bracket; positivity) _) measureReal_nonneg)
  intro s
  have hh : ∀ x ∈ s, radius x ∈ s.image radius := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hh]
  refine (sum_le_sum ?_).trans (hg.sum_le_tsum (s.image radius) (fun _ _ => by unfold g; positivity))
  intro n _
  let t := s.filter (fun x => radius x = n)
  have ht : t ⊆ box 10 n := by
    intro x hx
    rw [← (mem_filter.mp hx).2]
    exact in_box x
  have hb : (t.card:ℝ) ≤ (2*(n:ℝ)+1)^10 := by
    exact_mod_cast (card_le_card ht).trans_eq (card_box 10 n)
  calc
    _ ≤ ∑ _x ∈ t, (1+(n:ℝ))^k * Real.exp (-c * n) := by
      refine sum_le_sum fun x hx => ?_
      have hn : (n:ℝ) = ‖x‖ := by rw [← (mem_filter.mp hx).2,radius_eq]
      rw [hn,bracket]
      exact mul_le_mul_of_nonneg_left (he p le_rfl x) (by positivity)
    _ ≤ g n := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hb (by positivity)

/-- E01, line 543. A summable majorant and coordinate continuity
imply continuity in the counting ℓ¹ norm on the same interval. -/
theorem distance_continuous {f : unitInterval → Site d → ℝ} {g : Site d → ℝ}
    (hs : Summable g) (hh : ∀ q ∈ Set.Icc a p, ∀ x, |f q x| ≤ g x)
    (hf : ∀ x, ContinuousOn (fun q => f q x) (Set.Icc a p)) {r} (hr : r ∈ Set.Icc a p) :
    ContinuousOn (fun q => ∑' x, |f q x - f r x|) (Set.Icc a p) := by
  apply continuousOn_tsum (u := fun x => g x + g x) _ (hs.add hs)
  · intro x q hq
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hh q hq x) (hh r hr x))
  exact fun x => ((hf x).sub continuousOn_const).abs

/-- E01, line 543. On any closed subcritical interval, τ varies
continuously in every polynomially weighted counting ℓ¹ norm. -/
theorem weighted_continuity (hp : p < pc nnSteps) (k : ℕ) {r : unitInterval}
    (hr : r ∈ Set.Icc a p) :
    Tendsto (fun q => ∑' x, bracket x ^ k * |tau nnSteps q x - tau nnSteps r x|)
      (𝓝[Set.Icc a p] r) (𝓝 0) := by
  have h : Admissible nnSteps := Geometry.ball_admissible 10 1 (by decide)
  have hn (x : Site 10) : 0 ≤ bracket x ^ k := by unfold bracket; positivity
  have hh := distance_continuous (f := fun q x => bracket x ^ k * tau nnSteps q x)
    (weighted_sum hp k) (fun q hq x => by
      have ht : 0 ≤ tau nnSteps q x := measureReal_nonneg
      rw [abs_of_nonneg (mul_nonneg (hn x) ht)]
      exact mul_le_mul_of_nonneg_left (Coupling.tau_mono nnSteps hq.2 x) (hn x))
    (fun x q hq => continuousWithinAt_const.mul
      (tau_continuous h (hq.2.trans_lt hp) x).continuousWithinAt) hr
  simpa only [← mul_sub,abs_mul,abs_of_nonneg (hn _),sub_self,abs_zero,mul_zero,tsum_zero]
    using (hh r hr).tendsto

end C710.Bootstrap
