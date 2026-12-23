module

public import C710.Proofs.Weights

@[expose] public section


/-! Passing the two uniform lace estimates to a single critical kernel. -/

noncomputable section
namespace C710.Lace

open Finset Filter Topology

variable {d : ℕ} {f T : Site d → ℝ} {u : ℕ → Site d → ℝ} {C b q : ℝ}

/-- K01, line 309. A weighted bound tested on every finite subset.
This formulation keeps the size of the bound and excludes divergent sums. -/
def Bound (f : Site d → ℝ) (b q C : ℝ) : Prop :=
  ∀ s : Finset (Site d), ∑ x ∈ s, (bracket x ^ b * |f x|) ^ q ≤ C

/-- LADDER, lines 168–172 and 275–277. The two uniform subcritical
bounds are outstanding. The second constant may depend on the envelope. -/
structure Uniform (T : Site d → ℝ) (u : ℕ → Site d → ℝ) : Prop where
  absolute : ∃ C, ∀ n, Bound (u n) (9/4) 1 C
  weighted : ∀ a, Decay T a → ∃ C, ∀ n, Bound (u n) (a+1/2) (5/3) C

/-- K01, line 309. Convergence in ℓ¹, including finiteness on both sides. -/
structure Converges (u : ℕ → Site d → ℝ) (f : Site d → ℝ) : Prop where
  source : ∀ n, Summable (u n)
  target : Summable f
  point : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))
  norm : Tendsto (fun n => ∑' x, |u n x - f x|) atTop (𝓝 0)

/-- K01, line 309. Nonnegative partial sums bounded above give the full moment. -/
theorem Bound.moment (h : Bound f b q C) : Moment f b q :=
  summable_of_sum_le (fun _ => Real.rpow_nonneg
    (mul_nonneg (weight_nonneg _ _) (abs_nonneg _)) _) h

/-- K01, line 309. Fatou transfer by taking limits on finite subsets. -/
theorem fatou (hq : 0 ≤ q) (hu : ∀ n, Bound (u n) b q C)
    (hp : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Bound f b q C := by
  intro s
  have ht := tendsto_finsetSum (f := fun x n => (bracket x ^ b * |u n x|) ^ q)
    (a := fun x => (bracket x ^ b * |f x|) ^ q) s (fun x _ =>
      ((hp x).abs.const_mul _).rpow_const (Or.inr hq))
  exact le_of_tendsto ht (Eventually.of_forall fun n => hu n s)

/-- K01, line 309. The 9/4 weight dominates both one and the spatial radius. -/
theorem radius_weight (x : Site d) : bracket x ≤ bracket x ^ (9/4 : ℝ) := by
  have h : 1 ≤ bracket x := le_add_of_nonneg_right (norm_nonneg _)
  simpa using Real.rpow_le_rpow_of_exponent_le h (show (1 : ℝ) ≤ 9/4 by norm_num)

/-- K01, line 309. On every finite set outside radius R, the unweighted
mass is bounded by C/R for positive R. -/
theorem tail (h : Bound f (9/4) 1 C) (s : Finset (Site d)) (R : ℝ)
    (hs : ∀ x ∈ s, R ≤ bracket x) : R * ∑ x ∈ s, |f x| ≤ C := by
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (h s)
  intro x hx
  rw [Real.rpow_one]
  exact mul_le_mul_of_nonneg_right ((hs x hx).trans (radius_weight _)) (abs_nonneg _)

/-- K01, line 309. In particular all unweighted absolute sums converge. -/
theorem summable (h : Bound f (9/4) 1 C) : Summable f := by
  apply Summable.of_abs
  refine summable_of_sum_le (c := C) (fun x => abs_nonneg _) fun s => ?_
  simpa using tail h s 1 (fun x _ => le_add_of_nonneg_right (norm_nonneg _))

/-- K01, line 309. Countability of the lattice gives a subsequence
converging at every site by compactness of the product of intervals. -/
theorem extract (h : ∀ n, Bound (u n) (9/4) 1 C) :
    ∃ f : Site d → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ x, Tendsto (fun n => u (φ n) x) atTop (𝓝 (f x)) := by
  have hc : IsCompact {v : Site d → ℝ | ∀ x, v x ∈ Set.Icc (-C) C} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hm (n) : u n ∈ {v : Site d → ℝ | ∀ x, v x ∈ Set.Icc (-C) C} := by
    intro x
    apply abs_le.mp
    simpa using tail (h n) {x} 1 (fun y _ => le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨f, _, φ, hφ, ht⟩ := hc.tendsto_subseq hm
  exact ⟨f, φ, hφ, tendsto_pi_nhds.mp ht⟩

/-- K01, line 309. Bound the distance by its sum on the finite core
and the two uniform tails. -/
theorem core_bound (hu : Bound f (9/4) 1 C) {g : Site d → ℝ}
    (hg : Bound g (9/4) 1 C) (R : ℝ) (hr : 0 < R) (s : Finset (Site d))
    (hs : ∀ x ∉ s, R ≤ bracket x) :
    (∑' x, |f x - g x|) ≤ (∑ x ∈ s, |f x - g x|) + 2*C/R := by
  apply ((summable hu).sub (summable hg)).abs.tsum_le_of_sum_le
  intro t
  rw [← sum_inter_add_sum_sdiff t s]
  apply add_le_add (sum_le_sum_of_subset_of_nonneg (inter_subset_right)
    fun _ _ _ => abs_nonneg _)
  apply (le_div_iff₀ hr).mpr
  have hb : ∀ x ∈ t \ s, R ≤ bracket x := fun x hx => hs x (mem_sdiff.mp hx).2
  have he := sum_le_sum (s := t \ s) (fun x _ => abs_sub (f x) (g x))
  rw [sum_add_distrib] at he
  linarith [tail hu _ R hb, tail hg _ R hb, mul_le_mul_of_nonneg_left he hr.le]

/-- K01, line 309. Pointwise convergence and uniform tightness imply
convergence of the full ℓ¹ distance to zero. -/
theorem converge (h : ∀ n, Bound (u n) (9/4) 1 C)
    (hp : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : Converges u f := by
  classical
  have hlim := fatou (by norm_num) h hp
  refine ⟨fun n => summable (h n), summable hlim, hp, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R := (4 * |C| + 1) / ε
  have hr : 0 < R := by unfold R; positivity
  have ht : 2*C/R < ε/2 := by
    rw [div_lt_iff₀ hr]
    have he : ε * R = 4 * |C| + 1 := by unfold R; field_simp
    linarith [le_abs_self C]
  let B := (isCompact_closedBall (0 : Site d) R).finite_of_discrete
  have hb (x) (hx : x ∉ B.toFinset) : R ≤ bracket x := by
    have hx' : x ∉ Metric.closedBall (0 : Site d) R := fun he => hx (B.mem_toFinset.mpr he)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx'
    unfold bracket
    linarith
  have hc : Tendsto (fun n => ∑ x ∈ B.toFinset, |u n x - f x|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (f := fun x n => |u n x - f x|)
      (a := fun _ => (0 : ℝ)) B.toFinset
      (fun x _ => by simpa using ((hp x).sub_const (f x)).abs)
  filter_upwards [hc.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)]
  exact (core_bound (h n) hlim R hr _ hb).trans_lt (by linarith)

/-- ABSM, lines 170, 277 and 309. Finite absolute moment for this limit. -/
theorem absolute_limit (h : Uniform T u) (hc : Converges u f) : Moment f (9/4) 1 := by
  obtain ⟨_, ha⟩ := h.absolute
  exact (fatou (by norm_num) ha hc.point).moment

/-- PM, lines 171–172, 277 and 309. Every applicable new envelope
upgrades the very same kernel without a new subsequence. -/
theorem weighted_limit (h : Uniform T u) (hc : Converges u f) {a : ℝ} (ha : Decay T a) :
    weightedLp f (a+1/2) := by
  obtain ⟨_, hb⟩ := h.weighted a ha
  exact moment_lp.mp (fatou (by norm_num) hb hc.point).moment

/-- K01, line 309. Select the critical kernel and retain both bounds. -/
theorem compactness (h : Uniform T u) :
    ∃ f : Site d → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Converges (u ∘ φ) f ∧
      Moment f (9/4) 1 ∧ ∀ a, Decay T a → weightedLp f (a+1/2) := by
  obtain ⟨C, ha⟩ := h.absolute
  obtain ⟨f, φ, hφ, hp⟩ := extract ha
  have hc : Converges (u ∘ φ) f := converge (fun n => ha (φ n)) hp
  have hh : Uniform T (u ∘ φ) := by
    refine ⟨⟨C, fun n => ha (φ n)⟩, fun a hd => ?_⟩
    obtain ⟨A, hw⟩ := h.weighted a hd
    exact ⟨A, fun n => hw (φ n)⟩
  exact ⟨f, φ, hφ, hc, absolute_limit hh hc, fun _ hd => weighted_limit hh hc hd⟩

end C710.Lace
