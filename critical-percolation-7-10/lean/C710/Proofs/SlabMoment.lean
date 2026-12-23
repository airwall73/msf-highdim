module

public import C710.Proofs.Slabs
public import C710.Proofs.UniformSup

@[expose] public section


/-! S13. From subcritical summability and the BK slab estimate to a
second moment without assuming a rate of exponential decay. -/
noncomputable section
namespace C710.HKS

open MeasureTheory Filter Topology Finset Lace Criterion Bootstrap
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p q r a : unitInterval} {T : Site d → ℝ}

/-- S13, lines 502–506. Choose a separating shell of mass less than 1/8. -/
theorem small_shell (h : Admissible S) (hb : Tails.ConnectionBK S p)
    (hs : Summable (tau S p)) :
    ∃ (s : ℝ) (A : Finset (Site d)), 0 < s ∧ (∑ y ∈ A, tau S p y) ≤ 1/8 ∧
      ∀ x, s ≤ ‖x‖ → tau S p x ≤ ∑ y ∈ A, tau S p y * tau S p (x-y) := by
  have hn (x) : 0 ≤ tau S p x := measureReal_nonneg
  obtain ⟨B,hB⟩ := (hs.hasSum.eventually (lt_mem_nhds
    (show (∑' x, tau S p x) - 1/8 < ∑' x, tau S p x by linarith))).exists
  obtain ⟨t,ht⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Site d)).mp
    B.finite_toSet.isBounded
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Site d)).mp h.finite.isBounded
  let s := max t 0 + 1
  have hst : t < s := by unfold s; linarith [le_max_left t 0]
  have hs₀ : 0 < s := by unfold s; positivity
  let A := (isCompact_closedBall (0 : Site d) (s+R)).finite_of_discrete.toFinset.filter
    (fun y => s ≤ ‖y‖ ∧ ‖y‖ < s+R)
  have ha (y) : y ∈ A ↔ s ≤ ‖y‖ ∧ ‖y‖ < s+R := by
    simp only [A,mem_filter,Set.Finite.mem_toFinset,Metric.mem_closedBall,dist_zero_right]
    exact ⟨And.right,fun hy => ⟨hy.2.le,hy⟩⟩
  refine ⟨s,A,hs₀,?_,?_⟩
  · have hd : Disjoint B A := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have hl : ‖x‖ ≤ t := by simpa [Metric.mem_closedBall] using ht hx
      exact hst.not_ge (((ha x).mp hy).1.trans hl)
    have hl := hs.sum_le_tsum (B ∪ A) (fun x _ => hn x)
    rw [sum_union hd] at hl
    change (∑' x, tau S p x) - 1/8 < ∑ x ∈ B, tau S p x at hB
    linarith
  intro x hx
  have hg : Tails.Height S (fun y => ‖y‖) R := Tails.radial_height fun y hy => by
    simpa [Metric.mem_closedBall] using hR hy
  have hu := Tails.slab h hb hg hs₀ hx
  apply (ENNReal.ofReal_le_ofReal_iff (sum_nonneg (fun y _ => mul_nonneg (hn y) (hn (x-y))))).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (hn y) (hn (x-y)))]
  refine hu.trans_eq ?_
  rw [tsum_eq_sum (s := A) (fun y hy => ite_eq_right (mt (ha y).mpr hy))]
  exact sum_congr rfl fun y hy => ite_eq_left ((ha y).mp hy)

def capped (M : ℝ) (T : Site d → ℝ) (x : Site d) := min M (bracket x ^ 2) * T x

/-- S13, lines 502–506. Move a capped square weight through the
finite shell. Large x costs a factor at most four. -/
theorem cap_split (hn : ∀ x, 0 ≤ T x) {s : ℝ} {A : Finset (Site d)}
    (ha : ∀ x, s ≤ ‖x‖ → T x ≤ ∑ y ∈ A, T y * T (x-y)) :
    ∃ C : ℝ, ∀ M ≥ 0, ∀ x, capped M T x ≤ C * T x +
      ∑ y ∈ A, 4 * T y * capped M T (x-y) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Site d)).mp A.finite_toSet.isBounded
  let b := max s (2*R)
  refine ⟨(1+b)^2,?_⟩
  intro M hM x
  by_cases hx : ‖x‖ ≤ b
  · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun y _ => mul_nonneg
      (mul_nonneg (by norm_num) (hn y)) (mul_nonneg (le_min hM (sq_nonneg _)) (hn _)))
    exact mul_le_mul_of_nonneg_right ((min_le_right ..).trans
      (pow_le_pow_left₀ (by unfold bracket; positivity)
        (show bracket x ≤ 1+b from add_le_add_right hx _) 2)) (hn x)
  apply le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (hn x))
  refine (mul_le_mul_of_nonneg_left (ha x ((le_max_left ..).trans (le_of_not_ge hx)))
    (le_min hM (sq_nonneg _))).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  have hy' : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hy
  have hu := norm_add_le (x-y) y
  rw [sub_add_cancel] at hu
  have hbr : bracket x ≤ 2 * bracket (x-y) := by
    unfold bracket
    linarith [show 2*R ≤ b from le_max_right ..]
  have hw : min M (bracket x ^ 2) ≤ 4 * min M (bracket (x-y) ^ 2) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    refine le_min ((min_le_left ..).trans (by linarith)) ((min_le_right ..).trans ?_)
    have hs := pow_le_pow_left₀ (show 0 ≤ bracket x by unfold bracket; positivity) hbr 2
    norm_num [mul_pow] at hs
    exact hs
  exact (mul_le_mul_of_nonneg_right hw (mul_nonneg (hn y) (hn (x-y)))).trans_eq
    (by unfold capped; ring)

end C710.HKS
