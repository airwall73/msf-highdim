module

public import Insertion.AngularBudget

@[expose] public section


/-! S12 and S14, lines 450–456 and 491–506. Exact geometric
accumulation of positive-order angular prices, without using
any order-by-order mass estimates from HKS. -/
noncomputable section
namespace C710.HKS
open Exhaustion Finset Criterion Bootstrap
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}
  {a : ℕ → Site d → ℝ} {N : ℕ} {V : Finset (Site d)}

def AngularRow (S : Set (Site d)) (V : Finset (Site d)) (u : Site d → ℝ) (v : ℝ) :=
  ∀ k ∈ torusBox d, ∑ x ∈ V, u x * weight k x ≤ v*(1-stepSymbol S k)

/-- At order one only the angular test remains, lines 450–456,
491–506 and HKS (5.32), (5.36)–(5.53). -/
theorem first_of_angular (h : Admissible S) (hs : Stage S p) (ha : FiniteOrders h.finite p V a)
    (hw : AngularRow S V (a 1) Cost.first) : BoxRow S V (a 1) (Cost.C^2*Cost.r) Cost.first :=
  ⟨Ordinary.one_mass h hs ha,hw⟩

theorem geometric {f : ℕ → ℝ} {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : ∀ i < N, f i ≤ b*(1/500)^i * t) :
    ∑ i ∈ range N, f i ≤ b*(500/499)*t := by
  have hg := ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/500)
    (by norm_num)).mul_left b).mul_right t
  refine (sum_le_sum fun i hi => h i (mem_range.mp hi)).trans
    ((hg.summable.sum_le_tsum (range N) (fun i _ => by positivity)).trans_eq ?_)
  rw [hg.tsum_eq]
  norm_num

theorem charges_of_angular (h : Admissible S) (hn : S.Nonempty)
    (one : AngularRow S V (a 1) Cost.first)
    (ev : ∀ n < N, AngularRow S V (a (2*(n+1))) (Cost.evenCost n))
    (od : ∀ n < N, AngularRow S V (a (2*(n+1)+1)) (Cost.oddCost n)) :
    Charges S V a N := by
  have ht (k) := sub_nonneg.mpr (abs_le.mp (C710.Symbol.step_abs_le h.finite hn k)).2
  constructor
  · intro k hk
    rcases N with _|n
    · simpa [charge] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 678/10000) (ht k))
    unfold charge
    rw [sum_range_succ']
    apply (add_le_add (geometric (b := 1256/10^6) (by norm_num) (ht k) ?_) (one k hk)).trans
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [Cost.substitution.2.2.2.2.2.1]) (ht k)
    intro i hi
    exact (od i (by omega) k hk).trans (mul_le_mul_of_nonneg_right
      (Cost.tail_prices i).2.2.2 (ht k))
  intro k hk
  unfold charge
  refine (geometric (b := 75820/10^6) (by norm_num) (ht k) ?_).trans ?_
  · intro i hi
    exact (ev i hi k hk).trans (mul_le_mul_of_nonneg_right (Cost.tail_prices i).2.2.1 (ht k))
  exact mul_le_mul_of_nonneg_right (by norm_num) (ht k)

theorem BoxTests.cosine (h : Admissible S) (hn : S.Nonempty) (ht : BoxTests S) :
    CosineBoxes S := by
  intro hf hc p hp hpc hi N
  obtain ⟨a,ha,hb⟩ := ht hf hc p hp hpc hi N
  exact ⟨a,ha,charges_of_angular h hn hb.one.loss (fun i hi => (hb.even i hi).loss)
    (fun i hi => (hb.odd i hi).loss)⟩

theorem all_cosine
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (pos : Main.AllSpread CosineBoxes) :
    Main.AllSpread LowTests ∧ Main.AllSpread Joint := by
  obtain ⟨c7,c8,c9,cc⟩ := BallCount.Grid.common
  obtain ⟨p7,p8,p9,pc⟩ := pos
  have ball (d R : ℕ) (hd : 7 ≤ d) (hr : 0 < R) (hc : Common (ballSteps d R))
      (hp : CosineBoxes (ballSteps d R)) : LowTests (ballSteps d R) ∧ Joint (ballSteps d R) := by
    have h := Geometry.ball_admissible d R hr
    refine hp.tests hd h ?_ (lit d _ hd h) hc
    intro i
    simpa [ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs] using (show 1 ≤ R from hr)
  have cube (d : ℕ) (hd : 7 ≤ d) : LowTests (cubeSteps d) ∧ Joint (cubeSteps d) := by
    have h := Geometry.cube_admissible d
    refine (pc d hd).tests hd h ?_ (lit d _ hd h) (cc d hd)
    intro i
    refine ⟨?_,fun j => ?_⟩
    · exact fun he => by simpa using congrFun he i
    · by_cases hj : j = i <;> simp [hj]
  have h7 := ball 7 4 (by decide) (by decide) c7 p7
  have h8 := ball 8 3 (by decide) (by decide) c8 p8
  have h9 := ball 9 3 (by decide) (by decide) c9 p9
  exact ⟨⟨h7.1,h8.1,h9.1,fun d hd => (cube d hd).1⟩,
    ⟨h7.2,h8.2,h9.2,fun d hd => (cube d hd).2⟩⟩


end C710.HKS
