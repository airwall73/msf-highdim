module

public import Insertion.BallNeighbour
public import Insertion.SpreadEquation
public import Insertion.Regular

@[expose] public section


/-! S02–S13, revised lines 441–506. Connect the actual ball and cube
neighbour estimates and the common walk majorants to the two tests.
The remaining pointwise HKS inequalities are named below. -/

noncomputable section
namespace C710.HKS
open Criterion Numeric Bootstrap CubeStep
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

theorem Inside.regular_step (hi : Inside S p) (h : Admissible S)
    (hne : S.Nonempty) (hs : Summable (tau S p)) : Regular S p (109/100) := by
  refine ⟨hs,fun k hk _ => ?_⟩
  have hp := Lace.positive_fourier h hs k
  have hj := sub_nonneg.mpr (abs_le.mp (Symbol.step_abs_le h.finite hne k)).2
  have hu : profile S p k ≤ g2 S p := le_csSup (profile_bdd h hne p) ⟨k,hk,rfl⟩
  rw [norm_mul,← Inversion.real_tau h p k,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hj,abs_of_nonneg hp]
  exact hu.trans hi.2.1

/-- S11, lines 491–498. The common majorants refer to the actual graph. -/
structure Common (S : Set (Site d)) : Prop where
  e1 : walkIntegral S 1 ≤ 1476/10^6
  e2 : walkIntegral S 2 ≤ 2037/10^6
  e3 : walkIntegral S 3 ≤ 3885/10^6
  step : 1 / (degree S : ℝ) ≤ 1203/10^6
  start : ∀ p, z S p = 1 → neighbourCost S p ≤ ENNReal.ofReal (1850/10^6)
  next : ∀ p, z S p ≤ 101/100 → Regular S p (109/100) →
    neighbourCost S p ≤ ENNReal.ofReal ((101/100)^2*(109/100)*(1850/10^6))

theorem ball_common {R : ℕ} (hd : 2 < d+1) (hr : 0 < R)
    (h : Comparison.ballInputs Comparison.Tight (d+1) R) : Common (ballSteps (d+1) R) := by
  obtain ⟨he1,he2,he3,hm,hN⟩ := h
  have h0 := (max_le_iff.mp hN).1
  have h1 := (max_le_iff.mp hN).2
  refine ⟨he1,he2,he3,hm,fun _ hz => ?_,fun _ hz hk => ?_⟩
  · exact (BallCount.initial_neighbour hr hd hz).trans (ENNReal.ofReal_le_ofReal h0)
  · exact (BallCount.improvement_neighbour hr hd hz hk).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 (by norm_num)))

theorem cube_common (hd : 7 ≤ d) (h : Comparison.cubeInputs Comparison.Tight d) :
    Common (cubeSteps d) := by
  obtain ⟨he1,he2,he3,hm,hN⟩ := h
  refine ⟨he1,he2,he3,hm,fun _ hz => ?_,fun _ hz hk => ?_⟩
  · exact (CubeStep.initial hd hz).trans (ENNReal.ofReal_le_ofReal (max_le_iff.mp hN).1)
  · exact (CubeStep.continuation hd hz hk).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (max_le_iff.mp hN).2 (by norm_num)))

theorem all_common (h : Comparison.WalkEstimates) : Main.AllSpread Common := by
  obtain ⟨h7,h8,h9,hc⟩ := Comparison.common_bounds h
  exact ⟨ball_common (d := 6) (by decide) (by decide) h7,
    ball_common (d := 7) (by decide) (by decide) h8,
    ball_common (d := 8) (by decide) (by decide) h9,
    fun d hd => cube_common hd (hc d hd)⟩

/-- S03, lines 450–453. -/
def MarkedBounds (S : Set (Site d)) (p : unitInterval) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ x : Site d,
    let A := fun y => ENNReal.ofReal (z S p) * positiveStep S y
    conv A (conv A (convPow (positiveTau S p) n)) x ≤
      ENNReal.ofReal ((101/100)^2 * (109/100)^n * walkIntegral S n)

/-- S12, lines 495–501. The undivided inequality is required only where
all four losses are strictly positive. -/
def Pointwise (S : Set (Site d)) (p : unitInterval) : Prop :=
  z S p ≤ 1006/1000 ∧
    (∀ k ∈ torusBox d, profile S p k ≤ 1074/1000) ∧
    ∀ k l, regular S k l → |delta S p k l| ≤ 239/100 * comparison S k l

/-- HKS and S12, lines 441–456, 483–501. Still to prove by the diagram
inequalities of HKS Sections 2 and 5 and the rational substitution. -/
structure DiagramTests (S : Set (Site d)) : Prop where
  initial : Common S → ∀ p, z S p = 1 → z S p < zc S →
    neighbourCost S p ≤ ENNReal.ofReal (1850/10^6) → Pointwise S p
  improvement : Common S → ∀ p, 1 ≤ z S p → z S p < zc S → Inside S p →
    MarkedBounds S p →
    neighbourCost S p ≤ ENNReal.ofReal ((101/100)^2*(109/100)*(1850/10^6)) → Pointwise S p

theorem Pointwise.improved (hb : Pointwise S p) (h : Admissible S) (hne : S.Nonempty) :
    Improved S p := by
  have h₀ : (0 : Frequency d) ∈ torusBox d :=
    ⟨fun _ => neg_nonpos.mpr Real.pi_pos.le,fun _ => Real.pi_pos.le⟩
  refine ⟨hb.1,csSup_le (Set.Nonempty.image _ ⟨0,h₀⟩) ?_,?_⟩
  · rintro _ ⟨k,hk,rfl⟩
    exact hb.2.1 k hk
  · unfold g3
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨⟨k,l⟩,rfl⟩
    by_cases hr : regular S k l
    · simp only [test,ite_eq_left hr]
      exact (div_le_iff₀ (hr.2.2.1.trans_le (comparison_le h hne hr))).mpr (hb.2.2 k l hr)
    · norm_num [test,hr]

theorem tests_of_diagrams (hd : 7 ≤ d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (hs : Marked.SubcriticalSum S)
    (hc : Common S) (hD : DiagramTests S) : Tests S := by
  have hne := steps_exist (by omega : 0 < d) h
  refine ⟨fun p hz hp => (hD.initial hc p hz hp (hc.start p hz)).improved h hne,?_⟩
  intro p hz hp hi
  have hr := hi.regular_step h hne (hs p hp)
  exact (hD.improvement hc p hz hp hi (Marked.marked hd h hu hi.1 hr)
    (hc.next p hi.1 hr)).improved h hne

theorem all_tests (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (hw : Comparison.WalkEstimates) (hD : Main.AllSpread DiagramTests) : Main.AllSpread Tests := by
  obtain ⟨h7,h8,h9,hc⟩ := all_common hw
  obtain ⟨t7,t8,t9,tc⟩ := hD
  have hb (d R : ℕ) (hd : 7 ≤ d) (hr : 0 < R) :
      Common (ballSteps d R) → DiagramTests (ballSteps d R) → Tests (ballSteps d R) := by
    have h := Geometry.ball_admissible d R hr
    refine tests_of_diagrams hd h ?_ (lit d _ hd h).decay
    intro i
    simpa [ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs] using (show 1 ≤ R from hr)
  refine ⟨hb 7 4 (by decide) (by decide) h7 t7, hb 8 3 (by decide) (by decide) h8 t8,
    hb 9 3 (by decide) (by decide) h9 t9,?_⟩
  intro d hd
  have h := Geometry.cube_admissible d
  refine tests_of_diagrams hd h ?_ (lit d _ hd h).decay (hc d hd) (tc d hd)
  intro i
  refine ⟨?_,fun j => ?_⟩
  · exact fun he => by simpa using congrFun he i
  · by_cases hj : j = i <;> simp [hj]

end C710.HKS
