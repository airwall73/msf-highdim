module

public import Insertion.Main
public import Insertion.InitialTable
public import Insertion.PositiveTests
public import Insertion.Minkowski
public import Insertion.SpatialPrices

@[expose] public section


/-! Revision 9df3e54. The kernel-checked table is independent of
the spread-out estimate and of the NoBLE spectral and rate prices. -/
namespace C710.HKS
open Criterion

theorem all_positive
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (pos : Main.AllSpread Positive) :
    Main.AllSpread LowTests ∧ Main.AllSpread Joint := by
  obtain ⟨c7,c8,c9,cc⟩ := BallCount.Grid.common
  obtain ⟨p7,p8,p9,pc⟩ := pos
  have ball (d R : ℕ) (hd : 7 ≤ d) (hr : 0 < R) (hc : Common (ballSteps d R))
      (hp : Positive (ballSteps d R)) : LowTests (ballSteps d R) ∧ Joint (ballSteps d R) := by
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

namespace C710.Criterion

open Continuation

/-- THM, lines 57–77. The remaining comparisons are the positive
lace orders (450–456, 477–506), initial spectral bound (576, 784),
positive pivotal prices (707–738, 769–792), and uniform spectral
data (749–755, 769–795, 1577–1592). No independent walk table,
low tests, joint budget, or pointwise differentiability input. -/
theorem main_of_positive
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (pos : Main.AllSpread HKS.Positive)
    (init : InitialSpectrum) (rates : PivotPrices) (spectral : SpectralRows) :
    claim_main := by
  obtain ⟨hl,hj⟩ := HKS.all_positive lit pos
  obtain ⟨ht,he⟩ := HKS.all_low lit finite BallCount.Grid.walks hl hj
  have h₀ := initial_of_shells checked_shells init
  have hb := (lit 10 nnSteps (by decide) Orbit.nn).bk
  exact main_of_verified_walks lit finite nw ht he h₀
    (improvements_of_rows spectral (rates.rows hb h₀)) spectral.coefficients

/-- A sufficient cut in terms of finite sums and spatial prices.
The NoBLE hypotheses include the bounds on the finite expansion
remainders, lines 749–750, 793–795 and 1577–1592. -/
theorem main_of_prices
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (pos : Main.AllSpread HKS.Positive)
    (init : NoBLE.StartPrices) (rates : PivotPrices) (rows : NoBLE.RowPrices) :
    claim_main :=
  main_of_positive lit finite nw pos init.spectrum rates rows.spectral

end C710.Criterion
