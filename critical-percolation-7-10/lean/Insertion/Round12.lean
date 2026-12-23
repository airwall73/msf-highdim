module

public import Insertion.LocalOrders
public import Insertion.ExpansionPrices
public import Insertion.PivotChecks

@[expose] public section


/-! Round 12. From fixed positive diagrams and single-order NoBLE
comparisons to the claim at lines 57–77. -/
noncomputable section
namespace C710.HKS
open Exhaustion Criterion

theorem all_local
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, FiniteBCH h.finite)
    (pos : Main.AllSpread LocalTests) :
    Main.AllSpread LowTests ∧ Main.AllSpread Joint := by
  apply all_cosine lit
  obtain ⟨p7,p8,p9,pc⟩ := pos
  have ball (d R : ℕ) (hd : 7 ≤ d) (hr : 0 < R)
      (hp : LocalTests (ballSteps d R)) : CosineBoxes (ballSteps d R) := by
    have h := Geometry.ball_admissible d R hr
    refine hp.boxes hd h ?_ (lit d _ hd h) (finite d _ hd h)
    intro i
    simpa [ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs] using (show 1 ≤ R from hr)
  refine ⟨ball 7 4 (by decide) (by decide) p7,ball 8 3 (by decide) (by decide) p8,
    ball 9 3 (by decide) (by decide) p9,fun d hd => ?_⟩
  have h := Geometry.cube_admissible d
  refine (pc d hd).boxes hd h ?_ (lit d _ hd h) (finite d _ hd h)
  intro i
  refine ⟨?_,fun j => ?_⟩
  · exact fun he => by simpa using congrFun he i
  · by_cases hj : j = i <;> simp [hj]

end C710.HKS

namespace C710.Criterion
open Continuation

/-- THM, lines 57–77. The two positive chain estimates are at
176–195, 450–456, 477–506. The NoBLE comparisons are at 576,
707–738, 749–755, 769–795 and 1571–1592. -/
theorem main_of_local_tests
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (pos : Main.AllSpread HKS.LocalTests)
    (init : NoBLE.StartChecks) (rates : PivotPrices) (rows : NoBLE.RowChecks) :
    claim_main := by
  obtain ⟨hl,hj⟩ := HKS.all_local lit finite pos
  obtain ⟨ht,he⟩ := HKS.all_low lit finite BallCount.Grid.walks hl hj
  have h₀ := initial_of_shells checked_shells init.prices.spectrum
  have hb := (lit 10 nnSteps (by decide) Orbit.nn).bk
  have spectral := rows.prices.spectral
  exact main_of_verified_walks lit finite nw ht he h₀
    (improvements_of_rows spectral (rates.rows hb h₀)) spectral.coefficients

/-- THM with the pointwise pivot tests reduced to N21, the
endpoint integrals and the product-rule or square comparisons,
lines 682–738 and 769–792. -/
theorem main_of_rate_checks
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (pos : Main.AllSpread HKS.LocalTests)
    (init : NoBLE.StartChecks) (rates : RateChecks) (rows : NoBLE.RowChecks) :
    claim_main :=
  main_of_local_tests lit finite nw pos init rates.prices rows

end C710.Criterion
