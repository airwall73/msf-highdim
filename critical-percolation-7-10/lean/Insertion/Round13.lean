module

public import Insertion.LocalProof
public import Insertion.PivotSubstitution

@[expose] public section


/-! S12, S14, THM. Lines 57–77, 450–456 and 491–506.
The positive tests use only decay and disjoint occurrence from
the literature interface. See lines 576, 682–738, 749–795 and
1571–1592 for the remaining NoBLE and pivot inputs. -/
noncomputable section
namespace C710.HKS
open Exhaustion Criterion

theorem spread_local
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S) :
    Main.AllSpread LocalTests := by
  have ball (d R : ℕ) (hd : 7 ≤ d) (hr : 0 < R) : LocalTests (ballSteps d R) := by
    have h := Geometry.ball_admissible d R hr
    refine Gap.local_tests hd h ?_ (lit d _ hd h)
    intro i
    simpa [ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs] using (show 1 ≤ R from hr)
  refine ⟨ball 7 4 (by decide) (by decide),ball 8 3 (by decide) (by decide),
    ball 9 3 (by decide) (by decide),fun d hd => ?_⟩
  have h := Geometry.cube_admissible d
  refine Gap.local_tests hd h ?_ (lit d _ hd h)
  intro i
  refine ⟨?_,fun j => ?_⟩
  · exact fun he => by simpa using congrFun he i
  · by_cases hj : j = i <;> simp [hj]

theorem spread_tests
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, FiniteBCH h.finite) :
    Main.AllSpread LowTests ∧ Main.AllSpread Joint :=
  all_local lit finite (spread_local lit)

end C710.HKS

namespace C710.Criterion
open Continuation

theorem main_of_noble_checks
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (init : NoBLE.StartChecks) (rates : PivotPrices) (rows : NoBLE.RowChecks) :
    claim_main :=
  main_of_local_tests lit finite nw (HKS.spread_local lit) init rates rows

/-- An alternative sufficient cut using the concrete scalar bounds.
The analytic inputs are the initial and outer order comparisons (576,
749–795, 1571–1592), orbit integrals (691–705, 733–746) and the two
differentiated estimates (682–689, 707–726). -/
theorem main_of_expansion_bounds
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (init : NoBLE.Finite.StartExpansion)
    (integrals : Derivative.OrbitInputs) (segments : Derivative.SegmentBounds)
    (rows : NoBLE.Finite.RowExpansion) : claim_main :=
  main_of_noble_checks lit finite nw (NoBLE.Finite.initial_checks init)
    (Derivative.prices integrals segments) (NoBLE.Finite.continuation_checks rows)

end C710.Criterion
