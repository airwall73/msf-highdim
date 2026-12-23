module

public import C710
public import Insertion.BallRows
public import Insertion.Channels
public import Insertion.Allocation
public import Insertion.Revised
public import Insertion.Checked9
public import Insertion.Checked8
public import Insertion.Checked7
public import Insertion.WalkBridge
public import Insertion.RateRows
public import Insertion.CoefficientSeries
public import Insertion.Angular

@[expose] public section


/-! Rounds 9–10. The direct inputs and the reductions to the remaining diagram and table estimates. -/

namespace C710.Punctured

open StartingPoint
open scoped ENNReal

/-- R18, lines 617–622. The actual deleted matrix cube at p₂. -/
theorem initial_triple : cubeEntry (kernel start) < ENNReal.ofReal (63/1000) :=
  triple_bound decoration resolvent

/-- P17, lines 807–810. Only the literature BK input remains in the
susceptibility and deleted-triple part of the interval argument. -/
theorem interval_bk (hb : ∀ p, Tails.ConnectionBK nnSteps p) :
    Continuation.Deleted chi envelope :=
  interval_data Search.charges decoration resolvent Transfer.derivative hb

end C710.Punctured

namespace C710.BallCount.Grid

/-- BALL9, revised lines 432 and 886–896. Period 18. -/
theorem certified9 : Certificate 8 3 18 3 540 1016 1291 2077 :=
  certificate9 Fast.Ball9.checked

/-- BALL8, revised lines 431 and 886–896. Period 30. -/
theorem certified8 : Certificate 7 3 30 (255/100) 775 1475 2035 3884 := by
  rw [show (255:ℝ)/100 = 51/20 by norm_num]
  exact certificate8 Fast.Ball8.checked

/-- BALL7, revised lines 430 and 886–896. Period 48. -/
theorem certified7 : Certificate 6 4 48 (231/100) 1136 592 934 3559 :=
  certificate7 Fast.Ball7.checked

theorem row9_checked : Comparison.Row (ballSteps 9 3) 1016 1291 2077 := ball9 certified9
theorem row8_checked : Comparison.Row (ballSteps 8 3) 1475 2035 3884 := ball8 certified8
theorem row7_checked : Comparison.Row (ballSteps 7 4) 592 934 3559 := ball7 certified7

/-- A11, A22 and S11. All walk rows are free of numerical hypotheses. -/
theorem walks : Comparison.WalkEstimates :=
  Cube.walk_inputs Cube.Certificate.inputs row7_checked row8_checked row9_checked

theorem comparisons :
    Numeric.ballComparison 7 4 ∧ Numeric.ballComparison 8 3 ∧ Numeric.ballComparison 9 3 ∧
      ∀ d ≥ 7, Comparison.cubeInputs Comparison.Tests d :=
  Comparison.all_comparisons walks

theorem common : Main.AllSpread HKS.Common := HKS.all_common walks

end C710.BallCount.Grid

namespace C710.Criterion

open Continuation

/-- THM, lines 57–77. The literature inputs are unchanged.
The ball rows use lines 426–432 and 861–896. The HKS tests and lace
estimate are lines 441–501 and 506–511. The initializer uses lines
557–576 and 784. The five rows use lines 770–802. The coefficients
use lines 749–755, 789–792 and 1577–1592. -/
theorem main_of_remaining
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (ball7 : Comparison.Row (ballSteps 7 4) 592 934 3559)
    (ball8 : Comparison.Row (ballSteps 8 3) 1475 2035 3884)
    (ball9 : Comparison.Row (ballSteps 9 3) 1016 1291 2077)
    (tests : Main.AllSpread HKS.Tests)
    (lace : Main.AllSpread Spectral.LaceEstimate)
    (boxStart : Initial) (rows : Improvements) (coefficients : Coefficients) :
    claim_main :=
  main_of_inputs lit finite nw ball7 ball8 ball9 tests lace Squares.spatial_start
    boxStart rows coefficients Search.charges Punctured.decoration Punctured.resolvent
    Transfer.derivative

/-- THM with the same eight internal inputs reduced to the A11
finite enclosures (lines 886–896), HKS estimates (lines 441–511),
and NoBLE estimates (lines 557–576, 749–802 and 1577–1592). -/
theorem main_of_certificates
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (ball7 : BallCount.Grid.Certificate 6 4 48 (231/100) 1136 592 934 3559)
    (ball8 : BallCount.Grid.Certificate 7 3 30 (255/100) 775 1475 2035 3884)
    (ball9 : BallCount.Grid.Certificate 8 3 18 3 540 1016 1291 2077)
    (tests : Main.AllSpread HKS.Tests)
    (lace : Main.AllSpread Spectral.LaceEstimate)
    (boxStart : Initial) (rows : Improvements) (coefficients : Coefficients) :
    claim_main :=
  main_of_remaining lit finite nw (BallCount.Grid.ball7 ball7) (BallCount.Grid.ball8 ball8)
    (BallCount.Grid.ball9 ball9) tests lace boxStart rows coefficients

/-- THM, lines 57–77. The seven literature inputs and five internal
arguments remain after the walk certificates. See lines 441–511,
557–576, 749–755, 769–803 and 1577–1592. -/
theorem main_of_verified_walks
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (tests : Main.AllSpread HKS.Tests)
    (lace : Main.AllSpread Spectral.LaceEstimate)
    (boxStart : Initial) (rows : Improvements) (coefficients : Coefficients) :
    claim_main :=
  main_of_certificates lit finite nw BallCount.Grid.certified7 BallCount.Grid.certified8
    BallCount.Grid.certified9 tests lace boxStart rows coefficients

/-- THM with the internal work split by estimate. S12 and S14 refer to
lines 441–511. N14–N15 and INIT refer to lines 562–576 and 784.
N24I, P11–P15, N29, M25 and P04 refer to lines 707–738, 749–755, 769–803 and 1577–1592.
The same spectral row is used for the ceiling and the derivative estimate. -/
theorem main_of_diagrams
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (tests : Main.AllSpread HKS.LowTests) (mass : Main.AllSpread HKS.Joint)
    (table : InitialTable) (init : InitialSpectrum)
    (rates : WeightRates) (spectral : SpectralRows) :
    claim_main := by
  obtain ⟨ht,hl⟩ := HKS.all_low lit finite BallCount.Grid.walks tests mass
  have hi := initial_of_shells table.shells init
  exact main_of_verified_walks lit finite nw ht hl hi
    (improvements_of_rows spectral (rates.rows hi)) spectral.coefficients

end C710.Criterion
