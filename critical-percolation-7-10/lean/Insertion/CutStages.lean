module

public import Insertion.CutLeading
public import Insertion.CutSlopes

@[expose] public section


/-! INIT and P04, lines 576, 664–677, 749–755 and 769–795.
Apply the same comparison to the initial point and all five segments. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

open Continuation

/-- The order bounds on the actual stopped Bernoulli events in
lines 1159–1533 and 1556–1575, at the start and on each segment. -/
structure StoppedDiagrams : Prop where
  start : FiveTests NoSquare.start_below 0
  rows : ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → FiveTests h.2.2 i.succ

theorem FiveTests.initial (t : FiveTests NoSquare.start_below 0) : Cut.Initial := by
  have hs := slope_range t start_window
  have hc := center_range t start_window
  refine ⟨t,_,_,?_,?_,?_,?_,t.leading start_window _ Prices.fits_start⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact le_trans (by norm_num [Finite.startLimits,Finite.val]) hs.1
  · exact le_trans (by norm_num [Finite.startLimits,Finite.val]) hc.1
  exact hc.2.trans (by norm_num [Finite.startLimits,Finite.val])

theorem StoppedDiagrams.continueRows (s : StoppedDiagrams) : Rows := by
  intro i hi p hp seg
  have t := s.rows i hi p hp seg
  have hw := row_window hp seg
  have hs := (slope_range t hw).1
  have hc := center_range t hw
  refine ⟨t,_,_,?_,?_,⟨?_,?_⟩,t.leading hw _ (Prices.fits_row i)⟩
  · rw [abs_of_nonneg (show 0 ≤ linear p by linarith)]
    exact row_linear hp
  · apply le_trans _ hs
    fin_cases i <;> norm_num [fine,budget]
  · apply le_trans _ hc.1
    fin_cases i <;> norm_num [Finite.val,Finite.limits]
  apply hc.2.trans
  fin_cases i <;> norm_num [Finite.val,Finite.limits]


end C710.NoBLE.Directed.Spatial.Cut
