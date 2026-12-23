module

public import Insertion.Round13
public import Insertion.DirectedRows
public import Insertion.SpatialTests

@[expose] public section


/-! THM, lines 57–77. The directed tests at start (576, 784) and on
the five segments (664–677, 749–755, 769–795, 1571–1592) are open.
No independent derivative or orbit test remains in this reduction. -/
noncomputable section
namespace C710.Criterion
open Continuation NoBLE.Directed

theorem main_of_directed_tests
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (init : InitialTests) (steps : RowTests) : claim_main :=
  main_of_expansion_bounds lit finite nw (NoBLE.Directed.start init) Derivative.orbit_inputs
    (NoBLE.Directed.segments steps) (NoBLE.Directed.rows steps)

/-- Spatial version of the cut. Only the finite physical expansion and
spatial diagram tests remain at 576, 664–677, 749–755, 769–795 and
1571–1592. The convolution and truncation formulas are proved. -/
theorem main_of_spatial_tests
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (init : NoBLE.Directed.Spatial.StartInput) (steps : NoBLE.Directed.Spatial.RowInput) : claim_main :=
  main_of_directed_tests lit finite nw init.tests steps.tests

end C710.Criterion
