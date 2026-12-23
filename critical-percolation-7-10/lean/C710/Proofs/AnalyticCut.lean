module

public import C710.Proofs.PivotLimit
public import C710.Proofs.Reindex
public import C710.Proofs.InteriorDecay
public import C710.Proofs.EndpointStep

@[expose] public section


/-! The remaining inputs of the spatial criterion after the lattice
construction, the seven graph estimates and both Fourier reductions. -/

noncomputable section
namespace C710.Criterion

open Numeric Deconvolution
open scoped ENNReal

/-- CRIT, lines 114–122, 176–277 and 413–419. Each finite-volume
BCHSS input refers to the same family. The quotient derivative estimate,
punctured derivative tests and annulus bounds remain internal. -/
theorem spatial_of_estimates
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (inside : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → CriticalInterior S)
    (endpt : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → CriticalEndpoint S) :
    claim_spatialCriterion := by
  apply spatial_of_cut lit
  intro d S hd h
  have hs := (lit d S hd h).decay
  exact ⟨Exhaustion.lattice hd h hs (finite d S hd h),Isolation.ladder hd h hs nw,
    interior_step (inside d S hd h),endpoint_step hd h (endpt d S hd h)⟩

/-- THM, lines 57–77, 413–419 and 850. Carry this reduction through
to all four families without a standalone deconvolution assumption. -/
theorem main_of_analytic_inputs
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (inside : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → CriticalInterior S)
    (endpt : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → CriticalEndpoint S)
    (hSF : Main.AllSpread Main.FourierInput) (hSB : Main.AllSpread Main.BlockInput)
    (hNF : Main.FourierInput nnSteps)
    (hB : barTriangle < ENNReal.ofReal (38464 / 100000))
    (hV : openTriangle < ENNReal.ofReal (29280 / 100000)) : claim_main :=
  Main.main_of_estimates (spatial_of_estimates lit finite nw inside endpt) hSF hSB hNF hB hV

end C710.Criterion
