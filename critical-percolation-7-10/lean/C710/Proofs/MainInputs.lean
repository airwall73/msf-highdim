module

public import C710.Proofs.SpatialCriterion
public import C710.Proofs.SpreadFourier
public import C710.Proofs.DeletedEnvelope
public import C710.Proofs.CubeBlocks

@[expose] public section


/-! Theorem 1.1 at the remaining diagram and certificate inputs. -/
namespace C710.Criterion

open Continuation

/-- THM, lines 57–77, 506–520 and 805–850. Apply the criterion on each
graph. Every graph-specific estimate is derived here from its smaller
inputs. The HKS and NoBLE tests and walk enclosures remain explicit. -/
theorem main_of_inputs
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (ball7 : Comparison.Row (ballSteps 7 4) 592 934 3559)
    (ball8 : Comparison.Row (ballSteps 8 3) 1475 2035 3884)
    (ball9 : Comparison.Row (ballSteps 9 3) 1016 1291 2077)
    (tests : Main.AllSpread HKS.Tests)
    (lace : Main.AllSpread Spectral.LaceEstimate)
    (spatialStart : Prefixes.Initial) (boxStart : Initial) (rows : Improvements)
    (coefficients : Coefficients) (charges : Punctured.ChargeEstimate)
    (decorate : Punctured.Decoration) (resolvent : Punctured.Resolvent)
    (derivative : Punctured.SusceptibilityDerivative)
    : claim_main := by
  have walks := Cube.walk_inputs Cube.Certificate.inputs ball7 ball8 ball9
  have hb := (lit 10 nnSteps (by decide) Bootstrap.nn_admissible).bk
  have deleted := Punctured.interval_data charges decorate resolvent derivative hb
  obtain ⟨hl,hp⟩ := Continuation.window deleted boxStart rows ReturnCertificate.return_integral
  obtain ⟨hB,hV⟩ := Triangle.bounds spatialStart hb hl hp
    (fun q hq hpc => ceiling boxStart rows hq
      ((show (q:ℝ) < (pc nnSteps:ℝ) from hpc).trans hp).le hpc) ReturnCertificate.enclosures
  exact main_of_graph_estimates lit finite nw (Spectral.spread_all lit tests lace)
    (HKS.blocks lit walks tests) (nearest boxStart rows coefficients hl hp) hB hV

end C710.Criterion
