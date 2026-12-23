module

public import C710.Proofs.SpatialTails
public import C710.Proofs.TruncatedGap
public import C710.Proofs.LowTerms

@[expose] public section


/-! The remaining direct assumptions of the proof of Proposition 1.2. -/

noncomputable section
namespace C710.Criterion

open Lace Filter Deconvolution Numeric
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {f : Site d → ℝ}

/-- K02 and D02, lines 309, 320–322 and 340–341. The numerator in the
application really is even, including the point mass at zero. -/
theorem CriticalKernel.numerator_even (hf : CriticalKernel S f) (x : Site d) :
    numerator f (-x) = numerator f x := by
  simp [numerator,hf.symmetry.even]

/-- D02, lines 335–341. Uniform low-order estimates for either of the
two multipliers used in the interior argument. -/
def LowDerivatives (g : Site d → ℝ) : Prop :=
  ∃ B : ℝ, ∀ (L : ℝ) (k : Frequency d) (i : Fin d),
    ‖iteratedDeriv 2 (fun t => truncated g L (k + Pi.single i t)) 0‖ ≤ B ∧
    ‖iteratedDeriv 1 (fun t => truncated g L (k + Pi.single i t)) 0‖ ≤
      (d : ℝ) * frequencyNorm k * B

/-- D02, lines 339–341. The same second moment controls both orders. -/
theorem low_derivatives (hm : Moment f (9/4) 1) (he : ∀ x, f (-x) = f x) :
    LowDerivatives f :=
  ⟨_, fun L k i => ⟨second_uniform hm i L k, first_uniform hm he i L k⟩⟩

/-- D02, lines 335–341. For CRIT the missing symmetry in X07 follows
from the lace equation, so no new symmetry assumption is needed. -/
theorem CriticalKernel.truncation (hf : CriticalKernel S f) (hs : S.Finite) :
    LowDerivatives (numerator f) ∧ LowDerivatives (denominator S (zc S) f) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∀ k ∈ torusBox d, 1/L ≤ frequencyNorm k →
      c * frequencyNorm k ^ 2 ≤ (truncated (denominator S (zc S) f) L k).re := by
  have hm := denominator_moment hs (zc S) (by norm_num) (by norm_num) hf.mass
  obtain ⟨c,hc,hg⟩ := hf.ir.2.1
  exact ⟨low_derivatives (numerator_moment hf.mass) hf.numerator_even,
    low_derivatives hm hf.denominatorSymmetry.even, c/2, half_pos hc,
    truncated_gap hm hc (fun k hk => (hg k hk).2)⟩

/-- CRIT, lines 114–122 and 413–419. The four remaining internal steps.
The box and coordinate-tail fields of Gaps follow from IF and LEXP. -/
structure Cut (S : Set (Site d)) : Prop where
  /-- L02, lines 176–195. Lattice pivot splits and diagram comparisons. -/
  lattice : LatticeExpansion S
  /-- LADDER, lines 211–277. Uniform tests at each positive order. -/
  orders : LocalOrders S
  /-- D10, lines 379–389. Interior deconvolution for the critical kernel. -/
  interior : InteriorStep S
  /-- WEAK, lines 391–405. Endpoint derivative tests after iteration. -/
  endpoint : EndpointStep S

/-- CRIT, lines 114–153 and 413–419. The two spatial estimates follow
from the window and the literature inputs. IF and IB are the original
antecedents of Proposition 1.2. -/
theorem spatial_of_cut
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (gaps : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Cut S) :
    claim_spatialCriterion := by
  apply spatial_of_gaps lit
  intro d S hd h
  have hl := lit d S hd h
  have hg := gaps d S hd h
  exact ⟨fun _ _ _ hw => Tails.box_mass hd h hl.decay hw,
    fun _ _ _ hw => Tails.coordinate_tails hd h hl.decay hw,
    hg.lattice, hg.orders, hg.interior, hg.endpoint⟩

/-- THM, lines 57–77, 413–419 and 850. Apply the reduced criterion to
the four graph families with the graph-specific bounds left explicit. -/
theorem main_of_cut
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (gaps : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Cut S)
    (hSF : Main.AllSpread Main.FourierInput) (hSB : Main.AllSpread Main.BlockInput)
    (hNF : Main.FourierInput nnSteps)
    (hB : barTriangle < ENNReal.ofReal (38464 / 100000))
    (hV : openTriangle < ENNReal.ofReal (29280 / 100000)) : claim_main :=
  Main.main_of_estimates (spatial_of_cut lit gaps) hSF hSB hNF hB hV

end C710.Criterion
