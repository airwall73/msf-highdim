module

public import C710.Proofs.WeakExtension
public import C710.Proofs.ReferenceMode

@[expose] public section


/-! Endpoint tests for the literal quotient and its application in §2.4. -/

noncomputable section
namespace C710.Deconvolution

open Criterion Lace

variable {d : ℕ} {S : Set (Site d)} {T N F : Site d → ℝ} {c : ℝ}

/-- WEAK, lines 391–405. The top representatives are integrable on
the whole torus and have the required full-torus derivative tests.
The endpoint uses the untruncated multipliers of the paper. -/
theorem weak (hd : 7 ≤ d) (h : Admissible S) (hir : infrared T N F c)
    (hs : Nonempty (ShellData (difference S N F c))) :
    Nonempty (WeakModes (fun x => T x - (fourier N 0).re * reference S c x)) := by
  obtain ⟨u⟩ := hs
  refine ⟨⟨fun i => u.U i (d-2),fun i => u.integrable i _ le_rfl,?_⟩⟩
  intro i x
  rw [u.tests hd i _ le_rfl,difference_coeff hd h hir]

/-- D12 and D13, lines 391–404. Outstanding analytic input for the
critical application, with one and the same family on all annuli. -/
def CriticalEndpoint (S : Set (Site d)) : Prop :=
  ∀ f, CriticalKernel S f →
    Data (tau S (pc S)) (numerator f) (denominator S (zc S) f) (curvature S f) ((d:ℝ)-2) →
    Nonempty (ShellData (difference S (numerator f) (denominator S (zc S) f) (curvature S f)))

/-- WEAK, lines 391–406 and 413–419. Remove the cutoff on the
critical kernel once the annular bounds and punctured tests are given. -/
theorem endpoint_step (hd : 7 ≤ d) (h : Admissible S) (hp : CriticalEndpoint S) :
    EndpointStep S := fun f hf hu => weak hd h hf.ir (hp f hf hu)

end C710.Deconvolution
