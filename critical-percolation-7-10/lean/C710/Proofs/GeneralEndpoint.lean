module

public import C710.Proofs.GeneralQuadratic
public import C710.Proofs.CriticalEndpoint

@[expose] public section


/-! Analytic proof of the revised deconvolution lemma, including asymmetric numerators. -/
noncomputable section
namespace C710.Deconvolution

open MeasureTheory Filter Topology Lace Criterion Endpt

variable {d : ℕ} {T N F : Site d → ℝ} {c : ℝ}

/-- D11, lines 391–396. All the endpoint data follow from the actual
hypotheses of Lemma 2.3, even when the numerator has no symmetry. -/
theorem endpoint_input (hd : 7 ≤ d) (h : Data T N F c ((d:ℝ)-2)) :
    Input N F (fourier N 0).re c := by
  obtain ⟨u,h₀,hg⟩ := h.ir.2.1
  refine ⟨numerator_mass h,(TailError.masses h).2,
    by rw [order_eq hd]; exact h.numerator,
    by rw [order_eq hd]; exact h.denominator,
    even_denominator hd h,infrared_moment h,?_,?_,u,h₀,fun k hk => (hg k hk).2⟩
  · simp [fourier_zero]
  · have hh := (h.ir.2.2.1.bound (by norm_num : (0:ℝ) < 1)).self_of_nhds
    simpa [frequencyNorm] using hh

/-- D12 and D13, lines 395–405. Use a fixed nearest-neighbour
reference for general data. The analytic comparison works at zero mass too. -/
theorem general_shells (hd : 7 ≤ d) (h : Data T N F c ((d:ℝ)-2)) :
    Nonempty (ShellData (difference (ballSteps d 1) N F c)) := by
  have hg := Geometry.ball_admissible d 1 (by decide)
  have hw := walk_data hd hg h.ir.1 (fourier N 0).re
  have he : ratio N F - ratio (pointMass d (fourier N 0).re) (walkDen (ballSteps d 1) c) =
      difference (ballSteps d 1) N F c := by
    funext k
    simp only [Pi.sub_apply,difference,ratio,point_fourier,walk_fourier hg,
      walkMultiplier,Complex.ofReal_inv,div_eq_mul_inv]
  rw [← he]
  exact shells hd (endpoint_input hd h) hw

/-- D12 and D13, lines 395–405. Discharge the general analytic input
of the nonzero endpoint. -/
theorem general_endpoint : GeneralEndpoint :=
  fun _ _ _ _ _ hd h _ => general_shells hd h

/-- DECONV, lines 325–333 of revision 9df3e54. LHARA for the nearest-neighbour
walk is the only input. Real-valued F̂ implies evenness of F by inversion,
and the numerator derivative estimate only uses the moment. -/
theorem of_walk (hw : NearestHara) : claim_deconvolution := by
  intro d T N F s c hd hs _ hir h₀ hm hn hf
  have h : Data T N F c s := ⟨hir,hm,hn,hf⟩
  refine ⟨fun hlt => interior hd hs hlt h
    (TailError.estimates hd hs hlt h (general_interior _ _ _ _ _ _ hd hs hlt h)), ?_⟩
  intro hsd
  subst s
  exact nonzero_endpoint general_endpoint hw hd h h₀

/-- Superseded by 9df3e54. The old literal equivalence still records
the eventual-vanishing obstruction at zero amplitude. -/
theorem literal_iff_of_walk (hw : NearestHara) : OldLiteral ↔ ZeroCase :=
  literal_iff general_interior general_endpoint hw

end C710.Deconvolution
