import MSF10.FourierPackage
import MSF10.Claim09Returns
import MSF10.Claim09Puncture

/-! Assembly of the manuscript's starting-point, deleted-edge, exit-length and five-bin claims. -/

noncomputable section

namespace MSF10

/-- [PROVED] The starting weights and Fourier bound follow from the numerical certificate,
the Green comparisons and the NoBLE identification at the pivot. -/
theorem claim06_proved (input : GeneralizedNoBLEInput) (cert : NumericCertificate)
    (noble : NoBLEIdentificationInput) : claim06 := by
  obtain ⟨data, hdata⟩ := noble.initial_fourier cert.initial_caps (initial_box_tight_caps cert)
  exact claim06_of_initial_fourier input cert (initial_fourier_of_quotient_enclosure hdata)

/-- [PROVED] The return estimates and puncture-preserving square insertion give the
analytic bounds. The numerical certificate supplies the integral and punctured cube ceilings. -/
theorem claim09_proved (cert : NumericCertificate) : claim09 := by
  refine ⟨decorationLoss_lt_proved, cert.edge_int, fun _ hn => even_walk_return_le hn,
    returnIntegral_eq_even_series, ?_⟩
  intro u v huv
  have h := deletedTau_pTwo_le_puncturedWalk huv
  exact ⟨h, deletedTriangle_le_punctured_cube u v h, cert.edge_B u v huv, cert.edge_T u v huv⟩

/-- [PROVED] The susceptibility inequality and the certified triangle and return bounds give
the reciprocal estimate and all three exit-length limits. -/
theorem claim10_proved (cert : NumericCertificate) : claim10 :=
  claim10_of_claim07 claim07_proved cert

/-- [PROVED] The identified NoBLE enclosures and the numerical certificate give the five-bin
improvements, critical interval and differential lower bound. -/
theorem claim16_proved (cert : NumericCertificate) (noble : NoBLEIdentificationInput) : claim16 := by
  have fourier := continuationFourierHypotheses_of_identification cert noble
  exact claim16_of_fourier (claim02_proved subcriticalSharpnessInput_proved) cert
    fourier.initial fourier.improve

end MSF10
