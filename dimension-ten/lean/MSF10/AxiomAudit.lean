import MSF10.Statements
import MSF10.Subcritical
import MSF10.InitialPoint
import MSF10.InitialWeightIdentities
import MSF10.OneSided
import MSF10.FiniteSource
import MSF10.Invasion
import MSF10.InvasionCover
import MSF10.InvasionIntrinsic
import MSF10.InvasionRepresentatives
import MSF10.InvasionSquare
import MSF10.OdeBlock
import MSF10.FourierTheorems
import MSF10.PivotalIdentity
import MSF10.Continuation
import MSF10.BootstrapContinuity
import MSF10.Bins
import MSF10.Summability
import MSF10.NoBLEConvergence
import MSF10.NoBLEIdentification
import MSF10.NoBLENormalization
import MSF10.NoBLEComparison
import MSF10.Inputs
import MSF10.FourierPackage
import MSF10.ContinuationClaims
import MSF10.MainTheorem
import MSF10.SubcriticalPower
import MSF10.ClassicalTriangle
import MSF10.TwoBond
import MSF10.RussoIncrement
import MSF10.CriticalPassage
import MSF10.AlphaCompare
import MSF10.Claim20Arithmetic
import MSF10.LadderMass
import MSF10.CriticalFiniteness
import MSF10.Claim20Closing
import MSF10.ClassicalLaceSeries
import MSF10.ClassicalLaceIdentity
import MSF10.ClassicalLaceSecondMoment
import MSF10.ClassicalLaceMarked
import MSF10.ClassicalLaceSeparated
import MSF10.ClassicalLaceAssembly
import MSF10.Claim21Moments
import MSF10.Claim21Cutoff
import MSF10.Claim21
import MSF10.Claim22Transfer
import MSF10.Claim25
import MSF10.AsymptoticBounds
import MSF10.TauPositivity
import MSF10.NormCompare
import MSF10.MeanFieldBridge
import MSF10.GreenLayer
import MSF10.JpowBridge
import MSF10.BondCount
import MSF10.QuadratureBound

/-! Axiom profiles of the public statements, functionals and inputs of the dimension-ten formalization.
The six weighted slots are all defined by `MSF10.box`. Literature inputs and the numerical
certificate are proposition structures. Their projections take proofs of those propositions.
The only allowed axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. -/

/-! ## Dimension-ten manuscript -/

#print axioms MSF10.mainHypotheses
#print axioms MSF10.claim01
#print axioms MSF10.claim01_proved
#print axioms MSF10.claim02
#print axioms MSF10.claim03
#print axioms MSF10.claim04
#print axioms MSF10.claim05
#print axioms MSF10.claim06
#print axioms MSF10.claim06_proved
#print axioms MSF10.claim07
#print axioms MSF10.claim08
#print axioms MSF10.claim09
#print axioms MSF10.claim09_proved
#print axioms MSF10.claim10
#print axioms MSF10.claim10_proved
#print axioms MSF10.claim11
#print axioms MSF10.claim12
#print axioms MSF10.claim13
#print axioms MSF10.claim14
#print axioms MSF10.claim15
#print axioms MSF10.claim16
#print axioms MSF10.claim16_proved
#print axioms MSF10.claim17
#print axioms MSF10.claim18
#print axioms MSF10.claim19
#print axioms MSF10.claim20
#print axioms MSF10.claim21
#print axioms MSF10.claim21_proved
#print axioms MSF10.claim22
#print axioms MSF10.claim22_proved
#print axioms MSF10.claim25
#print axioms MSF10.claim25_proved

#print axioms MSF10.criticalAsymptotic
#print axioms MSF10.claim04_proved
#print axioms MSF10.summable_tau_of_subcriticalPolynomial
#print axioms MSF10.claim05_proved
#print axioms MSF10.greenWeighted_zero_zero
#print axioms MSF10.walk_exchangeable_second_moment
#print axioms MSF10.walk_conditional_second_moment
#print axioms MSF10.greenWeighted_one_zero
#print axioms MSF10.greenWeighted_shift
#print axioms MSF10.initialWeight_le_green
#print axioms MSF10.initial_box_tight_caps
#print axioms MSF10.greenIntegral_eq_conv
#print axioms MSF10.greenWeighted_le_exterior
#print axioms MSF10.claim06_iff_initial_fourier

/-! Section 3, the susceptibility and deleted-edge resolvent block. -/

#print axioms MSF10.characterOrthogonality_proved
#print axioms MSF10.fourierConvolution_proved
#print axioms MSF10.return_integrable_proved
#print axioms MSF10.returnIntegral_eq_even_series
#print axioms MSF10.even_walk_return_le
#print axioms MSF10.deletedTau_pTwo_le_puncturedWalk
#print axioms MSF10.deletedTriangle_le_punctured_cube
#print axioms MSF10.V_four_two_le_return
#print axioms MSF10.fullWalk_inverse_proved
#print axioms MSF10.puncturedWalkKernel_le_full
#print axioms MSF10.puncturedWalkKernel_symm
#print axioms MSF10.puncturedWalk_inverse_proved
#print axioms MSF10.punctureAction_rank
#print axioms MSF10.punctureAction_parity
#print axioms MSF10.rankOne_resolvent_cube
#print axioms MSF10.parityForm_offDiagonal
#print axioms MSF10.fullWalk_parity_power
#print axioms MSF10.punctured_resolvent_identity
#print axioms MSF10.punctured_resolvent_parity_column
#print axioms MSF10.punctured_resolvent_parity_cube
#print axioms MSF10.claim11_proved
#print axioms MSF10.finite_deleted_russo
#print axioms MSF10.finiteConnectivity_russo
#print axioms MSF10.finiteSusceptibility_russo
#print axioms MSF10.finite_pivotal_subset_disjoint
#print axioms MSF10.finite_pivotalWeight_le
#print axioms MSF10.finiteConnectivity_tendsto_deletedTau
#print axioms MSF10.deletedTau_hasDerivAt_of_pivotal_limit
#print axioms MSF10.tau_even
#print axioms MSF10.tau_fourier_nonneg
#print axioms MSF10.V_four_one_eq_two
#print axioms MSF10.finiteConnectivity_deriv_le
#print axioms MSF10.deletedTriangle_deriv_of_twoPoint
#print axioms MSF10.deletedPivotalSum
#print axioms MSF10.deletedPivotalSum_tendstoUniformlyOn
#print axioms MSF10.deletedTau_hasDerivAt_russo
#print axioms MSF10.subcritical_tau_summable
#print axioms MSF10.susceptibility_russo_exhaustion
#print axioms MSF10.subcritical_susceptibility_russo
#print axioms MSF10.claim08_of_subcritical_summability
#print axioms MSF10.claim08_proved
#print axioms MSF10.deletedTriangle_deriv_le_certificate
#print axioms MSF10.summable_tau_of_claim07
#print axioms MSF10.exitLengthTests_of_certificate
#print axioms MSF10.deletedTau_increment_le
#print axioms MSF10.deletedTriangle_increment_le
#print axioms MSF10.deletedTau_deriv_le
#print axioms MSF10.reciprocal_le_of_triangle_increment
#print axioms MSF10.claim10_of_claim07

/-! Section 3, the oriented pivotal identity and susceptibility lower bound. -/

#print axioms MSF10.deletedCluster
#print axioms MSF10.deletedComplementTau
#print axioms MSF10.orientedPivotalEvent
#print axioms MSF10.deletedClusterPivotalError
#print axioms MSF10.deletedCluster_oriented_pivotal_identity
#print axioms MSF10.deletedCluster_pivotal_error_le
#print axioms MSF10.subcritical_tau_exponential_majorant
#print axioms MSF10.claim07_proved
#print axioms MSF10.claim10_of_triangle_and_return_bounds

/-! ## Companion notes -/

#print axioms MSF10.subcrit01_proved
#print axioms MSF10.subcrit02_proved
#print axioms MSF10.subcrit03_proved
#print axioms MSF10.subcrit04_proved
#print axioms MSF10.subcrit05_proved
#print axioms MSF10.subcrit06_proved
#print axioms MSF10.subcrit07
#print axioms MSF10.subcrit07_proved
#print axioms MSF10.subcrit08
#print axioms MSF10.subcrit08_proved
#print axioms MSF10.pStarPolygonBudget_lt
#print axioms MSF10.subcrit09
#print axioms MSF10.subcrit09_proved
#print axioms MSF10.subcrit10
#print axioms MSF10.subcrit10_proved
#print axioms MSF10.subcrit11
#print axioms MSF10.subcrit12
#print axioms MSF10.subcrit13
#print axioms MSF10.Subcritical.decoder_correct
#print axioms MSF10.Subcritical.restricted_count_proved
#print axioms MSF10.Subcritical.restricted_matrix_identity
#print axioms MSF10.Subcritical.restricted_matrix_series
#print axioms MSF10.Subcritical.restricted_path_series_proved
#print axioms MSF10.Subcritical.square_choice_bounds_proved
#print axioms MSF10.Subcritical.improved_factor_sites_proved
#print axioms MSF10.Subcritical.pStar_polygon_mass_summable
#print axioms MSF10.Subcritical.polygon_series_comparison
#print axioms MSF10.Subcritical.cyclic_stem_recurrence
#print axioms MSF10.Subcritical.cyclic_series_stem
#print axioms MSF10.Subcritical.simple_return_even
#print axioms MSF10.Subcritical.simple_return_odd
#print axioms MSF10.Subcritical.nb_return_first_moment
#print axioms MSF10.Subcritical.weighted_cyclic_return
#print axioms MSF10.Subcritical.pStar_polygon_series
#print axioms MSF10.Subcritical.signed_first_use_count
#print axioms MSF10.Subcritical.short_polygon_counts
#print axioms MSF10.Subcritical.short_cyclic_counts
#print axioms MSF10.Subcritical.pStar_polygon_budget_lt
#print axioms MSF10.PolygonBudget.walkCoefficient_zero
#print axioms MSF10.PolygonBudget.walkCoefficient_succ
#print axioms MSF10.PolygonBudget.walkCoefficient_origin
#print axioms MSF10.PolygonBudget.walkMoment_even
#print axioms MSF10.PolygonBudget.walkMoment_odd
#print axioms MSF10.PolygonBudget.walkMoment_gaussian_bound
#print axioms MSF10.PolygonBudget.walkMoment_tail_bound
#print axioms MSF10.PolygonBudget.powerSeries_left_derivative
#print axioms MSF10.PolygonBudget.powerSeries_moment_of_left_derivative
#print axioms MSF10.PolygonBudget.evenReturn_summable
#print axioms MSF10.PolygonBudget.evenReturn_first_summable
#print axioms MSF10.PolygonBudget.returnMoment_bounds
#print axioms MSF10.PolygonBudget.ShortWalks.simple_values
#print axioms MSF10.subcritical_parameters_proved
#print axioms MSF10.subcritical_matrix_at_pTwo_proved
#print axioms MSF10.pTwo_subcritical_proved
#print axioms MSF10.rejection_budget_identity_proved
#print axioms MSF10.subcritical_chi_lower_proved
#print axioms MSF10.onesided01
#print axioms MSF10.onesided02
#print axioms MSF10.onesided03
#print axioms MSF10.onesided04
#print axioms MSF10.onesided05
#print axioms MSF10.onesided06
#print axioms MSF10.onesided07
#print axioms MSF10.onesided08
#print axioms MSF10.onesided09
#print axioms MSF10.onesided10
#print axioms MSF10.onesided11
#print axioms MSF10.onesided12
#print axioms MSF10.onesided13
#print axioms MSF10.onesided14

/-! ## Bootstrap and Fourier entry points -/

#print axioms MSF10.V
#print axioms MSF10.W
#print axioms MSF10.F1
#print axioms MSF10.F2
#print axioms MSF10.F3
#print axioms MSF10.box
#print axioms MSF10.coordDerivIter
#print axioms MSF10.HasTorusWeakCoordDeriv
#print axioms MSF10.fourierL2Plancherel

/-! ## Fourier theorems -/

#print axioms MSF10.characterOrthogonality
#print axioms MSF10.fourierInversion
#print axioms MSF10.fourierConvolution
#print axioms MSF10.fourierWeightedLaplacian
#print axioms MSF10.fourierPlancherel

/-! ## Continuation estimates -/

#print axioms MSF10.continuation_orbit_inversion
#print axioms MSF10.claim12_proved
#print axioms MSF10.continuation_spatial_derivative
#print axioms MSF10.continuation_russo_inversion
#print axioms MSF10.continuation_laplacian_product_rule
#print axioms MSF10.continuation_russo_minkowski
#print axioms MSF10.claim13_proved
#print axioms MSF10.continuation_neighbour_orbit
#print axioms MSF10.continuation_orbit_card
#print axioms MSF10.continuation_green_cauchy_schwarz
#print axioms MSF10.continuation_origin_bound
#print axioms MSF10.continuation_neighbour_bound
#print axioms MSF10.continuation_green_coordinate_mono
#print axioms MSF10.continuation_orbit_moment_formula
#print axioms MSF10.continuation_axis_bound
#print axioms MSF10.continuation_multiple_coordinates_bound
#print axioms MSF10.continuation_uniform_orbit_bound

/-! ## Bootstrap continuity and the five bins -/

#print axioms MSF10.subcriticalSharpnessInput_proved
#print axioms MSF10.claim02_proved
#print axioms MSF10.infraredBound_of_F2_le
#print axioms MSF10.bootstrap_first_exit
#print axioms MSF10.claim14_orbit_inversion_proved
#print axioms MSF10.claim14_proved
#print axioms MSF10.claim03_proved
#print axioms MSF10.claim15_proved
#print axioms MSF10.binEndpoint_five
#print axioms MSF10.binEndpoint_upper_of_infrared
#print axioms MSF10.bin_triangle_and_chi
#print axioms MSF10.claim16_of_fourier
#print axioms MSF10.critical_window_of_claim16

/-! ## Critical summability -/

#print axioms MSF10.summability_laplacian_bound
#print axioms MSF10.summability_cutoff_integral
#print axioms MSF10.summability_weighted_bound
#print axioms MSF10.summability_chi_integral
#print axioms MSF10.summability_weighted_increment
#print axioms MSF10.summability_flux_sum
#print axioms MSF10.summability_subcritical_shell
#print axioms MSF10.summability_l2_shell
#print axioms MSF10.summability_l1_cube
#print axioms MSF10.summability_exponent_at_21_div_16
#print axioms MSF10.summability_interpolation
#print axioms MSF10.claim17_proved
#print axioms MSF10.critical_tau_summable_of_continuation

/-! ## Finite-source transfer -/

#print axioms MSF10.OneSided.capacity_attained
#print axioms MSF10.OneSided.potential_lq_le
#print axioms MSF10.OneSided.potential_square_le
#print axioms MSF10.OneSided.counting_potential_le
#print axioms MSF10.OneSided.counting_potential_sup_le
#print axioms MSF10.OneSided.capacity_card_lower
#print axioms MSF10.onesided01_proved
#print axioms MSF10.critical_capacityEnergy
#print axioms MSF10.prefixSites_card
#print axioms MSF10.prefix_tauCapacity_lower
#print axioms MSF10.finiteSource_large_chi
#print axioms MSF10.finiteSource_tree_graph
#print axioms MSF10.finiteSource_clusterMass_integral
#print axioms MSF10.finiteSource_clusterMass_second_moment
#print axioms MSF10.finiteSource_flux
#print axioms MSF10.finiteSource_transfer
#print axioms MSF10.finiteSource_moment_two_powers
#print axioms MSF10.finiteSource_initialMoment
#print axioms MSF10.onesided05_proved

/-! ## Literature inputs and their projections -/

#print axioms MSF10.FitznerVanDerHofstadInput
#print axioms MSF10.FitznerVanDerHofstadInput.twoPointAsymptotic
#print axioms MSF10.FitznerVanDerHofstadInput.classicalTriangles
#print axioms MSF10.FitznerVanDerHofstadInput.nobleExpansion
#print axioms MSF10.NoBLEExpansionInput
#print axioms MSF10.NoBLEExpansionInput.finiteExpansion
#print axioms MSF10.NoBLEExpansionInput.limitExpansion
#print axioms MSF10.NoBLE.DiagramSeriesBound
#print axioms MSF10.NoBLE.DiagramBounds
#print axioms MSF10.NoBLE.DiagramBounds.positiveBounds
#print axioms MSF10.NoBLE.AgreesWithSymbols
#print axioms MSF10.NoBLEIdentificationInput
#print axioms MSF10.NoBLEIdentificationInput.initial
#print axioms MSF10.NoBLEIdentificationInput.bins
#print axioms MSF10.NoBLEIdentificationInput.initial_fourier
#print axioms MSF10.NoBLEIdentificationInput.bin_fourier
#print axioms MSF10.NoBLEIdentificationInput.initial_positiveBounds
#print axioms MSF10.NoBLEIdentificationInput.bin_positiveBounds
#print axioms MSF10.NoBLEIdentificationInput.diagramBounds
#print axioms MSF10.NoBLEIdentificationInput.positiveBounds
#print axioms MSF10.NoBLE.Coefficients.PositiveBounds.summable_mass
#print axioms MSF10.NoBLE.Coefficients.FiniteExpansion.remainders_vanish
#print axioms MSF10.NoBLE.percolationCoefficients
#print axioms MSF10.NoBLE.percolationCoefficients_pointwise
#print axioms MSF10.NoBLE.mu_bounds_subcritical
#print axioms MSF10.NoBLE.percolationCoefficients_order_summable
#print axioms MSF10.NoBLE.percolationCoefficients_finiteExpansion
#print axioms MSF10.NoBLE.percolationLeadingStep_le
#print axioms MSF10.NoBLE.percolationRemainders_le_openStep
#print axioms MSF10.NoBLE.percolationCoefficients_reflection
#print axioms MSF10.NoBLE.percolationCoefficients_order_moments
#print axioms MSF10.NoBLE.percolationCoefficients_positiveBounds_iff
#print axioms MSF10.NoBLE.cutMassFactor_gt_one
#print axioms MSF10.NoBLE.subcriticalBins_cover
#print axioms MSF10.NoBLE.percolationCoefficients_symbols_equation
#print axioms MSF10.NoBLE.percolationCoefficients_fourierEquationAt
section
open private finite_cut_expansion from MSF10.NoBLEIdentification
#print axioms finite_cut_expansion
end
#print axioms MSF10.HaraInput
#print axioms MSF10.HaraInput.markedEstimates
#print axioms MSF10.HaraInput.weightedDiagrams
#print axioms MSF10.HaraInput.momentUpdate
#print axioms MSF10.HaraInput.gaussianAsymptotic
#print axioms MSF10.BCHSSInput
#print axioms MSF10.BCHSSInput.forward
#print axioms MSF10.BCHSSInput.reverse
#print axioms MSF10.BCHSSInput.forward_sum
#print axioms MSF10.BCHSSInput.reverse_sum
#print axioms MSF10.criticalLadderBlock_forward_le
#print axioms MSF10.criticalLadderBlock_reverse_le
#print axioms MSF10.criticalLadderMass_le_of_block_bound
#print axioms MSF10.criticalLadderMass_some_le
#print axioms MSF10.criticalLadderMass_none_le
#print axioms MSF10.plainTriangle_eq_iSup_econv
#print axioms MSF10.ofReal_tau_le_plainTriangle
#print axioms MSF10.hDiagram_lt_top_of_le
#print axioms MSF10.exists_upperBound_of_criticalAsymptotic
#print axioms MSF10.normsq_pos_of_ne_zero
#print axioms MSF10.latticeNorm_pos_of_ne_zero
#print axioms MSF10.exists_lowerBound_of_criticalAsymptotic
#print axioms MSF10.meanField_of_criticalAsymptotic
#print axioms MSF10.exists_open_bond_set
#print axioms MSF10.cylinder_measure
#print axioms MSF10.tau_pos
#print axioms MSF10.meanField_proved
#print axioms MSF10.abs_coord_le_latticeNorm
#print axioms MSF10.rad_le_latticeNorm_add_one
#print axioms MSF10.abs_coord_le_rad
#print axioms MSF10.latticeNorm_le_sqrt_mul_rad
#print axioms MSF10.one_add_rad_le_two_mul
#print axioms MSF10.one_add_latticeNorm_le
#print axioms MSF10.zpow_neg_le_rad
#print axioms MSF10.zpow_neg_rad_le
#print axioms MSF10.zpow_neg_eight_le_rad
#print axioms MSF10.zpow_neg_eight_rad_le
#print axioms MSF10.meanField_dd_one
#print axioms MSF10.greenSymbol_sub_one
#print axioms MSF10.greenIntegral_layer
#print axioms MSF10.cpow_J_eq_Jpow
#print axioms MSF10.Jpow_summable
#print axioms MSF10.J_sin_sum_zero
#print axioms MSF10.J_mul_bounded_summable
#print axioms MSF10.J_cos_shift_sum
#print axioms MSF10.J_eq_zero_off_unitSteps
#print axioms MSF10.torusIntegral_finset_sum
#print axioms MSF10.torus_integrable_of_abs_le_one
#print axioms MSF10.J_le_one
#print axioms MSF10.Jpow_eq_integral
#print axioms MSF10.greenIntegral_zero_eq_Jpow
#print axioms MSF10.latticeL1_le_add_one
#print axioms MSF10.latticeL1_walk_le
#print axioms MSF10.natAbs_coord_le_latticeL1
#print axioms MSF10.natAbs_coord_le_of_walk
#print axioms MSF10.latticeL1_last_le_add
#print axioms MSF10.latticeL1_walk_tight
#print axioms MSF10.finite_walks
#print axioms MSF10.exists_step_coord
#print axioms MSF10.greenIntegral_zero_zero
#print axioms MSF10.quadratureBoundRat_lt
#print axioms MSF10.quadratureErrorBound_le_rat
#print axioms MSF10.quadratureErrorBound_lt
#print axioms MSF10.BlancRenaudieHutchcroftInput
#print axioms MSF10.BlancRenaudieHutchcroftInput.firstPivotal
#print axioms MSF10.BlancRenaudieHutchcroftInput.convergentMajorants
#print axioms MSF10.GeneralizedNoBLEInput
#print axioms MSF10.GeneralizedNoBLEInput.greenWeightIdentity
#print axioms MSF10.SubcriticalSharpnessInput
#print axioms MSF10.SubcriticalSharpnessInput.exponentialDecay

/-! ## Numeric certificate and its projections -/

#print axioms MSF10.NumericCertificate
#print axioms MSF10.NumericCertificate.Bpoly
#print axioms MSF10.NumericCertificate.initial_caps
#print axioms MSF10.tightInitialWeightCaps
#print axioms MSF10.latticeShellSup
#print axioms MSF10.NumericCertificate.initial_tight_caps
#print axioms MSF10.NumericCertificate.initial_exterior
#print axioms MSF10.NumericCertificate.edge_B
#print axioms MSF10.NumericCertificate.edge_T
#print axioms MSF10.NumericCertificate.edge_int
#print axioms MSF10.NumericCertificate.bin_1
#print axioms MSF10.NumericCertificate.bin_2
#print axioms MSF10.NumericCertificate.bin_3
#print axioms MSF10.NumericCertificate.bin_4
#print axioms MSF10.NumericCertificate.bin_5
#print axioms MSF10.NumericCertificate.classical_B
#print axioms MSF10.NumericCertificate.classical_T
#print axioms MSF10.NumericCertificate.hara_two
#print axioms MSF10.NumericCertificate.fitzner
#print axioms MSF10.NumericCertificate.green_I2_zero
#print axioms MSF10.NumericCertificate.green_I3_zero
#print axioms MSF10.NumericCertificate.green_I3_eOne
#print axioms MSF10.NumericCertificate.green_I4_zero
#print axioms MSF10.NumericCertificate.noble_initial
#print axioms MSF10.NumericCertificate.noble_bins
#print axioms MSF10.decorationLoss_lt_proved
#print axioms MSF10.exitLengthTests_proved

/-! ## Released two-point criterion -/

#print axioms MSF.Highdim.criterion_of_literature

/-! ## Invasion estimates -/

#print axioms MSF10.invasion_young
#print axioms MSF10.invasion_triangle
#print axioms MSF10.invasion_weighted_leaf
#print axioms MSF10.invasion_weighted_join
#print axioms MSF10.invasion_treeDiagram_norm
#print axioms MSF10.invasion_bk_weighted_tree
#print axioms MSF10.invasion_bk_labelled_tree_sum
#print axioms MSF10.invasion_labelled_tree_cover
#print axioms MSF10.invasion_critical_occupation
#print axioms MSF10.invasion_witness_thinning
#print axioms MSF10.invasion_intrinsic_thinning
#print axioms MSF10.invasion_occupation_of_critical
#print axioms MSF10.restrictedIntrinsicBall
#print axioms MSF10.restrictedIntrinsicArm
#print axioms MSF10.measurable_restrictedIntrinsicArm
#print axioms MSF10.invasion_intrinsic_arm_thinning
#print axioms MSF10.invasion_intrinsic_arm_near_critical
#print axioms MSF10.maxIntrinsicArmProbability
#print axioms MSF10.invasion_separated_representatives
#print axioms MSF10.invasion_separated_representatives_near_critical
#print axioms MSF10.HutchcroftIntrinsicArmInput
#print axioms MSF10.invasion_critical_arm_bound
#print axioms MSF10.invasion_separated_representatives_linear
#print axioms MSF10.invasion_critical_clusters_finite
#print axioms MSF10.invasion_weighted_representative_tail
#print axioms MSF10.invasion_truncated_weight_mass
#print axioms MSF10.invasion_capacity_of_counting_bound
#print axioms MSF10.invasion_stays_in_infiniteCluster
#print axioms MSF10.invasion_prefix_infiniteCluster_card
#print axioms MSF10.invasion_markov_tail
#print axioms MSF10.invasion_early_tail
#print axioms MSF10.invasion_capacity_tail_of_density
#print axioms MSF10.invasion_moments_of_capacity
#print axioms MSF10.invasion_prefix_density
#print axioms MSF10.invasion_capacity_tail
#print axioms MSF10.invasion_improved_moments
#print axioms MSF10.invasion_fresh_critical_cluster
#print axioms MSF10.invasion_selected_label_interval
#print axioms MSF10.invasion_light_label
#print axioms MSF10.invasion_preContact_mass
#print axioms MSF10.invasion_entrance_mass
#print axioms MSF10.invasion_entrance_convolution
#print axioms MSF10.invasion_entrance_estimates
#print axioms MSF10.invasion_square_summable
#print axioms MSF10.invasion_forest_eq_wired_of_meeting
#print axioms MSF10.Claim18Inputs
#print axioms MSF10.claim18_proved
#print axioms MSF10.invasion_entranceExponent_limit
#print axioms MSF10.invasion_rank_of_entrance
#print axioms MSF10.invasion_rank_exponent_at_21_div_16
#print axioms MSF10.invasion_square_of_rank
#print axioms MSF10.invasion_square_of_entrance
#print axioms MSF10.invasion_wired_of_cut
#print axioms MSF10.invasion_origin_edges_wired
#print axioms MSF10.invasion_prefix_separation_law
#print axioms MSF10.invasion_separation_law
#print axioms MSF10.invasion_meeting_bound_product
#print axioms MSF10.invasion_marginal_translate
#print axioms MSF10.invasion_conv_tendsto_zero
#print axioms MSF10.invasion_many_trees_of_pair_decay
#print axioms MSF10.invasion_many_trees_of_square
#print axioms MSF10.invasion_many_trees_of_meeting
#print axioms MSF10.claim18_of_invasion_estimates

/-! ## Conditional dimension-ten theorem -/

#print axioms MSF10.piInv
#print axioms MSF10.tauF
#print axioms MSF10.piInv_stationary
#print axioms MSF10.tauF_stationary
#print axioms MSF10.paperThmD10
#print axioms MSF10.ContinuationFourierHypotheses
#print axioms MSF10.NoBLE.Coefficients.fourierEquationAt_of_symbols
#print axioms MSF10.QuotientEnclosure.FourierAt
#print axioms MSF10.QuotientEnclosure.MomentBounds
#print axioms MSF10.NoBLE.initialDiagramEnclosure
#print axioms MSF10.NoBLE.binDiagramEnclosure
#print axioms MSF10.initialQuotientTable
#print axioms MSF10.binQuotientTable
#print axioms MSF10.initialQuotientEnclosure
#print axioms MSF10.binQuotientEnclosure
#print axioms MSF10.initial_fourier_of_quotient_enclosure
#print axioms MSF10.claim06_of_initial_fourier
#print axioms MSF10.bin_weight_improvements
#print axioms MSF10.bin_improvement_of_quotient_enclosure
#print axioms MSF10.continuationFourierHypotheses_of_quotient_enclosures
#print axioms MSF10.continuationFourierHypotheses_of_identification
#print axioms MSF10.classicalBarMajorant_lt
#print axioms MSF10.classicalOpenMajorant_lt
#print axioms MSF10.V_four_one_le
#print axioms MSF10.sSup_V_four_one_le
#print axioms MSF10.subcritical_power_le
#print axioms MSF10.ClassicalTriangleComparison
#print axioms MSF10.classicalBarTriangle_nonneg
#print axioms MSF10.classicalOpenTriangle_nonneg
#print axioms MSF10.classicalSmallness
#print axioms MSF10.claim19_of_comparison
#print axioms MSF10.torusIntegral_twoBond
#print axioms MSF10.fourier_Jpow_two
#print axioms MSF10.V_four_two_fourier
#print axioms MSF10.V_four_two_le
#print axioms MSF10.sSup_V_four_two_le
#print axioms MSF10.ClassicalTriangleResidual
#print axioms MSF10.V_three_zero
#print axioms MSF10.V_three_differentiableAt
#print axioms MSF10.V_three_deriv_le
#print axioms MSF10.positivePower
#print axioms MSF10.positivePower_critical
#print axioms MSF10.ofReal_cpow_le_positivePower
#print axioms MSF10.cpow_tau_critical_le
#print axioms MSF10.cpow_three_increment
#print axioms MSF10.cpow_three_critical_increment
#print axioms MSF10.greenIntegral_three_shell
#print axioms MSF10.cpow_three_le_alpha_cpow_G
#print axioms MSF10.classicalBarTriangle_eq
#print axioms MSF10.claim20_arithmetic
#print axioms MSF10.Tprime_le_one_add_B
#print axioms MSF10.claim20_geometric
#print axioms MSF10.green_conv_summable
#print axioms MSF10.cpow_three_le_alpha_cpow_G_of_square
#print axioms MSF10.greenIntegral_two_pos
#print axioms MSF10.summable_of_tsum_ne_zero
#print axioms MSF10.summable_G_square
#print axioms MSF10.classicalOpenTriangle_eq
#print axioms MSF10.greenIntegral_pos
#print axioms MSF10.conv_J_eq_sum
#print axioms MSF10.cpowG_three_eq_integral
#print axioms MSF10.sum_sin_unitSteps_zero
#print axioms MSF10.sum_cos_neighbours
#print axioms MSF10.greenCube_mul_stepSymbol
#print axioms MSF10.conv_cpowG_three_eq_integral
#print axioms MSF10.conv_cpowG_three_eq_diff
#print axioms MSF10.greenIntegral_two_nonneg
#print axioms MSF10.greenStep_le_unit
#print axioms MSF10.V_three_one_increment
#print axioms MSF10.V_three_one_le_critical
#print axioms MSF10.V_three_one_le_alpha
#print axioms MSF10.openCompare_proved
#print axioms MSF10.econv_three_green
#print axioms MSF10.claim19_proved
#print axioms MSF10.alphaCompare_proved
#print axioms MSF10.tsum_sub_right_eq
#print axioms MSF10.triangle_inner_eq
#print axioms MSF10.iSup_ofReal_eq_ofReal_sSup
#print axioms MSF10.econv_two_le_three
#print axioms MSF10.econv_two_eq_ofReal
#print axioms MSF10.econv_three_eq_ofReal
#print axioms MSF10.plainTriangle_eq_ofReal
#print axioms MSF10.econv_J_eq
#print axioms MSF10.openLast_eq
#print axioms MSF10.haraWeightedLine_zero
#print axioms MSF10.econv_econv_J_eq
#print axioms MSF10.econv_three_step
#print axioms MSF10.openTriangle_inner_eq
#print axioms MSF10.openTriangle_eq_ofReal
#print axioms MSF10.triangleProduct_le_ofReal
#print axioms MSF10.haraTriangle_zero
#print axioms MSF10.tsum_ite_zero_eq
#print axioms MSF10.tsum_ite_split
#print axioms MSF10.tsum_tsum_delete_origin_eq
#print axioms MSF10.tsum_tsum_ite_delete
#print axioms MSF10.haraTriangle_eq_ofReal
#print axioms MSF10.tau_mul_le_shift
#print axioms MSF10.hDiagram_two_le
#print axioms MSF10.claim20_closing
#print axioms MSF10.claim20_proved

/-! ## Classical lace coefficients -/

#print axioms MSF10.ClassicalLaceCoefficients
#print axioms MSF10.classicalLace_smallness
#print axioms MSF10.classicalLace_ladders
#print axioms MSF10.classicalLace_markedTriangle_lt
#print axioms MSF10.classicalLace_markedThreshold_vacuous
#print axioms MSF10.ClassicalLace.diagramMajorant
#print axioms MSF10.ClassicalLace.diagramMajorant_finite
#print axioms MSF10.ClassicalLace.pivotalCoefficient
#print axioms MSF10.ClassicalLace.pivotalRemainder
#print axioms MSF10.ClassicalLace.coefficient
#print axioms MSF10.ClassicalLace.pivotalCoefficient_symmetric
#print axioms MSF10.ClassicalLace.coefficient_symmetric
#print axioms MSF10.ClassicalLace.criticalExpansion_of_laceEquations
#print axioms MSF10.ClassicalLace.approachProbability
#print axioms MSF10.ClassicalLace.partialCoefficient
#print axioms MSF10.ClassicalLace.finite_pivotal_identity
#print axioms MSF10.ClassicalLace.pivotalRemainder_mass_le
#print axioms MSF10.ClassicalLace.criticalExpansion_of_classicalTerms
#print axioms MSF10.edgeDisjointPaths_of_twoReachable
#print axioms MSF10.ClassicalLace.middle_witness
#print axioms MSF10.ClassicalLace.initial_witness
#print axioms MSF10.ClassicalLace.terminal_witness
#print axioms MSF10.ClassicalLace.zeroth_witness
#print axioms MSF10.ClassicalLace.pivotalCoefficient_le_diagramMajorant
#print axioms MSF10.ClassicalLace.pivotalCoefficient_mass_le
#print axioms MSF10.ClassicalLace.pivotalCoefficient_total_mass_le
#print axioms MSF10.ClassicalLace.pivotalCoefficient_summable
#print axioms MSF10.ClassicalLace.pivotalCoefficient_tendsto_critical
#print axioms MSF10.ClassicalLace.pivotalCoefficient_leftContinuous
#print axioms MSF10.ClassicalLace.criticalExpansion_of_classicalSecondMoment
#print axioms MSF10.ClassicalLace.pivotalCoefficient_zero_moment
#print axioms MSF10.ClassicalLace.pivotalCoefficient_zero_decay
#print axioms MSF10.ClassicalLace.coefficient_moment_of_summed_positiveOrders
#print axioms MSF10.ClassicalLace.coefficient_secondMoment_of_summed_positiveOrders
#print axioms MSF10.ClassicalLace.markedBond_slice
#print axioms MSF10.ClassicalLace.markedEntry_slice
#print axioms MSF10.ClassicalLace.markedLoop_slice
#print axioms MSF10.ClassicalLace.pivotalCoefficient_secondMoment_positiveOrders
#print axioms MSF10.ClassicalLace.criticalCoefficient_secondMoment
#print axioms MSF10.ClassicalLace.criticalExpansion_of_classicalLace
#print axioms MSF10.ClassicalLace.criticalExpansion_moment_le_two
#print axioms MSF10.ClassicalLace.criticalExpansion_decay_le_one
#print axioms MSF10.ClassicalLace.markedParallel_sumAtGap
#print axioms MSF10.ClassicalLace.markedRectangle_sumAtGap
#print axioms MSF10.ClassicalLace.weightedSecondType_cut
#print axioms MSF10.ClassicalLace.secondType_zero_of_firstLeg_nonzero
#print axioms MSF10.ClassicalLace.twoMarkedBond_mass
#print axioms MSF10.ClassicalLace.twoMarkedRectangle_mass
#print axioms MSF10.ClassicalLace.twoMarkedEntry_mass
#print axioms MSF10.ClassicalLace.erasedBond_pointwise
#print axioms MSF10.ClassicalLace.erasedRectangle_pointwise
#print axioms MSF10.ClassicalLace.consecutiveErasedBonds_rectangle_pointwise
#print axioms MSF10.ClassicalLace.erasedBond_rectangle_row_eq_top
#print axioms MSF10.ClassicalLace.erasedSecondType_row_eq_top
#print axioms MSF10.ClassicalLace.erasedSecondTypeCut_le
#print axioms MSF10.ClassicalLace.erasedSecondType_constant_finite
#print axioms MSF10.ClassicalLace.erasedSecondType_pointwise
#print axioms MSF10.ClassicalLace.separatedSecondTypeRectangle_mass
#print axioms MSF10.HaraCertifiedInput
#print axioms MSF10.HaraCertifiedInput.markedEstimatesAtCertifiedRatio
#print axioms MSF10.classicalLaceCoefficients_of_certified_marks
#print axioms MSF10.main_of_hypotheses
#check MSF10.main_of_hypotheses

/-! ## Nine-step bond-avoiding walk count -/

#print axioms MSF10.BondCount.walks_finite
#print axioms MSF10.BondCount.sum_displacements
#print axioms MSF10.BondCount.exists_step_perm
#print axioms MSF10.BondCount.stepPerm_spec
#print axioms MSF10.BondCount.prefixWalk_succ
#print axioms MSF10.BondCount.permWalk_step
#print axioms MSF10.BondCount.walkEquivPerm
#print axioms MSF10.claim25_bondAvoidingCount

/-! ## Claim 21 spatial estimates -/

#print axioms MSF10.critical_tau_square_summable_of_continuation
#print axioms MSF10.claim21_moment_iteration
#print axioms MSF10.claim21_pointwise_decay
#print axioms MSF10.claim21_moments

/-! ## Claim 21 Fourier estimates and critical asymptotic -/

#print axioms MSF10.claim21_regularity
#print axioms MSF10.claim21_kernel_weak_six
#print axioms MSF10.claim21_asymptotic_of_coordinate_decay
#print axioms MSF10.claim21_quotient_weak_six
#print axioms MSF10.claim21_criticalAsymptotic
#print axioms MSF10.claim21_no_analytic_cutoff
#print axioms MSF10.claim21_periodic_cutoff
#print axioms MSF10.claim21_cutoff_error_bound
#print axioms MSF10.claim21_quotient_weak_six_with_cutoff
#print axioms MSF10.claim21_disconnection_of_criterion

/-! ## Green integral representation -/

#print axioms MSF10.greenIntegral_bessel
