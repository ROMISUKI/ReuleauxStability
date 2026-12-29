import Formalization.ReuleauxStability
import Lean.Util.CollectAxioms

/-! Reuleaux stability: checked statements and kernel dependency audit.

Numbered results in `ReuleauxStability/07_final/reuleaux.tex`:
* 1.1 (81): `theorem_1_1`, `pentagon_infima`; (inverse): `inverse_expansion`.
* 2.1 (173): `lemma_2_1`, `all_sectors_iff`, `consecutive_nodes`.
* 3.1 (262): `theorem_3_1`, `angular_pentagons`.
* 4.1 (389): `lemma_4_1`, `layer_data_local`; see `LayerData`.
* 4.2 (428): `lemma_4_2_local`, `adjacent_endpoint_bound`; see `stripQuotient`.
* 5.1 (501): `density_profile` (functions), `sharp_profile` (measures).
* 5.2 (560): `theorem_5_2`, `matched_selection`; see `Selected`, `LayerLimit`.
* 5.3 (628): `angular_corollary_5_3`, `matched_angular_criteria`.
* 7.1 (807): `proposition_7_1`, `threefold_measures`.

Additional conclusions:
* (72, 705): `interior_contrast`, `split_pentagon`, `split_gain`.
* (95): `budget_maximum`, `inverse_expansion`.
* (361–364): `two_normal_heptagons`, `comparable_insertion_loss`,
  `strict_loss_iff_comparable`, `smaller_insertion_sharp`, `two_insertions_iff`.
  The two sites are fixed and distinct modulo π (line 171). Each band
  has positive length twice its parameter. Comparability is two-sided.
* (581–609): `eventual_profile_truncation` (`trunc`), `brace_ordered`,
  `bounded_limiting_layers`, `limiting_profile_bound`. The pairings of
  the six layers at the three switches are (0,5), (2,1), (4,3).
* (641–677): `retain_part`, `tailgain`, `tail_loss`. The last bound
  uses only the total retained weight and allows oscillating shares.
* (761, 777): `invisible_layer`, `endpoint_excluded`, `single_radius_counterexample`.
* (844): `inradius_expansion`, `split_inradius`, `insertion_inradius`.

The second-order bound uses a finite-scale truncation in `CubicBound`.
`ProfileSum` also derives the profile-dependent upper bound from the
two limiting lemmas in §4. The final command checks the transitive
dependencies of private and generated declarations.
-/

-- §2: support coordinates, the full isometry group, and matching
#check Reuleaux.hausdorff_support
#print axioms Reuleaux.hausdorff_support
#check Reuleaux.hausdorff_angular
#print axioms Reuleaux.hausdorff_angular
#check Reuleaux.UnitWidth.antipodal
#print axioms Reuleaux.UnitWidth.antipodal
#check Reuleaux.UnitWidth.angular_deriv
#print axioms Reuleaux.UnitWidth.angular_deriv
#check Reuleaux.UnitWidth.derivative_lipschitz
#print axioms Reuleaux.UnitWidth.derivative_lipschitz
#check Reuleaux.UnitWidth.radius_bounds
#print axioms Reuleaux.UnitWidth.radius_bounds
#check Reuleaux.triangle_width
#print axioms Reuleaux.triangle_width
#check Reuleaux.equilateral
#print axioms Reuleaux.equilateral
#check Reuleaux.H_sector
#print axioms Reuleaux.H_sector
#check Reuleaux.best_motion
#print axioms Reuleaux.best_motion
#check Reuleaux.orbit_min
#print axioms Reuleaux.orbit_min
#check Reuleaux.d_min
#print axioms Reuleaux.d_min
#check Reuleaux.d_zero_iff
#print axioms Reuleaux.d_zero_iff
#check Reuleaux.orbit_lipschitz
#print axioms Reuleaux.orbit_lipschitz
#check Reuleaux.matching
#print axioms Reuleaux.matching
#check Reuleaux.small_matching
#print axioms Reuleaux.small_matching
#check Reuleaux.nodal_parameters
#print axioms Reuleaux.nodal_parameters
#check Reuleaux.oscillator_interp
#print axioms Reuleaux.oscillator_interp
#check Reuleaux.tangent_iff
#print axioms Reuleaux.tangent_iff
#check Reuleaux.lemma_2_1_space
#print axioms Reuleaux.lemma_2_1_space
#check Reuleaux.all_sectors_iff
#print axioms Reuleaux.all_sectors_iff
#check Reuleaux.free_nodes
#print axioms Reuleaux.free_nodes
#check Reuleaux.consecutive_nodes
#print axioms Reuleaux.consecutive_nodes
#check Reuleaux.Nodes.vanish
#print axioms Reuleaux.Nodes.vanish
#check Reuleaux.uniformError_max
#print axioms Reuleaux.uniformError_max
#check Reuleaux.tangentDistance_eq
#print axioms Reuleaux.tangentDistance_eq
#check Reuleaux.lemma_2_1
#print axioms Reuleaux.lemma_2_1
#check Reuleaux.linearization
#print axioms Reuleaux.linearization
#check Reuleaux.copies
#print axioms Reuleaux.copies
#check Reuleaux.tangent_remainder
#print axioms Reuleaux.tangent_remainder
#check Reuleaux.fixed_fit
#print axioms Reuleaux.fixed_fit
#check Reuleaux.fixed_linearization
#print axioms Reuleaux.fixed_linearization
#check Reuleaux.matched_equations
#print axioms Reuleaux.matched_equations
#check Reuleaux.green_representation
#print axioms Reuleaux.green_representation
#check Reuleaux.curvature_measures
#print axioms Reuleaux.curvature_measures
#check Reuleaux.green_realization
#print axioms Reuleaux.green_realization
#check Reuleaux.green_injective
#print axioms Reuleaux.green_injective
#check Reuleaux.Realizes.measures
#print axioms Reuleaux.Realizes.measures
#check Reuleaux.realize_measures
#print axioms Reuleaux.realize_measures
#check Reuleaux.Realizes.identities
#print axioms Reuleaux.Realizes.identities
#check Reuleaux.green_fit
#print axioms Reuleaux.green_fit
#check Reuleaux.integral_v
#print axioms Reuleaux.integral_v
#check Reuleaux.green_equality
#print axioms Reuleaux.green_equality
#check Reuleaux.mass_sqrt
#print axioms Reuleaux.mass_sqrt
#check Reuleaux.Q_uniform
#print axioms Reuleaux.Q_uniform
#check Reuleaux.actual_mass_bound
#print axioms Reuleaux.actual_mass_bound
#check Reuleaux.matched_dist_bound
#print axioms Reuleaux.matched_dist_bound
#check Reuleaux.section_graphs
#print axioms Reuleaux.section_graphs
#check Reuleaux.vertical_area
#print axioms Reuleaux.vertical_area
#check Reuleaux.area_formula
#print axioms Reuleaux.area_formula
#check Reuleaux.moved_area
#print axioms Reuleaux.moved_area
#check Reuleaux.area_excess
#print axioms Reuleaux.area_excess
#check Reuleaux.triangle_area
#print axioms Reuleaux.triangle_area
#check Reuleaux.blaschke_lebesgue
#print axioms Reuleaux.blaschke_lebesgue
#check Reuleaux.area_minimum
#print axioms Reuleaux.area_minimum

-- Existence and compactness for §1
#check Reuleaux.mixed_symm
#print axioms Reuleaux.mixed_symm
#check Reuleaux.excess_dist
#print axioms Reuleaux.excess_dist
#check Reuleaux.normalize_body
#print axioms Reuleaux.normalize_body
#check Reuleaux.compact_representatives
#print axioms Reuleaux.compact_representatives
#check Reuleaux.level_minimum
#print axioms Reuleaux.level_minimum
#check Reuleaux.small_levels
#print axioms Reuleaux.small_levels
#check Reuleaux.budget_maximum
#print axioms Reuleaux.budget_maximum
#check Reuleaux.small_excess_small_distance
#print axioms Reuleaux.small_excess_small_distance
#check Reuleaux.inverse_tends_zero
#print axioms Reuleaux.inverse_tends_zero
#check Reuleaux.ratio_sandwich
#print axioms Reuleaux.ratio_sandwich
#check Reuleaux.leading_asymptotics
#print axioms Reuleaux.leading_asymptotics
#check Reuleaux.leading_inverse
#print axioms Reuleaux.leading_inverse
#check Reuleaux.sharp_side
#print axioms Reuleaux.sharp_side
#check Reuleaux.sharp_ratio_side
#print axioms Reuleaux.sharp_ratio_side
#check Reuleaux.area_expansion
#print axioms Reuleaux.area_expansion
#check Reuleaux.ratio_expansion
#print axioms Reuleaux.ratio_expansion
#check Reuleaux.theorem_1_1
#print axioms Reuleaux.theorem_1_1
#check Reuleaux.inverse_expansion
#print axioms Reuleaux.inverse_expansion

-- §§3–4: the fit of one or two kernels and estimates for arbitrary sectors
#check Reuleaux.single_kernel
#print axioms Reuleaux.single_kernel
#check Reuleaux.residual_slope
#print axioms Reuleaux.residual_slope
#check Reuleaux.pair_same
#print axioms Reuleaux.pair_same
#check Reuleaux.pair_adjacent
#print axioms Reuleaux.pair_adjacent
#check Reuleaux.green_bound
#print axioms Reuleaux.green_bound
#check Reuleaux.actual_linear_bound
#print axioms Reuleaux.actual_linear_bound
#check Reuleaux.linearized_lower_bound
#print axioms Reuleaux.linearized_lower_bound
#check Reuleaux.common_depth
#print axioms Reuleaux.common_depth
#check Reuleaux.quantitative_lower
#print axioms Reuleaux.quantitative_lower
#check Reuleaux.ratio_lower
#print axioms Reuleaux.ratio_lower
#check Reuleaux.first_liminf
#print axioms Reuleaux.first_liminf
#check Reuleaux.concentration_necessary
#print axioms Reuleaux.concentration_necessary
#check Reuleaux.concentration_sufficient
#print axioms Reuleaux.concentration_sufficient
#check Reuleaux.fit_concentration
#print axioms Reuleaux.fit_concentration
#check Reuleaux.matched_limits
#print axioms Reuleaux.matched_limits
#check Reuleaux.matched_extremizers
#print axioms Reuleaux.matched_extremizers
#check Reuleaux.first_order_iff
#print axioms Reuleaux.first_order_iff
#check Reuleaux.first_order_extremizers
#print axioms Reuleaux.first_order_extremizers
#check Reuleaux.insert_band
#print axioms Reuleaux.insert_band
#check Reuleaux.inserted_pentagon
#print axioms Reuleaux.inserted_pentagon
#check Reuleaux.inserted_family
#print axioms Reuleaux.inserted_family
#check Reuleaux.inserted_mass
#print axioms Reuleaux.inserted_mass
#check Reuleaux.inserted_distance
#print axioms Reuleaux.inserted_distance
#check Reuleaux.InsertedAt.node_bound
#print axioms Reuleaux.InsertedAt.node_bound
#check Reuleaux.inserted_not_sharp
#print axioms Reuleaux.inserted_not_sharp
#check Reuleaux.interior_contrast
#print axioms Reuleaux.interior_contrast
#check Reuleaux.first_sector_realization
#print axioms Reuleaux.first_sector_realization
#check Reuleaux.all_directions
#print axioms Reuleaux.all_directions
#check Reuleaux.angular_probability
#print axioms Reuleaux.angular_probability
#check Reuleaux.angular_support
#print axioms Reuleaux.angular_support
#check Reuleaux.angular_charts
#print axioms Reuleaux.angular_charts
#check Reuleaux.angular_minimum
#print axioms Reuleaux.angular_minimum
#check Reuleaux.theorem_3_1
#print axioms Reuleaux.theorem_3_1
#check Reuleaux.angular_pentagons
#print axioms Reuleaux.angular_pentagons

-- §3, two interior normals: solve the three equations and count the arcs.
#check Reuleaux.close_three
#print axioms Reuleaux.close_three
#check Reuleaux.same_sector_seven
#print axioms Reuleaux.same_sector_seven
#check Reuleaux.next_sector_seven
#print axioms Reuleaux.next_sector_seven
#check Reuleaux.interior_normal_of_angle
#print axioms Reuleaux.interior_normal_of_angle
#check Reuleaux.insert_two
#print axioms Reuleaux.insert_two
#check Reuleaux.TwoInserted.matching
#print axioms Reuleaux.TwoInserted.matching
#check Reuleaux.InteriorNormal.weight_limit
#print axioms Reuleaux.InteriorNormal.weight_limit
#check Reuleaux.TwoInserted.weight_bounds
#print axioms Reuleaux.TwoInserted.weight_bounds
#check Reuleaux.two_direction_estimate
#print axioms Reuleaux.two_direction_estimate
#check Reuleaux.TwoInserted.fraction_bounds
#print axioms Reuleaux.TwoInserted.fraction_bounds
#check Reuleaux.two_insertions_small
#print axioms Reuleaux.two_insertions_small
#check Reuleaux.two_insertions_iff
#print axioms Reuleaux.two_insertions_iff
#check Reuleaux.smaller_insertion_sharp
#print axioms Reuleaux.smaller_insertion_sharp
#check Reuleaux.Small.strict_loss
#print axioms Reuleaux.Small.strict_loss
#check Reuleaux.comparable_insertion_loss
#print axioms Reuleaux.comparable_insertion_loss
#check Reuleaux.comparable_insertion_liminf
#print axioms Reuleaux.comparable_insertion_liminf
#check Reuleaux.strict_loss_iff_comparable
#print axioms Reuleaux.strict_loss_iff_comparable
#check Reuleaux.two_normal_heptagons
#print axioms Reuleaux.two_normal_heptagons

#check Reuleaux.halves_interaction
#print axioms Reuleaux.halves_interaction
#check Reuleaux.node_balance
#print axioms Reuleaux.node_balance
#check Reuleaux.cut_exists
#print axioms Reuleaux.cut_exists
#check Reuleaux.Cut.reserve
#print axioms Reuleaux.Cut.reserve
#check Reuleaux.reduction_B
#print axioms Reuleaux.reduction_B
#check Reuleaux.adjacent_layers
#print axioms Reuleaux.adjacent_layers
#check Reuleaux.outward_density
#print axioms Reuleaux.outward_density
#check Reuleaux.six_curvature_densities
#print axioms Reuleaux.six_curvature_densities
#check Reuleaux.weak_subsequence
#print axioms Reuleaux.weak_subsequence
#check Reuleaux.LocalLayer.P_limit
#print axioms Reuleaux.LocalLayer.P_limit
#check Reuleaux.LocalLayer.J_limit
#print axioms Reuleaux.LocalLayer.J_limit
#check Reuleaux.TightLayer.mass_tendsto
#print axioms Reuleaux.TightLayer.mass_tendsto
#check Reuleaux.energy_formula
#print axioms Reuleaux.energy_formula
#check Reuleaux.TightLayer.energy
#print axioms Reuleaux.TightLayer.energy
#check Reuleaux.TightLayer.green_energy
#print axioms Reuleaux.TightLayer.green_energy
#check Reuleaux.layer_data
#print axioms Reuleaux.layer_data
#check Reuleaux.Small.d_zero
#print axioms Reuleaux.Small.d_zero
#check Reuleaux.Small.scale
#print axioms Reuleaux.Small.scale
#check Reuleaux.matched_compactness
#print axioms Reuleaux.matched_compactness
#check Reuleaux.lemma_4_1
#print axioms Reuleaux.lemma_4_1
#check Reuleaux.endpoint_exists
#print axioms Reuleaux.endpoint_exists
#check Reuleaux.strip_interior
#print axioms Reuleaux.strip_interior
#check Reuleaux.lemma_4_2
#print axioms Reuleaux.lemma_4_2
#check Reuleaux.WeakStar.local_tests
#print axioms Reuleaux.WeakStar.local_tests
#check Reuleaux.LocalWeakStar.global_tests
#print axioms Reuleaux.LocalWeakStar.global_tests
#check Reuleaux.layer_data_local
#print axioms Reuleaux.layer_data_local
#check Reuleaux.truncated_endpoint_iff
#print axioms Reuleaux.truncated_endpoint_iff
#check Reuleaux.lemma_4_2_local
#print axioms Reuleaux.lemma_4_2_local
#check Reuleaux.adjacent_endpoint_bound
#print axioms Reuleaux.adjacent_endpoint_bound

-- §5: the profile inequality, selection and the necessary and sufficient tail condition
#check Reuleaux.profile_bound
#print axioms Reuleaux.profile_bound
#check Reuleaux.quantile_bound
#print axioms Reuleaux.quantile_bound
#check Reuleaux.transport_exists
#print axioms Reuleaux.transport_exists
#check Reuleaux.ordered_min_integral
#print axioms Reuleaux.ordered_min_integral
#check Reuleaux.bounded_layer
#print axioms Reuleaux.bounded_layer
#check Reuleaux.sharp_profile_cap
#print axioms Reuleaux.sharp_profile_cap
#check Reuleaux.sharp_profile
#print axioms Reuleaux.sharp_profile
#check Reuleaux.Density.integrate
#print axioms Reuleaux.Density.integrate
#check Reuleaux.density_profile
#print axioms Reuleaux.density_profile
#check Reuleaux.fit_three_nodes
#print axioms Reuleaux.fit_three_nodes
#check Reuleaux.adj_truncate
#print axioms Reuleaux.adj_truncate
#check Reuleaux.truncation_finite
#print axioms Reuleaux.truncation_finite
#check Reuleaux.LayerConvergence.node_terms
#print axioms Reuleaux.LayerConvergence.node_terms
#check Reuleaux.profile_truncation
#print axioms Reuleaux.profile_truncation
#check Reuleaux.eventual_profile_truncation
#print axioms Reuleaux.eventual_profile_truncation
#check Reuleaux.endpoint_second
#print axioms Reuleaux.endpoint_second
#check Reuleaux.B_lower
#print axioms Reuleaux.B_lower
#check Reuleaux.brace_ordered
#print axioms Reuleaux.brace_ordered
#check Reuleaux.brace_cross
#print axioms Reuleaux.brace_cross
#check Reuleaux.bounded_limiting_layers
#print axioms Reuleaux.bounded_limiting_layers
#check Reuleaux.nodeTerm.full
#print axioms Reuleaux.nodeTerm.full
#check Reuleaux.profile_coefficient_bound
#print axioms Reuleaux.profile_coefficient_bound
#check Reuleaux.limiting_profile_bound
#print axioms Reuleaux.limiting_profile_bound
#check Reuleaux.profile_gap
#print axioms Reuleaux.profile_gap
#check Reuleaux.layer_comparison
#print axioms Reuleaux.layer_comparison
#check Reuleaux.node_bound
#print axioms Reuleaux.node_bound
#check Reuleaux.scale_exists
#print axioms Reuleaux.scale_exists
#check Reuleaux.cubic_bound
#print axioms Reuleaux.cubic_bound
#check Reuleaux.cubic_gap
#print axioms Reuleaux.cubic_gap
#check Reuleaux.universal_gain
#print axioms Reuleaux.universal_gain
#check Reuleaux.second_limsup
#print axioms Reuleaux.second_limsup
#check Reuleaux.saturation
#print axioms Reuleaux.saturation
#check Reuleaux.outward_error
#print axioms Reuleaux.outward_error
#check Reuleaux.outward_moment
#print axioms Reuleaux.outward_moment
#check Reuleaux.Small.ratio
#print axioms Reuleaux.Small.ratio
#check Reuleaux.matched_selection
#print axioms Reuleaux.matched_selection
#check Reuleaux.theorem_5_2
#print axioms Reuleaux.theorem_5_2
#check Reuleaux.Small.chosen
#print axioms Reuleaux.Small.chosen
#check Reuleaux.tail_test
#print axioms Reuleaux.tail_test
#check Reuleaux.tail_penalty
#print axioms Reuleaux.tail_penalty
#check Reuleaux.distant_kernel
#print axioms Reuleaux.distant_kernel
#check Reuleaux.distant_potential
#print axioms Reuleaux.distant_potential
#check Reuleaux.retained_fit
#print axioms Reuleaux.retained_fit
#check Reuleaux.retain_part
#print axioms Reuleaux.retain_part
#check Reuleaux.retained_finite
#print axioms Reuleaux.retained_finite
#check Reuleaux.tailgain
#print axioms Reuleaux.tailgain
#check Reuleaux.fit_submeasure
#print axioms Reuleaux.fit_submeasure
#check Reuleaux.Retained.transfer
#print axioms Reuleaux.Retained.transfer
#check Reuleaux.tail_loss_finite
#print axioms Reuleaux.tail_loss_finite
#check Reuleaux.tail_loss
#print axioms Reuleaux.tail_loss
#check Reuleaux.matched_tails
#print axioms Reuleaux.matched_tails
#check Reuleaux.corollary_5_3
#print axioms Reuleaux.corollary_5_3
#check Reuleaux.switch_tails
#print axioms Reuleaux.switch_tails
#check Reuleaux.angular_corollary_5_3
#print axioms Reuleaux.angular_corollary_5_3
#check Reuleaux.matched_angular_criteria
#print axioms Reuleaux.matched_angular_criteria

-- §6: actual split-switch examples, with the fourth-order error bounds
#check Reuleaux.compensation
#print axioms Reuleaux.compensation
#check Reuleaux.strips_matched
#print axioms Reuleaux.strips_matched
#check Reuleaux.split_measures
#print axioms Reuleaux.split_measures
#check Reuleaux.compensation_expansion
#print axioms Reuleaux.compensation_expansion
#check Reuleaux.box_weight_expansion
#print axioms Reuleaux.box_weight_expansion
#check Reuleaux.box_interaction_expansion
#print axioms Reuleaux.box_interaction_expansion
#check Reuleaux.split_continuous
#print axioms Reuleaux.split_continuous
#check Reuleaux.split_zero
#print axioms Reuleaux.split_zero
#check Reuleaux.split_levels
#print axioms Reuleaux.split_levels
#check Reuleaux.trace_frontier
#print axioms Reuleaux.trace_frontier
#check Reuleaux.Trace.opposite
#print axioms Reuleaux.Trace.opposite
#check Reuleaux.split_arcs
#print axioms Reuleaux.split_arcs
#check Reuleaux.split_pentagon
#print axioms Reuleaux.split_pentagon
#check Reuleaux.split_linear
#print axioms Reuleaux.split_linear
#check Reuleaux.split_distance_estimate
#print axioms Reuleaux.split_distance_estimate
#check Reuleaux.split_mass_expansion
#print axioms Reuleaux.split_mass_expansion
#check Reuleaux.split_loss_expansion
#print axioms Reuleaux.split_loss_expansion
#check Reuleaux.split_area_expansion
#print axioms Reuleaux.split_area_expansion
#check Reuleaux.split_distance_expansion
#print axioms Reuleaux.split_distance_expansion
#check Reuleaux.split_deficit_expansion
#print axioms Reuleaux.split_deficit_expansion
#check Reuleaux.split_mass_limit
#print axioms Reuleaux.split_mass_limit
#check Reuleaux.split_distance_limit
#print axioms Reuleaux.split_distance_limit
#check Reuleaux.split_deficit_limit
#print axioms Reuleaux.split_deficit_limit
#check Reuleaux.split_gain
#print axioms Reuleaux.split_gain
#check Reuleaux.parameter_spec
#print axioms Reuleaux.parameter_spec
#check Reuleaux.parameter_asymptotic
#print axioms Reuleaux.parameter_asymptotic
#check Reuleaux.sharp_competitor
#print axioms Reuleaux.sharp_competitor
#check Reuleaux.sharp_pentagons
#print axioms Reuleaux.sharp_pentagons
#check Reuleaux.pentagon_ratio
#print axioms Reuleaux.pentagon_ratio
#check Reuleaux.pentagon_infima
#print axioms Reuleaux.pentagon_infima
#check Reuleaux.split_small
#print axioms Reuleaux.split_small
#check Reuleaux.split_selected
#print axioms Reuleaux.split_selected
#check Reuleaux.split_concentration
#print axioms Reuleaux.split_concentration

-- §6: the third layer and the necessity of the radius quantifier
#check Reuleaux.ExtraData.closure
#print axioms Reuleaux.ExtraData.closure
#check Reuleaux.ExtraData.measures
#print axioms Reuleaux.ExtraData.measures
#check Reuleaux.ExtraFamily.mass_limit
#print axioms Reuleaux.ExtraFamily.mass_limit
#check Reuleaux.ExtraFamily.distance
#print axioms Reuleaux.ExtraFamily.distance
#check Reuleaux.filled_selection
#print axioms Reuleaux.filled_selection
#check Reuleaux.ExtraFamily.selected
#print axioms Reuleaux.ExtraFamily.selected
#check Reuleaux.invisible_compensation
#print axioms Reuleaux.invisible_compensation
#check Reuleaux.invisible_heptagon
#print axioms Reuleaux.invisible_heptagon
#check Reuleaux.third_limit
#print axioms Reuleaux.third_limit
#check Reuleaux.third_interaction_bound
#print axioms Reuleaux.third_interaction_bound
#check Reuleaux.invisible_distance
#print axioms Reuleaux.invisible_distance
#check Reuleaux.invisible_tail
#print axioms Reuleaux.invisible_tail
#check Reuleaux.invisible_tail_failure
#print axioms Reuleaux.invisible_tail_failure
#check Reuleaux.invisible_gain
#print axioms Reuleaux.invisible_gain
#check Reuleaux.invisible_layer
#print axioms Reuleaux.invisible_layer
#check Reuleaux.split_scale_gap
#print axioms Reuleaux.split_scale_gap
#check Reuleaux.split_scale_expansion
#print axioms Reuleaux.split_scale_expansion
#check Reuleaux.split_endpoint_tail
#print axioms Reuleaux.split_endpoint_tail
#check Reuleaux.endpoint_excluded
#print axioms Reuleaux.endpoint_excluded
#check Reuleaux.side_estimates
#print axioms Reuleaux.side_estimates
#check Reuleaux.side_compensation
#print axioms Reuleaux.side_compensation
#check Reuleaux.side_weight
#print axioms Reuleaux.side_weight
#check Reuleaux.single_radius_insufficient
#print axioms Reuleaux.single_radius_insufficient
#check Reuleaux.side_tail_failure
#print axioms Reuleaux.side_tail_failure
#check Reuleaux.side_not_sharp
#print axioms Reuleaux.side_not_sharp
#check Reuleaux.single_radius_counterexample
#print axioms Reuleaux.single_radius_counterexample

-- §7: three equal sectors
#check Reuleaux.threefold_exact
#print axioms Reuleaux.threefold_exact
#check Reuleaux.threefold_bound
#print axioms Reuleaux.threefold_bound
#check Reuleaux.area_tangent_bound
#print axioms Reuleaux.area_tangent_bound
#check Reuleaux.global_upper
#print axioms Reuleaux.global_upper
#check Reuleaux.upper_sharp
#print axioms Reuleaux.upper_sharp
#check Reuleaux.threefold_dist
#print axioms Reuleaux.threefold_dist
#check Reuleaux.threefold_lower
#print axioms Reuleaux.threefold_lower
#check Reuleaux.threefold_liminf
#print axioms Reuleaux.threefold_liminf
#check Reuleaux.center_distance
#print axioms Reuleaux.center_distance
#check Reuleaux.threefold_sharp
#print axioms Reuleaux.threefold_sharp
#check Reuleaux.ends_exact
#print axioms Reuleaux.ends_exact
#check Reuleaux.ends_sharp
#print axioms Reuleaux.ends_sharp
#check Reuleaux.threefold_measures
#print axioms Reuleaux.threefold_measures
#check Reuleaux.proposition_7_1
#print axioms Reuleaux.proposition_7_1

-- §7: inradius formula and the two different limits
#check Reuleaux.inball_iff_support
#print axioms Reuleaux.inball_iff_support
#check Reuleaux.midpoint_drop
#print axioms Reuleaux.midpoint_drop
#check Reuleaux.inradius_bounds
#print axioms Reuleaux.inradius_bounds
#check Reuleaux.triangle_inradius
#print axioms Reuleaux.triangle_inradius
#check Reuleaux.inradius_expansion
#print axioms Reuleaux.inradius_expansion
#check Reuleaux.split_inradius
#print axioms Reuleaux.split_inradius
#check Reuleaux.insertion_inradius
#print axioms Reuleaux.insertion_inradius

open Lean Elab Command

-- Select by defining module so private names and generated helpers are included.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root := `Formalization.ReuleauxStability
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for i in *...env.header.moduleNames.size do
    let mod := env.header.moduleNames[i]!
    unless root.isPrefixOf mod do continue
    modules := modules + 1
    for name in env.header.moduleData[i]!.constNames do
      decls := decls + 1
      let some info := env.find? name
        | throwError "{mod}: cannot inspect declaration {name}"
      if let .thmInfo _ := info then proofs := proofs + 1
      for dep in (← liftCoreM <| collectAxioms name) do
        unless allowed.contains dep do
          throwError "{mod}: {name} depends on unexpected axiom {dep}"
  if proofs == 0 then throwError "No Reuleaux stability theorems found"
  logInfo m!"Reuleaux audit passed: {modules} modules, {decls} declarations, {proofs} theorem declarations (including generated helpers)."
