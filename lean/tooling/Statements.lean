import Posture

/-!
# Statement-only inspection

Prints the elaborated types of the headline results, never proof bodies. Use it to review what
the Lean statements say against the paper: hypotheses, quantifier order, the measure classes.
Run from `lean/` with `lake env lean tooling/Statements.lean`. Not part of any library target.

The first group is the Comparator contract (`comparator.json`). The later groups contain
additional Section 4 statements and Section 2 on the simplex boundary, checked by the build
and the axiom audit of `make lean`.
-/

open Posture

set_option pp.unicode.fun true

/-! ### The Comparator contract: general Laguerre theory and the abstract Section 4 -/

#check @Laguerre.exists_eq_add_const_of_le_cellVolumes
#check @Laguerre.exists_isMaxOn_dual_of_smul_invariant
#check @Laguerre.exists_eq_add_const_of_isMaxOn
#check @Laguerre.smul_eq_of_isMaxOn
#check @Balanced.tendsto_of_sizes
#check @Balanced.tendsto_neg_log_sum_exp_div
#check @Balanced.lintegral_mul_softCell_le
#check @Balanced.eventually_lintegral_mul_softCell_le_exp

/-! ### Further general Laguerre criteria -/

#check @Laguerre.nullTies_of_measure_levelSet_eq_zero
#check @Laguerre.exists_cellVolumes_eq_of_measure_levelSet_eq_zero
#check @Laguerre.isMaxOn_dual_of_partition
#check @Laguerre.not_nullTies_of_isMaxOn

/-! ### Exposed controls and sparse min-plus basis changes -/

#check @Laguerre.weight_sub_lt_of_isMaxOn_of_sourceControl
#check @Laguerre.disjoint_cell_of_isMaxOn_of_sourceControl
#check @Laguerre.MinPlus.contact_set_eq_iUnion
#check @Laguerre.MinPlus.envelope_eq_of_strictMatching
#check @Laguerre.MinPlus.cell_eq_of_strictMatching

/-! ### Exact volume barriers and the original monomial criterion -/

#check @Laguerre.strict_bounds_of_isMaxOn_of_volume_barriers
#check @Laguerre.MinPlus.exists_cellVolumes_eq_of_volume_barriers
#check @Laguerre.isMaxOn_merged_of_isMaxOn_wall
#check @Laguerre.weight_sub_lt_of_isMaxOn_of_reduced_volume_barriers
#check @Laguerre.nullTies_iff_strictNormalForm_of_isMaxOn
#check @Laguerre.nullTies_of_isMaxOn_of_normalForm_volume_barriers
#check @Laguerre.measure_face_le_sum_fixed_targets_of_nullTies_of_isMaxOn
#check @Laguerre.not_nullTies_of_normalForm_capacity

/-! ### Section 4: full balance, correlations and orthogonality -/

#check @Balanced.integral_softCell_eq_inv_card
#check @Balanced.lintegral_softCell_eq_inv_card
#check @Balanced.norm_correlationMatrix_le
#check @Balanced.enorm_correlationMatrix_le
#check @Balanced.tendsto_correlationMatrix_of_softCells
#check @Balanced.tendsto_weights_and_correlationMatrix_of_sizes

/-! ### Analytic bounds for denominator remainders -/

#check @Balanced.inv_add_sub_geom_sum
#check @Balanced.norm_card_integral_mul_normalized_gram_le
#check @Balanced.norm_card_integral_pow_mul_normalized_gram_le

/-! ### Absolute overlaps and finite-order feedback at a sharp prescribed scale -/

#check @Balanced.card_integral_sqrt_mul_softCell_le_of_domination
#check @Balanced.card_integral_sqrt_mul_softCell_le_of_single_site
#check @Balanced.norm_gramIntegrand_div_single_diag_le
#check @Balanced.norm_card_integral_mul_gram_div_single_diag_le
#check @Balanced.norm_card_integral_pow_mul_normalized_gram_le_overlap
#check @Balanced.norm_card_integral_pow_normalized_gram_le_of_domination
#check @Balanced.tendsto_scaled_normalized_gram_remainder

/-! ### Transverse phase kernel and the conditional midpoint source coefficient -/

#check @Balanced.strictAntiOn_transverseKernel
#check @Balanced.transverseKernel_pair_neg
#check @Balanced.transverseKernel_one_half
#check @Balanced.integral_exp_neg_mul_abs
#check @Balanced.tendsto_integral_of_binomial_phase_profile
#check @Balanced.tendsto_quartic_midpoint_source

/-! ### Complex ray amplitudes and correlation exponents -/

#check @Balanced.softCellMean
#check @Balanced.gram_ratio_div_eq_of_compensated_identity
#check @Balanced.integrable_mul_softCell_of_domination
#check @Balanced.eventually_norm_sum_softCellMean_le_exp
#check @Balanced.ray_asymptotics_of_holder_gaps
#check @Balanced.ray_asymptotics_of_compensated_identity
#check @Balanced.tendsto_neg_log_correlationMatrix_of_ray

/-! ### Separate site and source spaces, including the polar cost convention -/

#check @Laguerre.cell_mul_add_common
#check @Laguerre.cell_add_site
#check @Laguerre.envelope_add_site
#check @Laguerre.margin_add_site
#check @Laguerre.cellVolumes_add_site
#check @Laguerre.envelope_mul_add_common
#check @Laguerre.margin_mul_add_common
#check @Laguerre.cellVolumes_mul_add_common
#check @Laguerre.cell_comp
#check @Laguerre.envelope_comp
#check @Laguerre.margin_comp
#check @Laguerre.cellVolumes_map
#check @Laguerre.nullTies_map_iff
#check @Balanced.pairingCost
#check @Balanced.cell_pairingCost
#check @Balanced.tendsto_weights_and_correlationMatrix_of_pairing_sizes

/-! ### Section 2 on the simplex boundary -/

-- the number of sites (2.2)
#check @card_sites
-- Theorem 2.4: existence, uniqueness up to constants, symmetry
#check @exists_isEqualVolume
#check @IsEqualVolume.exists_eq_add_const
#check @isSymmetric_eqVolWeights
-- Proposition 2.7: the extreme classes
#check @eqVolWeights_eq_zero_iff
#check @forall_eqVolWeights_le_iff
-- the uniform measure and Example 2.8, including the K3 value
#check @uniformMeasure_facet
#check @eqVolWeights_uniformMeasure_two
#check @eqVolWeights_uniformMeasure_two_of_card_eq_four
-- Jensen gaps at the pure powers and the corner decomposition (not in the paper)
#check @eqVolWeights_lt_of_isPurePower
#check @sum_mul_eqVolWeights_lt
#check @cornerWeight_pos
#check @cornerWeight_mul_add_cornerCoeff
#check @cornerCoeff_nonneg
#check @cornerWeight_add_sum_cornerCoeff
-- hard volumes (not in the paper): stated, not proved (`deferred.json`)
#check @exists_weightedLaplacian_isBigO_cellVolumes
#check @exists_hasFDerivAt_cellVolumes
