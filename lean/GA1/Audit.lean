import GA1.Core
import GA1.PhasePlane
import GA1.TriAdic
import GA1.Coupling
import GA1.BiLocal
import GA1.SubspaceBridge
import GA1.RootEquivalence
import GA1.FourierDuality
import GA1.Annihilator
import GA1.Spectral
import GA1.PhaseCarry
import GA1.TriLocal
import GA1.AdelicSubspace
import GA1.AdelicCarry
import GA1.Mahler32BiLocal
import GA1.Mahler32PhasePlane
import GA1.Mahler32CarryAndSpectral
import GA1.Mahler32AnnihilatorAndSubspace
import GA1.Mahler32GlobalRigidity
import GA1.Mahler32GlobalCoupling
import GA1.Mahler32DefectCoupling
import GA1.Mahler32QuadraticDefects
import GA1.Mahler32VariableMotifs
import GA1.Mahler32MultiplicativeGaps
import GA1.Mahler32FixedSeedWindows
import GA1.Mahler32Compression
import GA1.Mahler32BilateralReturns
import GA1.Mahler32AffineRigidity
import GA1.Mahler32LimitBands
import GA1.Mahler32PrimeTargets
import GA1.Mahler32FiniteStateBarrier
import GA1.Mahler32Reserve
import GA1.Mahler32ResetRanking
import GA1.Witnesses

/-!
# GA1.Audit — Root Axiom Audit for Theorem 0 & Laws 23–71

Verifies that every public theorem listed in Grounding Algebra 1 (GA-1)
depends ONLY on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

-- Laws 23–25 (GA1.Core)
#print axioms GA1.Core.law23a_grounding_quantization
#print axioms GA1.Core.law23b_difference_isometry
#print axioms GA1.Core.law23c_glide_conservation
#print axioms GA1.Core.law23c_shock_reset
#print axioms GA1.Core.law23d_mod6_shock_kill
#print axioms GA1.Core.law24a_shock_recurrence
#print axioms GA1.Core.law24b_mod9_instant_kill
#print axioms GA1.Core.law25_universal_s_adic_isometry

-- Laws 26–29 (GA1.PhasePlane)
#print axioms GA1.PhasePlane.lte_v3_four_pow_sub_one
#print axioms GA1.PhasePlane.law26_phase_plane
#print axioms GA1.PhasePlane.law28_resonance_tunnel
#print axioms GA1.PhasePlane.law27a_altitude_gravity
#print axioms GA1.PhasePlane.law27b_ground_floor_countdown
#print axioms GA1.PhasePlane.law27c_lex_descent
#print axioms GA1.PhasePlane.pow3_lte_mod9
#print axioms GA1.PhasePlane.law29_mod9_slingshot

-- Laws 30–34 (GA1.TriAdic)
#print axioms GA1.TriAdic.law30a_mass_strict_mono
#print axioms GA1.TriAdic.law30_no_positive_cycles
#print axioms GA1.TriAdic.law30bc_horizon_bound
#print axioms GA1.TriAdic.law31a_bit_lock
#print axioms GA1.TriAdic.law31b_binary_shadow_pinning
#print axioms GA1.TriAdic.law32_exact_half_measure
#print axioms GA1.TriAdic.law33_quotient_teleportation
#print axioms GA1.TriAdic.law34_data_rate_budget

-- Laws 35–38 (GA1.Coupling)
#print axioms GA1.Coupling.law35_cumulative_coupling
#print axioms GA1.Coupling.law35_zero_middle_lock
#print axioms GA1.Coupling.law36a_zero_middle_injectivity
#print axioms GA1.Coupling.law36b_shock_hankel_curvature
#print axioms GA1.Coupling.law37_seed_lift_tracker
#print axioms GA1.Coupling.law38a_s4_shock_step
#print axioms GA1.Coupling.law38b_s4_mod3
#print axioms GA1.Coupling.law38b_carry_identity
#print axioms GA1.Coupling.law38b_shock_carry_entropy

-- Laws 39–43, 46 (GA1.BiLocal)
#print axioms GA1.BiLocal.law39a_partial_sum
#print axioms GA1.BiLocal.law39a_real_convergence
#print axioms GA1.BiLocal.law39a_padic_convergence
#print axioms GA1.BiLocal.law39b_static_cantor_reduction
#print axioms GA1.BiLocal.law40a_eventually_periodic_kill
#print axioms GA1.BiLocal.law40b_periodic_integer_classification
#print axioms GA1.BiLocal.morse_hedlund
#print axioms GA1.BiLocal.law41a_morse_hedlund_floor
#print axioms GA1.BiLocal.law41b_complexity_cliff
#print axioms GA1.BiLocal.law42_lacunarity_kill
#print axioms GA1.BiLocal.law43a_first_repeat_horizon
#print axioms GA1.BiLocal.paperfold_repeat
#print axioms GA1.BiLocal.law43b_paperfolding_kill
#print axioms GA1.BiLocal.law43c_repeat_ratio_kill
#print axioms GA1.BiLocal.law43c_three_state_kill
#print axioms GA1.BiLocal.law46a_ghost_cantor_isometry
#print axioms GA1.BiLocal.law46b_hyperbolic_ghost_repulsion

-- Laws 44–45 (GA1.SubspaceBridge)
#print axioms GA1.SubspaceBridge.law44a_linear_form
#print axioms GA1.SubspaceBridge.law44a_three_place_product
#print axioms GA1.SubspaceBridge.law44a_rational_mass_superlinear
#print axioms GA1.SubspaceBridge.law44b_automatic_transcendence
#print axioms GA1.SubspaceBridge.law45a_k_elimination_identity
#print axioms GA1.SubspaceBridge.law45a_three_place_product
#print axioms GA1.SubspaceBridge.law45a_threshold_108
#print axioms GA1.SubspaceBridge.law45a_transcendental_kill_thresholds

-- Witnesses (GA1.Witnesses)
#print axioms GA1.Witnesses.witness_seed_6
#print axioms GA1.Witnesses.witness_seed_26
#print axioms GA1.Witnesses.witness_seed_312_orbit
#print axioms GA1.Witnesses.witness_seed_312_s4
#print axioms GA1.Witnesses.witness_seed_312_recovery
#print axioms GA1.Witnesses.witness_edge_checks
#print axioms GA1.Witnesses.witness_edge_s4
#print axioms GA1.Witnesses.witness_collatz_and_5x1
#print axioms GA1.Witnesses.witness_law39_partial_sums
#print axioms GA1.Witnesses.witness_law40_periodic_rationals
#print axioms GA1.Witnesses.witness_law43b_and_law45_thresholds
#print axioms GA1.Witnesses.witness_law46a_isometry

-- Theorem 0 (GA1.RootEquivalence)
#print axioms GA1.RootEquivalence.theorem0a_ga1_bijection
#print axioms GA1.RootEquivalence.theorem0b_mahler_32_equivalence

-- Law 47 (GA1.BiLocal)
#print axioms GA1.BiLocal.law47a_stopping_time_distance
#print axioms GA1.BiLocal.law47b_ghost_shadowing

-- Law 48 (GA1.FourierDuality)
#print axioms GA1.FourierDuality.law48a_periodic_ghost_repulsion
#print axioms GA1.FourierDuality.law48b_four_thirds_cliff
#print axioms GA1.FourierDuality.law48c_riesz_dft
#print axioms GA1.FourierDuality.law48c_parseval_rms

-- Laws 49–50 (GA1.Annihilator)
#print axioms GA1.Annihilator.law49a_zero_run_ceiling
#print axioms GA1.Annihilator.law49a_one_run_ceiling
#print axioms GA1.Annihilator.law49b_siegel_lock
#print axioms GA1.Annihilator.law49c_4z_minus_3_descent
#print axioms GA1.Annihilator.law49c_siegel_orbit_orthogonality
#print axioms GA1.Annihilator.law49d_annihilator_identity
#print axioms GA1.Annihilator.law49d_annihilator_bounds
#print axioms GA1.Annihilator.law49d_poly_4z_minus_3_descent
#print axioms GA1.Annihilator.law50a_pow_coprime
#print axioms GA1.Annihilator.law50a_diff_coprime
#print axioms GA1.Annihilator.law50a_linear_recurrence_collapse
#print axioms GA1.Annihilator.law50b_sylvester_gcd_lock
#print axioms GA1.Annihilator.law50c_periodic_annihilator_kill

-- Law 51 (GA1.Spectral)
#print axioms GA1.Spectral.gramMatrix_eq_transpose_mul
#print axioms GA1.Spectral.law51a_gram_det
#print axioms GA1.Spectral.law51b_gram_spectral_bounds
#print axioms GA1.Spectral.law51b_condition_number_le_7
#print axioms GA1.Spectral.law51c_energy_identity
#print axioms GA1.Spectral.law51d_floor_orbit_barrier

-- Law 52 (GA1.PhaseCarry)
#print axioms GA1.PhaseCarry.law52a_carry_remainder
#print axioms GA1.PhaseCarry.law52a_binary_carry_potential
#print axioms GA1.PhaseCarry.law52a_wing_locks
#print axioms GA1.PhaseCarry.law52b_phiCarry_nonneg
#print axioms GA1.PhaseCarry.law52b_parseval_excess_energy
#print axioms GA1.PhaseCarry.law52c_parseval_energy
#print axioms GA1.PhaseCarry.law52c_hamming_energy
#print axioms GA1.PhaseCarry.law52d_base_9_16_telescope

-- Law 53 (GA1.TriLocal)
#print axioms GA1.TriLocal.law53a_finite_diff_inv_43
#print axioms GA1.TriLocal.law53a_finite_diff_inv_32
#print axioms GA1.TriLocal.law53b_shared_prefix_repulsion_43
#print axioms GA1.TriLocal.law53b_shared_prefix_repulsion_32
#print axioms GA1.TriLocal.law53b_reverse_cantor_z_classification_43
#print axioms GA1.TriLocal.law53b_reverse_cantor_z_classification_32
#print axioms GA1.TriLocal.law53b_reverse_repulsion_43
#print axioms GA1.TriLocal.law53b_reverse_repulsion_32
#print axioms GA1.TriLocal.law53c_past_future_crt
#print axioms GA1.TriLocal.law53d_alternating_flip

-- Laws 54–55 (GA1.AdelicSubspace)
#print axioms GA1.AdelicSubspace.prop54_0_s_unit_product_43
#print axioms GA1.AdelicSubspace.prop54_0_s_unit_product_32
#print axioms GA1.AdelicSubspace.lemma54_1_block_sum_bounds
#print axioms GA1.AdelicSubspace.lemma54_1_minimal_subsum_rigidity
#print axioms GA1.AdelicSubspace.law54a_unconditional_43_block
#print axioms GA1.AdelicSubspace.law54a_subspace_43_hamming_floor
#print axioms GA1.AdelicSubspace.law54b_43_adelic_norm_decay
#print axioms GA1.AdelicSubspace.law55a_unconditional_32_block
#print axioms GA1.AdelicSubspace.law55a_subspace_32_hamming_floor
#print axioms GA1.AdelicSubspace.law55a_periodic_template_hamming_43
#print axioms GA1.AdelicSubspace.law55b_32_adelic_norm_decay
#print axioms GA1.AdelicSubspace.law55b_periodic_template_hamming_32

-- Law 56 (GA1.AdelicCarry)
#print axioms GA1.AdelicCarry.digitSum_shift
#print axioms GA1.AdelicCarry.law56A_binary_step
#print axioms GA1.AdelicCarry.law56A_shock_binary
#print axioms GA1.AdelicCarry.law56B_ternary_step
#print axioms GA1.AdelicCarry.law56B_forbidden_10100001
#print axioms GA1.AdelicCarry.law56B_z32_pattern_locks
#print axioms GA1.AdelicCarry.law56B_density_ceiling_clean

-- v3 Witnesses
#print axioms GA1.Witnesses.witness_law47b_49b_ghost_k3
#print axioms GA1.Witnesses.witness_law49d_53a_seed6
#print axioms GA1.Witnesses.witness_law50b_sylvester_gcd
#print axioms GA1.Witnesses.witness_law51a_gram_det
#print axioms GA1.Witnesses.witness_law51d_floor_barrier
#print axioms GA1.Witnesses.witness_law52_carry_telescope
#print axioms GA1.Witnesses.witness_law53d_flip
#print axioms GA1.Witnesses.witness_law56_carry_density
#print axioms GA1.Witnesses.witness_law49d_seed6_poly_annihilator
#print axioms GA1.Witnesses.witness_law53a_seed6_T5_T6
#print axioms GA1.Witnesses.witness_law56b_ternary_carry_steps

-- v4.0 Base-3/2 Grounding Algebra Integration (Lemmas 3.1–3.7)
#print axioms GA1.Mahler32BiLocal.mahler32_step_of_frac
#print axioms GA1.Mahler32BiLocal.mahler32_real_tail_partial
#print axioms GA1.Mahler32BiLocal.mahler32_real_tail
#print axioms GA1.Mahler32BiLocal.mahler32_shift_pos_seed
#print axioms GA1.Mahler32BiLocal.mahler32_sign_bijection
#print axioms GA1.Mahler32BiLocal.mahler32_unroll_exact
#print axioms GA1.Mahler32BiLocal.mahler32_rat_partial_sum
#print axioms GA1.Mahler32BiLocal.mahler32_padic_cantor
#print axioms GA1.Mahler32BiLocal.mahler32_eventually_periodic_kill
#print axioms GA1.Mahler32BiLocal.mahler32_int_and_dyadic_pow3_kill
#print axioms GA1.Mahler32BiLocal.mahler32_pos_int_kill
#print axioms GA1.Mahler32PhasePlane.mahler32_bit_lock_3adic
#print axioms GA1.Mahler32PhasePlane.mahler32_mod12_survival
#print axioms GA1.Mahler32PhasePlane.mahler32_mod12_instant_kill
#print axioms GA1.Mahler32PhasePlane.mahler32_a1_resonance_lock
#print axioms GA1.Mahler32PhasePlane.lte_v2_three_pow_sub_one
#print axioms GA1.Mahler32PhasePlane.mahler32_phase_plane_odd
#print axioms GA1.Mahler32PhasePlane.mahler32_phase_plane_even
#print axioms GA1.Mahler32PhasePlane.mahler32_altitude_gravity
#print axioms GA1.Mahler32PhasePlane.mahler32_no_pow3_lock
#print axioms GA1.Mahler32CarryAndSpectral.mahler32_carry_conservation
#print axioms GA1.Mahler32CarryAndSpectral.mahler32_half_step_carry
#print axioms GA1.Mahler32CarryAndSpectral.ternary_double_diff_free_prop
#print axioms GA1.Mahler32CarryAndSpectral.mahler32_gram_det
#print axioms GA1.Mahler32CarryAndSpectral.mahler32_gram_spectral_bounds
#print axioms GA1.Mahler32CarryAndSpectral.mahler32_floor_orbit_barrier
#print axioms GA1.Mahler32CarryAndSpectral.mahler32_quadratic_telescope
#print axioms GA1.Mahler32AnnihilatorAndSubspace.mahler32_first_repeat_horizon
#print axioms GA1.Mahler32AnnihilatorAndSubspace.mahler32_poly_3z_minus_2_descent
#print axioms GA1.Mahler32AnnihilatorAndSubspace.mahler32_annihilator_index_identity
#print axioms GA1.Mahler32AnnihilatorAndSubspace.mahler32_sharp_linear_recurrence_kill
#print axioms GA1.Mahler32AnnihilatorAndSubspace.mahler32_siegel_obstruction_factor
#print axioms GA1.Mahler32AnnihilatorAndSubspace.mahler32_defect_sum_nonzero_2adic
#print axioms GA1.Mahler32AnnihilatorAndSubspace.mahler32_cross_repeat_thresholds

-- v4.1 Base-3/2 Global Rigidity (Theorems 57A–D)
#print axioms GA1.Mahler32GlobalRigidity.mahler32_infinitely_often_gt_one_third
#print axioms GA1.Mahler32GlobalRigidity.mahler32_lower_one_third_kill
#print axioms GA1.Mahler32GlobalRigidity.mahler32_infinitely_often_lt_8_57
#print axioms GA1.Mahler32GlobalRigidity.mahler32_subinterval_8_57_kill
#print axioms GA1.Mahler32GlobalRigidity.mahler32_zero_run_horizon
#print axioms GA1.Mahler32GlobalRigidity.mahler32_shock_gap_bound
#print axioms GA1.Mahler32GlobalRigidity.mahler32_zero_middle_uniqueness

-- v4.2 Law 58: Three-Dimensional Global Past–Future–Height Coupling (ℝ × ℚ₂ × ℚ₃)
#print axioms GA1.Mahler32GlobalCoupling.mahler32_crt_lift_bridge
#print axioms GA1.Mahler32GlobalCoupling.mahler32_crt_rep_unique
#print axioms GA1.Mahler32GlobalCoupling.mahler32_law58_global_coupling
#print axioms GA1.Mahler32GlobalCoupling.mahler32_law58_z_number_zero_defect

-- v4.3 Laws 59–61: Global Defect Dynamics, Arithmetic Defect Detection & 3D Adelic Template Coupling
#print axioms GA1.Mahler32DefectCoupling.mahler32_law59_normalized_step
#print axioms GA1.Mahler32DefectCoupling.mahler32_law59_telescope
#print axioms GA1.Mahler32DefectCoupling.mahler32_law60_template_recurrence
#print axioms GA1.Mahler32DefectCoupling.mahler32_law60_lifted_unroll
#print axioms GA1.Mahler32DefectCoupling.mahler32_law60_exact_first_defect
#print axioms GA1.Mahler32DefectCoupling.mahler32_law60_periodic_match_horizon
#print axioms GA1.Mahler32DefectCoupling.mahler32_law61_adelic_coupling
#print axioms GA1.Mahler32DefectCoupling.mahler32_law61_signed_defect_cocycle

-- Law 62: Quadratic signed-defect exclusion and its Padé estimates
#print axioms GA1.Mahler32QuadraticDefects.triangle_zero
#print axioms GA1.Mahler32QuadraticDefects.triangle_succ
#print axioms GA1.Mahler32QuadraticDefects.triangle_add
#print axioms GA1.Mahler32QuadraticDefects.triangle_twice
#print axioms GA1.Mahler32QuadraticDefects.padeConvolution_factor
#print axioms GA1.Mahler32QuadraticDefects.padeConvolution_zero
#print axioms GA1.Mahler32QuadraticDefects.padeConvolution_first_ne_zero
#print axioms GA1.Mahler32QuadraticDefects.tschakaloff_summable
#print axioms GA1.Mahler32QuadraticDefects.tschakaloff_transport
#print axioms GA1.Mahler32QuadraticDefects.height_gain_ratio
#print axioms GA1.Mahler32QuadraticDefects.valuationExponent_before_shock
#print axioms GA1.Mahler32QuadraticDefects.sum_indices_lower
#print axioms GA1.Mahler32QuadraticDefects.sum_indices_upper
#print axioms GA1.Mahler32QuadraticDefects.pade_exponent_bounds
#print axioms GA1.Mahler32QuadraticDefects.pade_numerator_exponent_bounds
#print axioms GA1.Mahler32QuadraticDefects.norm_tsum_eq_first_of_tail_le
#print axioms GA1.Mahler32QuadraticDefects.clear_monomial_denominator
#print axioms GA1.Mahler32QuadraticDefects.padic_padeConvolution_norm
#print axioms GA1.Mahler32QuadraticDefects.remainderExponent_succ
#print axioms GA1.Mahler32QuadraticDefects.padic_padeTerm_norm_succ
#print axioms GA1.Mahler32QuadraticDefects.pade_remainder_identity
#print axioms GA1.Mahler32QuadraticDefects.padic_pade_remainder_norm
#print axioms GA1.Mahler32QuadraticDefects.Clears.mono
#print axioms GA1.Mahler32QuadraticDefects.Clears.add
#print axioms GA1.Mahler32QuadraticDefects.Clears.sub
#print axioms GA1.Mahler32QuadraticDefects.Clears.mul
#print axioms GA1.Mahler32QuadraticDefects.Clears.sum
#print axioms GA1.Mahler32QuadraticDefects.Clears.rpow
#print axioms GA1.Mahler32QuadraticDefects.padeDenominator_clears
#print axioms GA1.Mahler32QuadraticDefects.padeNumerator_clears
#print axioms GA1.Mahler32QuadraticDefects.abs_padeDenominator_le
#print axioms GA1.Mahler32QuadraticDefects.abs_padeNumerator_le
#print axioms GA1.Mahler32QuadraticDefects.remainderExponent_first
#print axioms GA1.Mahler32QuadraticDefects.int_size_of_small_dyadic_norm
#print axioms GA1.Mahler32QuadraticDefects.padeLinearForm_clears
#print axioms GA1.Mahler32QuadraticDefects.abs_padeLinearForm_le
#print axioms GA1.Mahler32QuadraticDefects.padic_padeLinearForm_norm
#print axioms GA1.Mahler32QuadraticDefects.pade_rational_height_constraint
#print axioms GA1.Mahler32QuadraticDefects.tschakaloff_two_thirds_no_integer_relation
#print axioms GA1.Mahler32QuadraticDefects.tschakaloff_two_thirds_irrational
#print axioms GA1.Mahler32QuadraticDefects.quadraticIndex_strictMono
#print axioms GA1.Mahler32QuadraticDefects.periodic_digits_rational
#print axioms GA1.Mahler32QuadraticDefects.quadratic_defect_exclusion
#print axioms GA1.Mahler32QuadraticDefects.sparse_square_value_irrational

-- Law 63: Variable-length motifs and quadratic gap switches
#print axioms GA1.Mahler32VariableMotifs.exceptional_clock_sum
#print axioms GA1.Mahler32VariableMotifs.quadratic_exception_clock
#print axioms GA1.Mahler32VariableMotifs.quadratic_motif_exception_exclusion
#print axioms GA1.Mahler32VariableMotifs.benchmarkB_quadratic_switch_exclusion

-- Law 64
#print axioms GA1.Mahler32MultiplicativeGaps.quadratic_pade_coefficients
#print axioms GA1.Mahler32MultiplicativeGaps.remainder_nonzero
#print axioms GA1.Mahler32MultiplicativeGaps.remainder_series
#print axioms GA1.Mahler32MultiplicativeGaps.multiplicative_transport
#print axioms GA1.Mahler32MultiplicativeGaps.finite_multiplicative_transport
#print axioms GA1.Mahler32MultiplicativeGaps.multiplicative_sign_series_irrational
#print axioms GA1.Mahler32MultiplicativeGaps.multiplicative_motif_exclusion
#print axioms GA1.Mahler32MultiplicativeGaps.balanced_multiplicative_gap_exclusion

-- Law 65
#print axioms GA1.Mahler32FixedSeedWindows.rational_occurrence_window_bound

-- Law 66: Complementary clock compression
#print axioms GA1.Mahler32Compression.clocks_partition
#print axioms GA1.Mahler32Compression.clocks_orbit
#print axioms GA1.Mahler32Compression.clocks_primitive
#print axioms GA1.Mahler32Compression.clocks_shifted
#print axioms GA1.Mahler32Compression.clock_tail_injective
#print axioms GA1.Mahler32Compression.clock_tail_partition

-- Law 67: Bilateral returns
#print axioms GA1.Mahler32BilateralReturns.return_unroll
#print axioms GA1.Mahler32BilateralReturns.bilateral_return_unroll
#print axioms GA1.Mahler32BilateralReturns.bilateral_match_divisibility
#print axioms GA1.Mahler32BilateralReturns.orbit_height_bounds
#print axioms GA1.Mahler32BilateralReturns.bilateral_match_height
#print axioms GA1.Mahler32BilateralReturns.periodic_difference_endpoints

-- Law 68: Finite-prefix affine rigidity
#print axioms GA1.Mahler32AffineRigidity.prefix_add_stride
#print axioms GA1.Mahler32AffineRigidity.finite_fraction_projection
#print axioms GA1.Mahler32AffineRigidity.antipodal_phase
#print axioms GA1.Mahler32AffineRigidity.consecutive_equal_phase
#print axioms GA1.Mahler32AffineRigidity.half_progression_integral
#print axioms GA1.Mahler32AffineRigidity.affine_transfer_dyadic
#print axioms GA1.Mahler32AffineRigidity.prefix_zero_residue
#print axioms GA1.Mahler32AffineRigidity.prefix_shock_residue
#print axioms GA1.Mahler32AffineRigidity.dyadic_transfer_phase
#print axioms GA1.Mahler32AffineRigidity.affine_two_cut_rigidity
#print axioms GA1.Mahler32AffineRigidity.affine_all_cut_rigidity

-- Law 69: Limit bands and exceptional-gap cores
#print axioms GA1.Mahler32LimitBands.shock_interval
#print axioms GA1.Mahler32LimitBands.deficit_run
#print axioms GA1.Mahler32LimitBands.deficit_band
#print axioms GA1.Mahler32LimitBands.deficit_threshold
#print axioms GA1.Mahler32LimitBands.exceptional_state_core
#print axioms GA1.Mahler32LimitBands.exceptional_return
#print axioms GA1.Mahler32LimitBands.tendsto_shock_top_iff
#print axioms GA1.Mahler32LimitBands.exceptional_core_recurrence
#print axioms GA1.Mahler32LimitBands.adjacent_cores_coprime
#print axioms GA1.Mahler32LimitBands.mahler32_high_tail_gap34
#print axioms GA1.Mahler32LimitBands.reconstruct_exceptional_segment

-- Law 70: Fixed prime targets and cross-cut height budgets
#print axioms GA1.Mahler32PrimeTargets.rational_target_return
#print axioms GA1.Mahler32PrimeTargets.rational_target_spacing
#print axioms GA1.Mahler32PrimeTargets.rational_target_outside_ne
#print axioms GA1.Mahler32PrimeTargets.hyperplane_dyadic_divisor
#print axioms GA1.Mahler32PrimeTargets.fixed_hyperplane_escape
#print axioms GA1.Mahler32PrimeTargets.mahler32_archimedean_row
#print axioms GA1.Mahler32PrimeTargets.dyadic_target_future
#print axioms GA1.Mahler32PrimeTargets.ternary_target_past
#print axioms GA1.Mahler32PrimeTargets.mahler32_compare_archimedean_rows

-- Law 71: Finite-state barrier in ordinary binary seed coordinates
#print axioms GA1.Mahler32FiniteStateBarrier.cylinder_mass
#print axioms GA1.Mahler32FiniteStateBarrier.cylinder_count_bounds
#print axioms GA1.Mahler32FiniteStateBarrier.finite_constant_tail
#print axioms GA1.Mahler32FiniteStateBarrier.finite_witness_with_zero_suffix
#print axioms GA1.Mahler32FiniteStateBarrier.finite_observer_spurious_seed

-- Law 72: Exact escape register
#print axioms GA1.Mahler32Reserve.seed_step
#print axioms GA1.Mahler32Reserve.reserve_minimum
#print axioms GA1.Mahler32Reserve.reserve_neg_iff
#print axioms GA1.Mahler32Reserve.reserve_nonneg_tail
#print axioms GA1.Mahler32Reserve.half_hit_once
#print axioms GA1.Mahler32Reserve.closed_survivor_has_strict_shift
#print axioms GA1.Mahler32Reserve.mahler_iff_reserve_escape
#print axioms GA1.Mahler32Reserve.seed_window_certificate
#print axioms GA1.Mahler32Reserve.reserve_ne_zero
#print axioms GA1.Mahler32Reserve.reserve_branch
#print axioms GA1.Mahler32Reserve.strict_survivor_unbounded_resets
#print axioms GA1.Mahler32Reserve.mahler_iff_bounded_resets

-- Law 73: Reset ranking and moving anchor lock
#print axioms GA1.Mahler32ResetRanking.zero_block_resets
#print axioms GA1.Mahler32ResetRanking.cone_completion_not_wellFounded
#print axioms GA1.Mahler32ResetRanking.moving_anchor_lock
