import SomeBounds.Interfaces.Decoupling
import SomeBounds.Interfaces.SubGaussian
import SomeBounds.Decoupling.Examples.ConsumerTests

/-!
# Dual-family single-import smoke test and complete 31-target axiom audit

Verifies in ONE Lean environment that:
1. Both previously colliding frontier families (`SomeBounds.Decoupling.TableTransfer` and
   `SomeBounds.Decoupling.UniformTail`, plus `WholeRange`, `Singletons`, and `candidate`'s
   `LargeTerms.Low` `SliceMax`) import cleanly together with zero name clashes, preserving
   both sets of theorem names.
2. All five existing baseline APIs remain intact.
3. All five use-case facades (`UStats`, `Chaos`, `IndependentSums`, `Stopping`, `Martingales`),
   the umbrella facade (`SomeBounds.Interfaces.Decoupling`), all 31 headline targets, and all
   four downstream consumer usability examples depend strictly on standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`).
-/

-- Exact 8 dual-collision checks requested by somebounds-astra (#12293903) & slate-driver-astra (#12293720)
section CollisionChecks
open SomeBounds.Decoupling
#check TableTransfer.mean_eq
#check UniformTail.fixed_mean
#check TableTransfer.paired
#check UniformTail.pair_total
#check TableTransfer.threshold_tail
#check UniformTail.uniform_tail
#check LargeTerms.Low.Bounded
#check ScalarSections.grid_le
end CollisionChecks

#print axioms SomeBounds.Decoupling.TableTransfer.mean_eq
#print axioms SomeBounds.Decoupling.UniformTail.fixed_mean
#print axioms SomeBounds.Decoupling.TableTransfer.paired
#print axioms SomeBounds.Decoupling.UniformTail.pair_total
#print axioms SomeBounds.Decoupling.ScalarSections.grid_le

-- Baseline API preservation checks
#print axioms SomeBounds.Decoupling.orderedSum
#print axioms SomeBounds.Decoupling.toChoice_toTuple
#print axioms SomeBounds.Decoupling.FixedPartition.normalized
#print axioms SomeBounds.Decoupling.FixedPartition.variance_bound
#print axioms SomeBounds.Decoupling.FixedPartition.iid_fixed
#print axioms SomeBounds.Decoupling.convexDecoupling
#print axioms SomeBounds.Decoupling.convexDecoupling_two
#print axioms SomeBounds.Decoupling.convexDecoupling_canonical
#print axioms SomeBounds.Decoupling.TangentVariance.variance_identity
#print axioms SomeBounds.Decoupling.TangentVariance.variance_le
#print axioms SomeBounds.Decoupling.TangentVariance.second_moment_le
#print axioms SomeBounds.Decoupling.TangentVariance.Sharp.equality

-- Items 1–9 (UStats facade)
#print axioms SomeBounds.Decoupling.UStats.hoeffding_statistic_eq_uStatAvgOf
#print axioms SomeBounds.Decoupling.UStats.convex_loss_le_avg_split
#print axioms SomeBounds.Decoupling.UStats.convex_loss_le_fixed_split_iid
#print axioms SomeBounds.Decoupling.UStats.canonical_variance_full
#print axioms SomeBounds.Decoupling.UStats.canonical_variance_split
#print axioms SomeBounds.Decoupling.UStats.canonical_variance_ratio
#print axioms SomeBounds.Decoupling.UStats.hoeffding_decomposition
#print axioms SomeBounds.Decoupling.UStats.hoeffding_kernel_variance
#print axioms SomeBounds.Decoupling.UStats.hoeffding_after_linear
#print axioms SomeBounds.Decoupling.UStats.convex_forward_offDiag_canonical
#print axioms SomeBounds.Decoupling.UStats.convex_reverse
#print axioms SomeBounds.Decoupling.UStats.argument_symmetry_counterexample
#print axioms SomeBounds.Decoupling.UStats.tail_forward
#print axioms SomeBounds.Decoupling.UStats.tail_reverse
#print axioms SomeBounds.Decoupling.UStats.maxima_convex_forward
#print axioms SomeBounds.Decoupling.UStats.maxima_tail_forward
#print axioms SomeBounds.Decoupling.UStats.maxima_moment_forward
#print axioms SomeBounds.Decoupling.UStats.poly_homogeneous_forward
#print axioms SomeBounds.Decoupling.UStats.poly_homogeneous_reverse
#print axioms SomeBounds.Decoupling.UStats.poly_mixed_convex
#print axioms SomeBounds.Decoupling.UStats.poly_mixed_tails

-- Items 10–15 (Chaos facade: BOTH colliding families TableTransfer + UniformTail + SliceMax Low!)
#print axioms SomeBounds.Decoupling.Chaos.randomize_canonical_process
#print axioms SomeBounds.Decoupling.Chaos.randomize_partial_lower
#print axioms SomeBounds.Decoupling.Chaos.randomize_partial_upper
#print axioms SomeBounds.Decoupling.Chaos.randomize_signed_tail
#print axioms SomeBounds.Decoupling.Chaos.randomize_signed_tail_order_one
#print axioms SomeBounds.Decoupling.Chaos.randomize_unsigned_tail_closed
#print axioms SomeBounds.Decoupling.Chaos.randomize_unsigned_tail_one_long_block
#print axioms SomeBounds.Decoupling.Chaos.randomize_unsigned_tail_small
#print axioms SomeBounds.Decoupling.Chaos.randomize_unsigned_tail_all_thresholds
#print axioms SomeBounds.Decoupling.UniformTail.uniform_tail
#print axioms SomeBounds.Decoupling.WholeRange.every_threshold
#print axioms SomeBounds.Decoupling.Adjacent.every_threshold
#print axioms SomeBounds.Decoupling.Adjacent.sharp_tail
#print axioms SomeBounds.Decoupling.Adjacent.long_window
#print axioms SomeBounds.Decoupling.Complementary.strict_window
#print axioms SomeBounds.Decoupling.Complementary.order_two
#print axioms SomeBounds.Decoupling.Complementary.one_pair
#print axioms SomeBounds.Decoupling.Singletons.strict
#print axioms SomeBounds.Decoupling.Chaos.bonami_moment
#print axioms SomeBounds.Decoupling.Chaos.bonami_lower_tail
#print axioms SomeBounds.Decoupling.Chaos.sign_poly_max_log
#print axioms SomeBounds.Decoupling.Chaos.sign_poly_covering_sup
#print axioms SomeBounds.Decoupling.Chaos.rosenthal_nonnegative
#print axioms SomeBounds.Decoupling.Chaos.rosenthal_canonical
#print axioms SomeBounds.Decoupling.Chaos.rosenthal_canonical_low
#print axioms SomeBounds.Decoupling.Chaos.hj_low_original_quantile
#print axioms SomeBounds.Decoupling.LargeTerms.Low.hoffmann_jorgensen
#print axioms SomeBounds.Decoupling.Chaos.order_two_moment
#print axioms SomeBounds.Decoupling.Chaos.order_two_exponential_tail
#print axioms SomeBounds.Decoupling.Chaos.higher_order_banach_moment_tail
#print axioms SomeBounds.Decoupling.GeneralMoment.moment_tail
#print axioms SomeBounds.Decoupling.Chaos.higher_order_scalar_table_summed
#print axioms SomeBounds.Decoupling.Chaos.higher_order_scalar_moment_grid
#print axioms SomeBounds.Decoupling.Chaos.higher_order_scalar_order_tail_grid
#print axioms SomeBounds.Decoupling.Chaos.higher_order_scalar_threshold_tail_grid
#print axioms SomeBounds.Decoupling.TableTransfer.summed
#print axioms SomeBounds.Decoupling.TableTransfer.moment
#print axioms SomeBounds.Decoupling.TableTransfer.order_tail
#print axioms SomeBounds.Decoupling.TableTransfer.threshold_tail

-- Items 16–18 (IndependentSums facade)
#print axioms SomeBounds.Decoupling.IndependentSums.levy_maximal
#print axioms SomeBounds.Decoupling.IndependentSums.hoffmann_jorgensen_moment
#print axioms SomeBounds.Decoupling.IndependentSums.khinchin_kahane
#print axioms SomeBounds.Decoupling.IndependentSums.latala_nonnegative
#print axioms SomeBounds.Decoupling.IndependentSums.latala_symmetric
#print axioms SomeBounds.Decoupling.IndependentSums.nonnegative_copies_second_moment
#print axioms SomeBounds.Decoupling.IndependentSums.horvitz_thompson_second_moment
#print axioms SomeBounds.Decoupling.IndependentSums.nonnegative_copies_sharp

-- Items 19–23 (Stopping facade)
#print axioms SomeBounds.Decoupling.Stopping.wald_first
#print axioms SomeBounds.Decoupling.Stopping.wald_second
#print axioms SomeBounds.Decoupling.Stopping.stopped_max_powers
#print axioms SomeBounds.Decoupling.Stopping.stopped_max_powers_unbounded
#print axioms SomeBounds.Decoupling.Stopping.stopped_ustat_martingale
#print axioms SomeBounds.Decoupling.Stopping.stopped_ustat_bounded_mean_zero
#print axioms SomeBounds.Decoupling.Stopping.stopped_ustat_maximal_le_two
#print axioms SomeBounds.Decoupling.StoppedBlocks.finite_ae
#print axioms SomeBounds.Decoupling.Stopping.martingale_running_paths
#print axioms SomeBounds.Decoupling.Stopping.martingale_running_paths_limit
#print axioms SomeBounds.Decoupling.Stopping.ville_exact_crossing
#print axioms SomeBounds.Decoupling.Stopping.ville_exact_deductions_nonneg

-- Items 24–31 (Martingales facade)
#print axioms SomeBounds.Decoupling.Martingales.tangent_construct
#print axioms SomeBounds.Decoupling.Martingales.constructed_tangent_variance_le
#print axioms SomeBounds.Decoupling.Martingales.markov_tangent_variance_le
#print axioms SomeBounds.Decoupling.Martingales.tangent_product_le
#print axioms SomeBounds.Decoupling.Martingales.tangent_exponential_le
#print axioms SomeBounds.Decoupling.Martingales.without_replacement_exponential_le
#print axioms SomeBounds.Decoupling.Martingales.tangent_scalar_moment_le
#print axioms SomeBounds.Decoupling.Martingales.tangent_scalar_controlled_le
#print axioms SomeBounds.Decoupling.Martingales.tangent_tail_counterexample
#print axioms SomeBounds.Decoupling.Martingales.tangent_vector_counterexample
#print axioms SomeBounds.Decoupling.Travel.uniform_moment
#print axioms SomeBounds.Decoupling.Rare.failure
#print axioms SomeBounds.Decoupling.Tree.failure
#print axioms SomeBounds.Decoupling.Martingales.burkholder_differential_subordination
#print axioms SomeBounds.Decoupling.Martingales.burkholder_predictable_signs
#print axioms SomeBounds.Decoupling.Martingales.martingale_max_square_equiv
#print axioms SomeBounds.Decoupling.Martingales.martingale_rosenthal_upper
#print axioms SomeBounds.Decoupling.Martingales.martingale_rosenthal_lower
#print axioms SomeBounds.Decoupling.Martingales.self_normalized_upper
#print axioms SomeBounds.Decoupling.Martingales.self_normalized_ratio

-- Downstream consumer usability examples
#print axioms SomeBounds.Decoupling.Examples.own_observation_lemma_G3
#print axioms SomeBounds.Decoupling.Examples.own_observation_lemma_G3_iid
#print axioms SomeBounds.Decoupling.Examples.own_observation_canonical_ratio
#print axioms SomeBounds.Decoupling.Examples.coupled_phase_offdiag_hilbert_2q_decouple
#print axioms SomeBounds.Decoupling.Examples.eiv_offdiag_quadratic_chaos_max
#print axioms SomeBounds.Decoupling.Examples.idio_levy_maximal_tail
#print axioms SomeBounds.Decoupling.Examples.idio_without_replacement_mgf

-- Graph-informed API cleanup checks (SubGaussian Orlicz conversions & deduplicated helpers)
#print axioms SomeBounds.SubGaussian.mgf_of_psi2
#print axioms SomeBounds.SubGaussian.isSubGaussian_of_psi2
#print axioms SomeBounds.SubGaussian.psi2_of_mgf
#print axioms SomeBounds.SubGaussian.psi2_of_mgf_pos
#print axioms SomeBounds.SubGaussian.psi2_of_isSubGaussian
#print axioms GenericChaining.geometric_budget
#print axioms GenericChaining.start_level
#print axioms MatrixDeviation.exp_remainder
#print axioms MatrixDeviation.psi2_of_tail
