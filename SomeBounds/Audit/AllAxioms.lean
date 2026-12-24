import SomeBounds.Interfaces.PermutationSymmetrization
import SomeBounds.Interfaces.ConditionalHilbert
import SomeBounds.Interfaces.HilbertSecondMoment
import SomeBounds.Concentration.IndependentProcesses
import SomeBounds.Interfaces.Symmetrizable
import SomeBounds.Interfaces.CondSymmetrizable
import SomeBounds.Interfaces.SymmetrizableAssignment
import SomeBounds.Matrix.HilbertMartingaleFreedman
import SomeBounds.Decoupling.IndependentSums
import SomeBounds.Decoupling.Martingales
import SomeBounds.Decoupling.UStats
import SomeBounds.Gaussian.GaussianComparison
import SomeBounds.Vendor.SLT.Dudley
import SomeBounds.Vendor.SLT.GaussianLipConcen
import SomeBounds.Concentration.PositiveReplacement
import SomeBounds.Concentration.MaximalEfronStein
import SomeBounds.Matrix.MatBernIntrinsic
import SomeBounds.Concentration.ChernoffLowerTail
import SomeBounds.Concentration.UnequalRowSymmetrization
import SomeBounds.Gaussian.ChevetSymm
import SomeBounds.Analysis.RieszBounded
import SomeBounds.Analysis.RieszFinite
import SomeBounds.Analysis.Shapiro
import SomeBounds.Gaussian.GaussianAdapters
import SomeBounds.Gaussian.GaussianCDF
import SomeBounds.LimitTheorems.MartingaleCLT
import SomeBounds.LimitTheorems.MartingaleMcLeish
import SomeBounds.LimitTheorems.MartingaleSelfNormalized
import SomeBounds.LimitTheorems.IndependentArrayCLT
import SomeBounds.Concentration.IndependentRowMoments
import SomeBounds.Inference.InferenceSlutsky
import SomeBounds.Inference.InferenceTruncation
import SomeBounds.LimitTheorems.DesignCLT
import SomeBounds.Vendor.SLT.EfronStein
import SomeBounds.Concentration.ReplacementPair
import SomeBounds.EmpiricalProcess.RademacherContraction
import SomeBounds.Matrix.MatrixBernsteinWrapper
import SomeBounds.Vendor.SLT.HansonWright
import SomeBounds.Analysis.ConvexDuality
import SomeBounds.Gaussian.GaussianChevet
import SomeBounds.Gaussian.GaussianGramConc
import SomeBounds.Reader.ReaderMeasures
import SomeBounds.Reader.ReaderPanels
import SomeBounds.Reader.ReaderProbability
import SomeBounds.Concentration.BoundedVPlus
import SomeBounds.Concentration.BLM616
import SomeBounds.Gaussian.DualSudakov
import SomeBounds.Analysis.CompactSelection
import SomeBounds.EmpiricalProcess.HalfspaceVC
import SomeBounds.Concentration.HilbertFourthMoment
import SomeBounds.Concentration.Hoeffding
import SomeBounds.Concentration.LevyMaximal
import SomeBounds.Concentration.LqEfronStein
import SomeBounds.LimitTheorems.LevyProkhorovBL
import SomeBounds.Analysis.MeasurableProjection
import SomeBounds.LimitTheorems.MultivariateCLT
import SomeBounds.LimitTheorems.VectorBootstrapCLT
import SomeBounds.Concentration.VonBahrEsseen
import SomeBounds.Gaussian.GaussianStein.SecondOrderStein
import SomeBounds.Gaussian.GaussianStein.Stampacchia
import SomeBounds.Gaussian.GaussianStein.SteinW1
import SomeBounds.Gaussian.GaussianStein.GaussianKLPinsker
import SomeBounds.Chaining.GenericChaining.Main
import SomeBounds.Chaining.GenericChaining.CommonChain
import SomeBounds.Chaining.MixedChains
import SomeBounds.Matrix.CausalAR
import SomeBounds.Matrix.MatrixDeviation
import SomeBounds.EmpiricalProcess.MultiplierProcess
import SomeBounds.Matrix.QuadraticDecoupling
import SomeBounds.Matrix.SchattenGaussianIBP
import SomeBounds.Decoupling.ConvexDecoupling
import SomeBounds.Decoupling.FixedPartition
import SomeBounds.Decoupling.Ordered
import SomeBounds.Decoupling.PartitionChoice
import SomeBounds.Decoupling.TangentVariance
import SomeBounds.Chaining.DirksenMoments
import SomeBounds.Discrepancy.DonskerSelectors
import SomeBounds.Discrepancy.LSVRounding
import SomeBounds.Chaining.FiniteDudley
import SomeBounds.Discrepancy.GramSchmidtWalk
import SomeBounds.Concentration.BBMLocalBall
import SomeBounds.Discrepancy.MendelsonPartialColoring
import SomeBounds.MEstimation.QuadraticComparison
import SomeBounds.MEstimation.OffsetRadius
import SomeBounds.MEstimation.OffsetPrediction
import SomeBounds.MEstimation.OffsetLocalization
import SomeBounds.MEstimation.OffsetConcentration
import SomeBounds.Discrepancy.WeightedHereditary
import SomeBounds.EmpiricalProcess.DonskerEmpiricalProcess
import SomeBounds.Analysis.HolomorphicFunctionalCalculus
import SomeBounds.Causal.GFormula
import SomeBounds.Stochastic.ItoIntegral
import SomeBounds.Stochastic.ItoFormula
import SomeBounds.Concentration.ComplexPhase
import SomeBounds.Concentration.ComplexBilinearNeumann
import SomeBounds.Concentration.MartingaleConcentration
import SomeBounds.Matrix.ComplexMatrixBernstein
import SomeBounds.Matrix.HilbertOperatorBernstein
import SomeBounds.Matrix.MatrixFreedman
import SomeBounds.Interfaces.Bernstein
import SomeBounds.Interfaces.Covering
import SomeBounds.Interfaces.SubGaussian
import SomeBounds.Interfaces.Decoupling
import SomeBounds.Stochastic.JumpProcess
import SomeBounds.Stochastic.StoppedClockChaining
import SomeBounds.Causal.SNMM
import SomeBounds.Chaining.SparseGramRate
import SomeBounds.Decoupling.ExpectedMaximum
import SomeBounds.Decoupling.ExpectedResult
import SomeBounds.Discrepancy.MendelsonCutoff
import SomeBounds.Discrepancy.MendelsonCountable
import SomeBounds.Discrepancy.MendelsonHereditary
import SomeBounds.Discrepancy.MendelsonGaussianWidth
import SomeBounds.Discrepancy.MendelsonLocalNets
import SomeBounds.Discrepancy.MendelsonLocalize
import SomeBounds.Discrepancy.MendelsonGaussian
import SomeBounds.Discrepancy.MendelsonSamples
import SomeBounds.Discrepancy.MendelsonPointwise

-- Integral representation on L∞ subspaces and finite-exponent Lᵖ
#print axioms RieszBounded.l1Representation
#print axioms RieszBounded.bounded_representation
#print axioms RieszFinite.finite_representation
-- Martingale CLTs
#print axioms InferenceToolkit.hall_heyde
#print axioms InferenceToolkit.hall_heyde_selfNormalized
#print axioms InferenceToolkit.mcleish_clt
-- Lindeberg–Feller for independent arrays
#print axioms IndependentArrayCLT.tendstoInDistribution_sum_div
#print axioms IndependentArrayCLT.row_error
-- Rosenthal's inequality for independent rows
#print axioms IndependentRowMoments.increment
#print axioms IndependentRowMoments.independent_moment
#print axioms IndependentRowMoments.independent_moment_norm
-- Slutsky
#print axioms InferenceToolkit.tendstoInDistribution_of_vanishing_sub
#print axioms InferenceToolkit.div_of_ratio
-- Truncation laws and design-conditional CLT
#print axioms InferenceToolkit.lln_avg_ui
#print axioms InferenceToolkit.lln_cond_ui
#print axioms DesignCLT.condConverges_of_rows
#print axioms DesignCLT.tendstoInDistribution_of_condConverges
-- Efron–Stein and the two-copy positive-part identity
#print axioms efronStein
#print axioms MaximalEfronStein.variance_le
#print axioms PositiveReplacement.variance_eq_positive_pair
-- One-sided Rademacher contraction
#print axioms RademacherContraction.empiricalRademacherComplexity_without_abs_contraction
-- Matrix Bernstein
#print axioms MatrixBernstein.matrixBernstein_twoSided
-- Hanson–Wright and scalar Bernstein
#print axioms HansonWright.hanson_wright_inequality
#print axioms HansonWright.hasHansonWrightMGF_of_subgaussian
#print axioms bernstein_two_sided_of_cgf_bound
-- Convex duality rules
#print axioms ConvexDuality.sum_rule
#print axioms ConvexDuality.chain_rule
#print axioms ConvexDuality.exists_subgradient
#print axioms ConvexDuality.isLUB_affine_minorants
#print axioms ConvexDuality.hasDerivAt_of_unique_support
#print axioms ConvexDuality.scalar_biconjugate
#print axioms ConvexDuality.scalar_reciprocity
-- Gaussian comparison, Gordon–Chevet, and Gaussian Gram concentration
#print axioms GaussianComparison.sudakovFernique_pi
#print axioms GaussianChevet.expected_opNorm_le
#print axioms GaussianGramConc.expected_opNorm_gram_sub_trace_le

#print axioms PositiveReplacement.variance_le
#print axioms PositiveReplacement.variance_le_paired
#print axioms IntrinsicBernstein.norm_intrinsic
#print axioms ChernoffLowerTail.lowerTail
#print axioms UnequalRowSymmetrization.symmetrize
#print axioms BanachChevet.symmetrization
#print axioms Shapiro.scalar
#print axioms Shapiro.pair
#print axioms Shapiro.nonnegativePair
#print axioms GaussianAdapters.lowerTail
#print axioms InferenceToolkit.polya_scaled_normal
-- Reader abstractions & Mathlib bridges
#print axioms ReaderMeasures.weightedEmpiricalLaw_one
#print axioms ReaderMeasures.averageLaw_isProbability
#print axioms ReaderMeasures.instIsProbabilityAverageLaw
#print axioms ReaderMeasures.empiricalLaw_isProbability
#print axioms ReaderMeasures.instIsProbabilityEmpiricalLaw
#print axioms ReaderMeasures.integral_averageLaw
#print axioms ReaderMeasures.integral_empiricalLaw
#print axioms ReaderMeasures.integral_weightedEmpiricalLaw
#print axioms ReaderMeasures.measurable_empiricalMeasure
#print axioms ReaderMeasures.measurable_untagEmpirical
#print axioms ReaderMeasures.untagEmpirical_empiricalMeasure
#print axioms ReaderMeasures.integral_weightedEmpiricalMeasure
#print axioms ReaderPanels.PotentialPanel.noAnticipation_pre
#print axioms ReaderPanels.PotentialPanel.consistent_block
#print axioms ReaderPanels.Panel.noAnticipation_pre
#print axioms ReaderPanels.Panel.consistent_block
#print axioms ReaderPanels.DynamicTwoWay.toIFE_rhs
#print axioms ReaderPanels.StaticTwoWay.toIFE_rhs
-- Convergence in probability X ⟶[Pr] Y on varying sample spaces
#print axioms ReaderProbability.convergesInProb_zero_iff_smallOp
#print axioms ReaderProbability.PolyLogBigO.of_isBigO
#print axioms ReaderProbability.PolyLogBigO.refl
#print axioms ReaderProbability.PolyLogBigO.trans
#print axioms ReaderProbability.measureWeaklyTo_iff_tendsto_probabilityMeasure
#print axioms ReaderProbability.measureWeaklyTo_map_iff_tendstoInDistribution
#print axioms ReaderProbability.measureWeaklyTo_atomless_iff_uniform_cdf
#print axioms ReaderProbability.randomMeasureWeaklyTo_atomless_iff_uniform_cdf
#print axioms ReaderProbability.condLaw_prod_retract_ae_eq
#print axioms ReaderProbability.randomMeasureWeaklyTo_condLaw_normal_iff_condTracks
#print axioms ReaderProbability.lintegral_ofReal_le_iff
#print axioms ReaderProbability.eLpNorm_le_iff_integrable_rpow

-- Measurable selection, projection and infima
#print axioms MeasurableMinimum.compactSelection
#print axioms MeasureTheory.AnalyticSet.cap_eq_iSup_isCompact
#print axioms analyticSet_nullMeasurableSet
#print axioms MeasurableProjection.project
#print axioms MeasurableProjection.minimumRule
#print axioms Shapiro.measurableInfimum
#print axioms Shapiro.scalar'
#print axioms Shapiro.pair'
#print axioms Shapiro.nonnegativePair'
-- Complexity, concentration and moments
#print axioms HalfspaceVC.halfspaceVCAll
#print axioms HalfspaceVC.halfspaceVC
#print axioms Hoeffding.hoeffdingAll
#print axioms LevyMaximal.levyMaximalAll
#print axioms LevyMaximal.levyMaximalVec
#print axioms VonBahrEsseen.sumBound
#print axioms VonBahrEsseen.vonBahrEsseenAll
#print axioms PositiveReplacement.bounded_vPlus_tail
#print axioms PositiveReplacement.blm616
#print axioms PositiveReplacement.blm616_of_memLp
#print axioms PositiveReplacement.bounded_vPlus_tail_unconditional
#print axioms PositiveReplacement.bounded_vPlus_tail_of_memLp
#print axioms PositiveReplacement.convexOn_bregmanPow
#print axioms PositiveReplacement.phiEntropy_subadditive_prod
#print axioms PositiveReplacement.phiEntropy_subadditive
#print axioms PositiveReplacement.phiEntropy_pos_part_le_vPlus
#print axioms PositiveReplacement.lq_efronStein_pos
#print axioms PositiveReplacement.lq_efronStein_pos_kappa3
#print axioms PositiveReplacement.lq_efronStein_neg
#print axioms PositiveReplacement.lq_efronStein_abs
#print axioms PositiveReplacement.lq_efronStein_sym
#print axioms DualSudakov.dualSudakov
#print axioms HilbertMoments.mean_fourth
-- Vector limits and bounded-Lipschitz tests
#print axioms MultivariateCLT.multivariate_clt
#print axioms LevyProkhorovBL.bl_le_of_lp
#print axioms VectorBootstrapCLT.tendsto_multLaw
#print axioms VectorBootstrapCLT.mult_uniform_vec
-- Locally-Lipschitz Gaussian Sobolev approximation, first-order IBP, and Bellec–Zhang second-order Stein
#print axioms GaussianStein.fderiv_convolution_of_lipschitz
#print axioms GaussianStein.fderiv_mollify_of_lipschitz
#print axioms GaussianStein.ae_differentiableAt
#print axioms GaussianStein.exists_smooth_approx
#print axioms GaussianStein.exists_smooth_compactSupport_seq_tendsto
#print axioms GaussianStein.gaussianIBP
#print axioms GaussianStein.residual_memLp
#print axioms GaussianStein.integrable_residual_sq
#print axioms GaussianStein.bellecZhang
#print axioms GaussianStein.bellecZhang_split
-- Stampacchia, Ross Wasserstein-1 normal approximation, Pinsker and Gaussian KL
#print axioms GaussianStein.ae_fderiv_eq_zero_of_eq
#print axioms GaussianStein.stampacchia
#print axioms GaussianStein.Normal.solution_deriv
#print axioms GaussianStein.Normal.solution_mem
#print axioms GaussianStein.steinW1
#print axioms GaussianStein.pinsker
#print axioms GaussianStein.gaussianKL
#print axioms GaussianStein.gaussianTV
#print axioms GaussianStein.gaussianKLPinsker
-- Sudakov minoration, Talagrand majorizing measures, and generic chaining
#print axioms GenericChaining.integrable_support
#print axioms GenericChaining.gaussWidth_mono
#print axioms GenericChaining.gaussWidth_sub
#print axioms GenericChaining.diam_le_width
#print axioms GenericChaining.iid_max_lower
#print axioms GenericChaining.sudakov
#print axioms GenericChaining.growthCondition
#print axioms GenericChaining.partition
#print axioms GenericChaining.gamma2_le_of_growth
#print axioms GenericChaining.majorizingChain
#print axioms GenericChaining.majorizingMeasures
#print axioms GenericChaining.chaining_tail
#print axioms GenericChaining.genericChaining_finite
#print axioms GenericChaining.genericChaining_separable
#print axioms GenericChaining.genericChaining_process
#print axioms GenericChaining.genericChaining_linear
#print axioms GenericChaining.genericChaining
-- Stationary causal AR(d) covariance, precision, and prediction
#print axioms CausalAR.maCoef_decay
#print axioms CausalAR.decay
#print axioms CausalAR.yuleWalker
#print axioms CausalAR.spectral
#print axioms CausalAR.arCov_posDef
#print axioms CausalAR.σe2_pos
#print axioms CausalAR.banded
#print axioms CausalAR.markov
#print axioms CausalAR.arFacts
#print axioms CausalAR.arFactsPremise
-- Matrix deviation inequality (Liaw–Mehrabian–Plan–Vershynin Theorem 1.4)
#print axioms MatrixDeviation.IsotropicRows.increments
#print axioms MatrixDeviation.matrixDeviation
#print axioms MatrixDeviation.liawMatrixDev
-- Gaussian matrix series, trace moments and operator norm
#print axioms SchattenGaussianIBP.trace_pow_two_mul_gaussianIBP
#print axioms SchattenGaussianIBP.sum_trace_mul_pow_le
#print axioms SchattenGaussianIBP.trace_pow_two_mul_le_rec
#print axioms SchattenGaussianIBP.trace_pow_two_mul_le
#print axioms SchattenGaussianIBP.trace_pow_two_mul_rpow_le
#print axioms SchattenGaussianIBP.rect_trace_pow_le
#print axioms SchattenGaussianIBP.expected_symOpNorm_le
-- Empirical multiplier process inequality (Mendelson 2016 Theorem 4.4)
#print axioms MultiplierProcess.multiplierProcess
#print axioms MultiplierProcess.mendelsonMultiplier
-- Quadratic decoupling (Vershynin Thm 6.1.1 + Gaussian chaos diagonal comparison)
#print axioms QuadraticDecoupling.offDiagonal
#print axioms QuadraticDecoupling.diagonalComparison
#print axioms QuadraticDecoupling.quadraticDecoupling
-- Ordered sums and choices from distinct blocks
#print axioms SomeBounds.Decoupling.orderedSum
#print axioms SomeBounds.Decoupling.toChoice_toTuple
#print axioms SomeBounds.Decoupling.toTuple_toChoice
-- Uniform fixed-size partitions
#print axioms SomeBounds.Decoupling.FixedPartition.eligibleEquiv
#print axioms SomeBounds.Decoupling.FixedPartition.choiceEquiv
#print axioms SomeBounds.Decoupling.FixedPartition.available
#print axioms SomeBounds.Decoupling.FixedPartition.aligned_card
#print axioms SomeBounds.Decoupling.FixedPartition.aligned_nat
#print axioms SomeBounds.Decoupling.FixedPartition.normalized
#print axioms SomeBounds.Decoupling.FixedPartition.variance_avg
#print axioms SomeBounds.Decoupling.FixedPartition.variance_bound
#print axioms SomeBounds.Decoupling.FixedPartition.block_label
#print axioms SomeBounds.Decoupling.FixedPartition.independent_blocks
#print axioms SomeBounds.Decoupling.FixedPartition.independent_selected
#print axioms SomeBounds.Decoupling.FixedPartition.split_law
#print axioms SomeBounds.Decoupling.FixedPartition.iid_fixed
#print axioms SomeBounds.Decoupling.FixedPartition.Test.reversed_test
-- Forward convex decoupling
#print axioms SomeBounds.Decoupling.orderedSum_eq_zero_of_card_lt
#print axioms SomeBounds.Decoupling.convexDecoupling
#print axioms SomeBounds.Decoupling.convexDecoupling_two
#print axioms SomeBounds.Decoupling.convexDecoupling_canonical
-- Variance of tangent sequences
#print axioms SomeBounds.Decoupling.TangentVariance.variance_identity
#print axioms SomeBounds.Decoupling.TangentVariance.variance_le
#print axioms SomeBounds.Decoupling.TangentVariance.second_moment_le
#print axioms SomeBounds.Decoupling.TangentVariance.Sharp.independent
#print axioms SomeBounds.Decoupling.TangentVariance.Sharp.fair
#print axioms SomeBounds.Decoupling.TangentVariance.Sharp.satisfies
#print axioms SomeBounds.Decoupling.TangentVariance.Sharp.equality
-- Dirksen tail-to-moment & decoupled generic-chaining L_p bounds (Lemmas A.1, A.4, A.5)
#print axioms DirksenMoments.moment_from_tail
#print axioms DirksenMoments.dirksenChainingMoment
-- Discrepancy rounding, finite Dudley / Pollard 7.10, Gram–Schmidt walk, and BBM local L₂-ball
#print axioms LSVRounding.lsvIntegerMatrix
#print axioms FiniteDudley.dudleySubgaussian
#print axioms FiniteDudley.dudleyUniform
#print axioms FiniteDudley.pollard710
#print axioms GramSchmidtWalk.subgaussian_coloring
#print axioms GramSchmidtWalk.gramSchmidt14
#print axioms BBMLocalBall.local_ball
#print axioms MendelsonPartialColoring.mendelson35
-- Hereditary discrepancy for Donsker classes
#print axioms MendelsonPartialColoring.Links.w_pos
#print axioms MendelsonPartialColoring.Links.w_sq
#print axioms MendelsonPartialColoring.Links.w_step
#print axioms MendelsonPartialColoring.Links.cap_step
#print axioms MendelsonPartialColoring.Links.cap_two
#print axioms MendelsonPartialColoring.Links.cap_growth
#print axioms MendelsonPartialColoring.Links.rad_nn
#print axioms MendelsonPartialColoring.Links.rad_sq
#print axioms MendelsonPartialColoring.Links.rad_zero
#print axioms MendelsonPartialColoring.Links.partial_links
#print axioms MendelsonPartialColoring.Links.coin_links
#print axioms SomeBounds.Discrepancy.DonskerColoring.cap_mono
#print axioms SomeBounds.Discrepancy.DonskerColoring.cap_pos
#print axioms SomeBounds.Discrepancy.DonskerColoring.w_ge
#print axioms SomeBounds.Discrepancy.DonskerColoring.rad_le
#print axioms SomeBounds.Discrepancy.DonskerColoring.rad_mono
#print axioms SomeBounds.Discrepancy.DonskerColoring.gamma_le
#print axioms SomeBounds.Discrepancy.DonskerColoring.gamma_nn
#print axioms SomeBounds.Discrepancy.DonskerColoring.small_ge
#print axioms SomeBounds.Discrepancy.DonskerColoring.signed_sub
#print axioms SomeBounds.Discrepancy.DonskerColoring.continuous_signed
#print axioms SomeBounds.Discrepancy.DonskerColoring.Chain.converges
#print axioms SomeBounds.Discrepancy.DonskerColoring.Chain.telescope
#print axioms SomeBounds.Discrepancy.DonskerColoring.Chain.links_size
#print axioms SomeBounds.Discrepancy.DonskerColoring.Chain.link_mem
#print axioms SomeBounds.Discrepancy.DonskerColoring.Chain.root_dom
#print axioms SomeBounds.Discrepancy.DonskerColoring.Chain.finish
#print axioms SomeBounds.Discrepancy.DonskerColoring.Chain.round
#print axioms SomeBounds.Discrepancy.DonskerColoring.fixed_chains
#print axioms SomeBounds.Discrepancy.DonskerColoring.finite_of_costs
#print axioms SomeBounds.Discrepancy.DonskerColoring.Compact.majorizing
#print axioms SomeBounds.Discrepancy.DonskerColoring.bounded_image
#print axioms SomeBounds.Discrepancy.DonskerColoring.costs_nonempty
#print axioms SomeBounds.Discrepancy.DonskerColoring.finite_sample
#print axioms SomeBounds.Discrepancy.DonskerColoring.local_bounded
#print axioms SomeBounds.Discrepancy.DonskerColoring.tail_of_cover
#print axioms SomeBounds.Discrepancy.DonskerColoring.near_self
#print axioms SomeBounds.Discrepancy.DonskerColoring.population_cover
#print axioms SomeBounds.Discrepancy.DonskerColoring.projected_bound
#print axioms SomeBounds.Discrepancy.DonskerColoring.mean_width
#print axioms SomeBounds.Discrepancy.DonskerColoring.mean_tail
#print axioms SomeBounds.Discrepancy.DonskerColoring.OuterMeanLT.add
#print axioms SomeBounds.Discrepancy.DonskerColoring.OuterMeanLT.scale
#print axioms SomeBounds.Discrepancy.DonskerColoring.OuterMeanLT.loosen
#print axioms SomeBounds.Discrepancy.DonskerColoring.outer_of_square
#print axioms SomeBounds.Discrepancy.DonskerColoring.project_sq
#print axioms SomeBounds.Discrepancy.DonskerColoring.envelope_mean
#print axioms SomeBounds.Discrepancy.DonskerColoring.subset_mean
#print axioms SomeBounds.Discrepancy.DonskerColoring.mean_hereditary
#print axioms SomeBounds.Discrepancy.DonskerColoring.hereditary
#print axioms SomeBounds.Discrepancy.DonskerColoring.nearest_cost_iff
#print axioms SomeBounds.Discrepancy.DonskerColoring.hereditary_raw
#print axioms GramSchmidtWalk.TwoRows.tail_coloring
#print axioms MendelsonPartialColoring.Links.balanced_links
#print axioms SomeBounds.Discrepancy.DonskerColoring.dist_scale
#print axioms SomeBounds.Discrepancy.DonskerColoring.gamma_scale_le
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_finite
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_mean_tail
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_mean_hereditary
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_hereditary
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_raw
#print axioms SomeBounds.Discrepancy.DonskerColoring.row_rounding
#print axioms SomeBounds.Discrepancy.DonskerColoring.BalancedAt.round
#print axioms SomeBounds.Discrepancy.DonskerColoring.binary_finite
#print axioms SomeBounds.Discrepancy.DonskerColoring.binary_hereditary
#print axioms SomeBounds.Discrepancy.DonskerColoring.binary_raw
-- Empirical processes (van der Vaart & Wellner: squares GC, Hoffmann–Jørgensen 3rd moment, uniform entropy, symmetric convex hull)
#print axioms DonskerEmpiricalProcess.squaresGC
#print axioms DonskerEmpiricalProcess.thirdMoment
#print axioms DonskerEmpiricalProcess.uniformEntropyRule
#print axioms DonskerEmpiricalProcess.symmetricHullRule

#print axioms HolomorphicFunctionalCalculus.gelfand_hfc_univ
#print axioms HolomorphicFunctionalCalculus.gelfand_hfc

#print axioms RobinsSNMM.telescoping
#print axioms RobinsSNMM.telescoping_increment
#print axioms RobinsSNMM.sequential_mean
#print axioms RobinsSNMM.parallel_trends
#print axioms RobinsSNMM.score_identity
#print axioms RobinsSNMM.orthogonal
#print axioms RobinsSNMM.level_moment
#print axioms RobinsSNMM.increment_moment
#print axioms RobinsSNMM.factor_exchangeability
#print axioms RobinsSNMM.weighted_mean
#print axioms RobinsSNMM.weighted_moment
#print axioms RobinsSNMM.linear_identification
#print axioms RobinsSNMM.weighted_identification

#print axioms RobinsGFormula.Study.Identifies.ipw
#print axioms RobinsGFormula.Study.Identifies.unit_mean
#print axioms RobinsGFormula.Study.Identifies.martingale
#print axioms RobinsGFormula.Study.Identifies.g_formula
#print axioms RobinsGFormula.Study.Identifies.ice
#print axioms RobinsGFormula.Study.Identifies.bias_factual
#print axioms RobinsGFormula.Study.Identifies.bellman
#print axioms RobinsGFormula.Study.Identifies.double_robust
#print axioms RobinsGFormula.Study.Coordinates.trajectory_law
#print axioms RobinsGFormula.Study.Coordinates.trajectory_ipw

#print axioms JumpProcess.Path.stieltjes
#print axioms JumpProcess.Path.telescoping
#print axioms JumpProcess.product
#print axioms JumpProcess.exp_leaving
#print axioms JumpProcess.JumpLaw.martingale
#print axioms JumpProcess.JumpLaw.pqv
#print axioms JumpProcess.JumpLaw.isometry
#print axioms JumpProcess.JumpLaw.dynkin_martingale
#print axioms JumpProcess.JumpLaw.weighted_isometry
#print axioms JumpProcess.ExitLaw.doleans
#print axioms JumpProcess.CAR.marginal_riesz
#print axioms JumpProcess.dr_error
#print axioms JumpProcess.ExitLaw.orthogonality
#print axioms JumpProcess.JumpLaw.bellman_drift
#print axioms JumpProcess.JumpLaw.inverse
#print axioms JumpProcess.variance_domination
#print axioms JumpProcess.marginalized_orthogonality

#print axioms ItoIntegral.natural
#print axioms ItoIntegral.exists_natural
#print axioms ItoIntegral.elem_exact
#print axioms ItoIntegral.elemVec_exact
#print axioms ItoIntegral.pred_of_bounded_left
#print axioms ItoIntegral.pred_atRisk_borel
#print axioms ItoIntegral.ito_isometry
#print axioms ItoIntegral.ito_martingale
#print axioms ItoIntegral.vec_isometry
#print axioms ItoIntegral.vec_martingale
#print axioms ItoIntegral.ito_doleans
#print axioms ItoIntegral.vec_doleans
#print axioms ItoIntegral.ito_mgf
#print axioms ItoIntegral.vec_mgf
#print axioms ItoIntegral.doleans_supermartingale
#print axioms ItoIntegral.stopped_eq
#print axioms ItoIntegral.stopped_mgf
#print axioms ItoIntegral.hit_stopping
#print axioms ItoIntegral.hit_mgf

#print axioms ComplexPhase.integral_cardioidZ
#print axioms ComplexPhase.integral_cardioidZ_pow
#print axioms ComplexPhase.phaseCol_real_coupling
#print axioms ComplexPhase.phaseCol_marginal
#print axioms ComplexPhase.integral_phaseCol
#print axioms ComplexPhase.integral_phaseCol_pow
#print axioms ComplexPhase.integral_W
#print axioms ComplexPhase.variance_W
#print axioms ComplexPhase.integral_W_sq
#print axioms ComplexPhase.integral_pairCol_sq
#print axioms ComplexPhase.modulus_optimal
#print axioms ComplexPhase.essSup_modulus_ge_two
#print axioms ComplexPhase.cardioid_attains

#print axioms ComplexMatrixBernstein.real_rectangular
#print axioms ComplexMatrixBernstein.real_rectangular_sharp
#print axioms ComplexMatrixBernstein.complex_rectangular
#print axioms ComplexMatrixBernstein.phase_weighted
#print axioms ComplexMatrixBernstein.phase_weighted_real
#print axioms ComplexMatrixBernstein.M₀_comp_Q
#print axioms ComplexMatrixBernstein.Q_comp_M₀
#print axioms ComplexMatrixBernstein.norm_M₀_le
#print axioms ComplexMatrixBernstein.norm_Q_le
#print axioms ComplexMatrixBernstein.whitening_condition

-- SomeBounds.Concentration.ComplexBilinearNeumann
#print axioms ComplexBilinearNeumann.bilin_transpose
#print axioms ComplexBilinearNeumann.zero_self_coupling
#print axioms ComplexBilinearNeumann.all_orders_cancellation
#print axioms ComplexBilinearNeumann.cancellation_ae
#print axioms ComplexBilinearNeumann.neumann_eq_bilin
#print axioms ComplexBilinearNeumann.rank_spanning_tree
#print axioms ComplexBilinearNeumann.rank_neumann_ae
#print axioms ComplexBilinearNeumann.rank_truncated

-- SomeBounds.Stochastic.StoppedClockChaining
#print axioms StoppedClockChaining.chain
#print axioms StoppedClockChaining.clock_bound
#print axioms StoppedClockChaining.empirical_bound
#print axioms StoppedClockChaining.part1
#print axioms StoppedClockChaining.part2
#print axioms StoppedClockChaining.stopped_bound
#print axioms StoppedClockChaining.part3_joint
#print axioms StoppedClockChaining.part3

-- SomeBounds.Stochastic.ItoFormula
#print axioms ItoFormula.brownian_variation
#print axioms ItoFormula.integral_variation
#print axioms ItoFormula.ito_formula
#print axioms ItoFormula.ito_formula_one
#print axioms ItoFormula.dynkin_martingale
#print axioms ItoFormula.weighted_ito
#print axioms ItoFormula.bellman_diffusion
#print axioms ItoFormula.bellman_mean
#print axioms ItoFormula.ou_ito
#print axioms ItoFormula.ou_sde
#print axioms ItoFormula.ou_transition
#print axioms ItoFormula.ou_stationary
#print axioms ItoFormula.jump_ito
#print axioms ItoFormula.jump_diffusion_dynkin
#print axioms ItoFormula.compensated_dynkin

-- SomeBounds.Matrix.HilbertOperatorBernstein
#print axioms HilbertOperatorBernstein.exp_le_two_psi
#print axioms HilbertOperatorBernstein.upperTail_intrinsic
#print axioms HilbertOperatorBernstein.norm_intrinsic
#print axioms HilbertOperatorBernstein.norm_eq_iSup_compression
#print axioms HilbertOperatorBernstein.operator_bernstein
#print axioms HilbertOperatorBernstein.operator_quantile
#print axioms HilbertOperatorBernstein.hilbert_bernstein
#print axioms HilbertOperatorBernstein.hilbert_bennett
#print axioms HilbertOperatorBernstein.scalar_bernstein
#print axioms HilbertOperatorBernstein.scalar_bennett
#print axioms HilbertOperatorBernstein.fischerSteinwart68

-- SomeBounds.Matrix.MatrixFreedman
#print axioms MatrixFreedman.conditional_lieb
#print axioms MatrixFreedman.trace_supermartingale
#print axioms MatrixFreedman.master_trace
#print axioms MatrixFreedman.master_maximal
#print axioms MatrixFreedman.freedman_bennett
#print axioms MatrixFreedman.freedman_bennett_norm
#print axioms MatrixFreedman.freedman_maximal
#print axioms MatrixFreedman.freedman_norm_maximal
#print axioms MatrixFreedman.azuma_maximal
#print axioms MatrixFreedman.azuma_norm_maximal
#print axioms MatrixFreedman.intrinsic_freedman
#print axioms MatrixFreedman.intrinsic_freedman_norm
#print axioms MatrixFreedman.rectangular_freedman
#print axioms MatrixFreedman.rectangular_azuma

-- SomeBounds.Concentration.MartingaleConcentration
#print axioms MartingaleConcentration.ville_finite
#print axioms MartingaleConcentration.ville
#print axioms MartingaleConcentration.doob_L2
#print axioms MartingaleConcentration.doob_L2_real
#print axioms MartingaleConcentration.doob_L2_stopped
#print axioms MartingaleConcentration.doob_L2_increments
#print axioms MartingaleConcentration.azuma_max
#print axioms MartingaleConcentration.azuma_max_two_sided
#print axioms MartingaleConcentration.predictable_azuma
#print axioms MartingaleConcentration.freedman_bennett
#print axioms MartingaleConcentration.freedman_bennett_anytime
#print axioms MartingaleConcentration.freedman
#print axioms MartingaleConcentration.freedman_anytime
#print axioms MartingaleConcentration.freedman_two_sided
#print axioms MartingaleConcentration.freedman_two_sided_anytime
#print axioms MartingaleConcentration.robbins
#print axioms MartingaleConcentration.subgaussian_robbins
#print axioms MartingaleConcentration.predictable_robbins
#print axioms MartingaleConcentration.stitched_boundary
#print axioms MartingaleConcentration.stitched_exponential

-- SomeBounds.Interfaces.SubGaussian
#print axioms SomeBounds.SubGaussian.iff_stoppedClock_SG
#print axioms SomeBounds.SubGaussian.iff_SLT_isSubGaussian
#print axioms SomeBounds.SubGaussian.iff_hasSubGaussianPsi2Bound
#print axioms SomeBounds.SubGaussian.add_of_indep
#print axioms SomeBounds.SubGaussian.sum_of_iIndepFun
#print axioms SomeBounds.SubGaussian.tail_two_sided
#print axioms SomeBounds.SubGaussian.of_bounded
#print axioms SomeBounds.SubGaussian.rademacher_subGaussian
#print axioms SomeBounds.SubGaussian.toMultiplierProcess_rows
#print axioms SomeBounds.SubGaussian.ofMultiplierProcess_rows
#print axioms SomeBounds.SubGaussian.toQuadraticDecoupling_rows
#print axioms SomeBounds.SubGaussian.ofQuadraticDecoupling_rows
#print axioms SomeBounds.SubGaussian.toMartingale_subgaussian_robbins

-- SomeBounds.Interfaces.Covering
#print axioms SomeBounds.Covering.packingNumber_two_mul_le_coveringNumber
#print axioms SomeBounds.Covering.coveringNumber_le_packingNumber
#print axioms SomeBounds.Covering.finiteDudley_packing_eq_mendelson
#print axioms SomeBounds.Covering.finiteDudley_packing_bridge
#print axioms SomeBounds.Covering.finiteDudley_hasNet_bridge
#print axioms SomeBounds.Covering.dualSudakov_bridge
#print axioms SomeBounds.Covering.stoppedClock_nets_of_covering

-- SomeBounds.Interfaces.Bernstein
#print axioms SomeBounds.Bernstein.bennettTail_le_bernsteinTail
#print axioms SomeBounds.Bernstein.rowNormBernstein_dirksen_iff_quadratic
#print axioms SomeBounds.Bernstein.scalar
#print axioms SomeBounds.Bernstein.hilbert
#print axioms SomeBounds.Bernstein.matrix_intrinsic_sharp
#print axioms SomeBounds.Bernstein.complex_matrix_intrinsic
#print axioms SomeBounds.Bernstein.hilbert_operator
#print axioms SomeBounds.Bernstein.rkhs_whitened_covariance
#print axioms SomeBounds.Bernstein.martingale_freedman_two_sided
#print axioms SomeBounds.Bernstein.martingale_doob_L2
#print axioms SomeBounds.Bernstein.martingale_robbins
#print axioms SomeBounds.Bernstein.matrix_freedman_norm
#print axioms SomeBounds.Bernstein.matrix_freedman_intrinsic
#print axioms SomeBounds.Bernstein.matrix_freedman_rectangular
#print axioms SomeBounds.Bernstein.matrix_azuma_rectangular

#print axioms SomeBounds.Discrepancy.jointColoring
#print axioms SomeBounds.Discrepancy.UniformWeightedEvent.unweighted
#print axioms SomeBounds.Discrepancy.sampleBudget_div_le
#print axioms SomeBounds.Discrepancy.cover_at_resolution

#print axioms SomeBounds.MEstimation.mean_concave
#print axioms SomeBounds.MEstimation.three_radii
#print axioms SomeBounds.MEstimation.variance_transfer
#print axioms SomeBounds.MEstimation.norm_comparison_on_event
#print axioms SomeBounds.MEstimation.enlargement_slack

#print axioms SomeBounds.MEstimation.offset_localization_abstract
#print axioms SomeBounds.MEstimation.iSup_offsetXi_eq_neg_iInf
#print axioms SomeBounds.MEstimation.three_point

#print axioms SomeBounds.MEstimation.Prediction.peak_and_fit
#print axioms SomeBounds.MEstimation.Prediction.attained
#print axioms SomeBounds.MEstimation.Prediction.relative_cost
#print axioms SomeBounds.MEstimation.Prediction.no_variation
#print axioms SomeBounds.MEstimation.Prediction.close_to_peak
#print axioms SomeBounds.MEstimation.Prediction.sample_limits
#print axioms SomeBounds.MEstimation.Prediction.expected_limits
#print axioms SomeBounds.MEstimation.Prediction.optimizer
#print axioms SomeBounds.MEstimation.Prediction.sample_event
#print axioms SomeBounds.MEstimation.Prediction.fixed_budget
#print axioms SomeBounds.MEstimation.Prediction.integrated_upper
#print axioms SomeBounds.MEstimation.Prediction.sample_upper
#print axioms SomeBounds.MEstimation.Prediction.quadratic_event

#print axioms SomeBounds.MEstimation.modulus_concave
#print axioms SomeBounds.MEstimation.modulus_mono
#print axioms SomeBounds.MEstimation.own_radius
#print axioms SomeBounds.MEstimation.offset_strict
#print axioms SomeBounds.MEstimation.comparison_gap
#print axioms SomeBounds.MEstimation.fitted_max
#print axioms SomeBounds.MEstimation.near_optimal_radii

#print axioms SomeBounds.MEstimation.quadratic_comparison
#print axioms SomeBounds.MEstimation.comparison
#print axioms SomeBounds.MEstimation.tamed_integral
#print axioms SomeBounds.MEstimation.subgradient
#print axioms SomeBounds.MEstimation.quadratic_gap
#print axioms SomeBounds.MEstimation.transfer_gap
#print axioms SomeBounds.MEstimation.clip_row
#print axioms SomeBounds.MEstimation.convex_radius
#print axioms SomeBounds.MEstimation.product_gap

-- Graph-informed API cleanup (Orlicz-MGF conversions & shared helpers)
#print axioms DirksenMoments.mgf_of_psi
#print axioms DirksenMoments.psi_of_mgf_pos
#print axioms DirksenMoments.psi_of_mgf
#print axioms SomeBounds.SubGaussian.mgf_of_psi2
#print axioms SomeBounds.SubGaussian.isSubGaussian_of_psi2
#print axioms SomeBounds.SubGaussian.psi2_of_mgf
#print axioms SomeBounds.SubGaussian.psi2_of_mgf_pos
#print axioms SomeBounds.SubGaussian.psi2_of_isSubGaussian
#print axioms GenericChaining.geometric_budget
#print axioms GenericChaining.start_level
#print axioms MatrixDeviation.exp_remainder
#print axioms MatrixDeviation.psi2_of_tail

-- Decoupling library headline targets (Items 1–31, facades & post-139654 frontier)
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
#print axioms SomeBounds.Decoupling.Chaos.randomize_canonical_process
#print axioms SomeBounds.Decoupling.Chaos.randomize_partial_lower
#print axioms SomeBounds.Decoupling.Chaos.randomize_partial_upper
#print axioms SomeBounds.Decoupling.Chaos.randomize_signed_tail
#print axioms SomeBounds.Decoupling.Chaos.randomize_signed_tail_order_one
#print axioms SomeBounds.Decoupling.Chaos.randomize_unsigned_tail_closed
#print axioms SomeBounds.Decoupling.Chaos.randomize_unsigned_tail_one_long_block
#print axioms SomeBounds.Decoupling.Chaos.randomize_unsigned_tail_small
#print axioms SomeBounds.Decoupling.Chaos.randomize_unsigned_tail_all_thresholds
#print axioms SomeBounds.Decoupling.Chaos.randomize_unsigned_tail_adjacent
#print axioms SomeBounds.Decoupling.Chaos.randomize_unsigned_tail_adjacent_sharp
#print axioms SomeBounds.Decoupling.Chaos.randomize_unsigned_tail_complementary
#print axioms SomeBounds.Decoupling.Chaos.randomize_unsigned_tail_complementary_order_two
#print axioms SomeBounds.Decoupling.Chaos.bonami_moment
#print axioms SomeBounds.Decoupling.Chaos.bonami_lower_tail
#print axioms SomeBounds.Decoupling.Chaos.sign_poly_max_log
#print axioms SomeBounds.Decoupling.Chaos.sign_poly_covering_sup
#print axioms SomeBounds.Decoupling.Chaos.rosenthal_nonnegative
#print axioms SomeBounds.Decoupling.Chaos.rosenthal_canonical
#print axioms SomeBounds.Decoupling.Chaos.rosenthal_canonical_low
#print axioms SomeBounds.Decoupling.Chaos.hj_low_original_quantile
#print axioms SomeBounds.Decoupling.Chaos.order_two_moment
#print axioms SomeBounds.Decoupling.Chaos.order_two_exponential_tail
#print axioms SomeBounds.Decoupling.Chaos.higher_order_banach_moment_tail
#print axioms SomeBounds.Decoupling.Chaos.higher_order_scalar_table_summed
#print axioms SomeBounds.Decoupling.Chaos.higher_order_scalar_moment_grid
#print axioms SomeBounds.Decoupling.Chaos.higher_order_scalar_order_tail_grid
#print axioms SomeBounds.Decoupling.Chaos.higher_order_scalar_threshold_tail_grid
#print axioms SomeBounds.Decoupling.IndependentSums.levy_maximal
#print axioms SomeBounds.Decoupling.IndependentSums.hoffmann_jorgensen_moment
#print axioms SomeBounds.Decoupling.IndependentSums.khinchin_kahane
#print axioms SomeBounds.Decoupling.IndependentSums.latala_nonnegative
#print axioms SomeBounds.Decoupling.IndependentSums.latala_symmetric
#print axioms SomeBounds.Decoupling.IndependentSums.nonnegative_copies_second_moment
#print axioms SomeBounds.Decoupling.IndependentSums.horvitz_thompson_second_moment
#print axioms SomeBounds.Decoupling.IndependentSums.nonnegative_copies_sharp
#print axioms SomeBounds.Decoupling.Stopping.wald_first
#print axioms SomeBounds.Decoupling.Stopping.wald_second
#print axioms SomeBounds.Decoupling.Stopping.stopped_max_powers
#print axioms SomeBounds.Decoupling.Stopping.stopped_max_powers_unbounded
#print axioms SomeBounds.Decoupling.Stopping.stopped_ustat_martingale
#print axioms SomeBounds.Decoupling.Stopping.stopped_ustat_bounded_mean_zero
#print axioms SomeBounds.Decoupling.Stopping.stopped_ustat_maximal_le_two
#print axioms SomeBounds.Decoupling.Stopping.martingale_running_paths
#print axioms SomeBounds.Decoupling.Stopping.martingale_running_paths_limit
#print axioms SomeBounds.Decoupling.Stopping.ville_exact_crossing
#print axioms SomeBounds.Decoupling.Stopping.ville_exact_deductions_nonneg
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
#print axioms SomeBounds.Decoupling.Martingales.burkholder_differential_subordination
#print axioms SomeBounds.Decoupling.Martingales.burkholder_predictable_signs
#print axioms SomeBounds.Decoupling.Martingales.martingale_max_square_equiv
#print axioms SomeBounds.Decoupling.Martingales.martingale_rosenthal_upper
#print axioms SomeBounds.Decoupling.Martingales.martingale_rosenthal_lower
#print axioms SomeBounds.Decoupling.Martingales.self_normalized_upper
#print axioms SomeBounds.Decoupling.Martingales.self_normalized_ratio

-- Simultaneous sparse quadratic bound on finite grids (SDID)
#print axioms GenericChaining.sparse_gram_tail
#print axioms GenericChaining.sparse_gram_grid
#print axioms GenericChaining.sparse_gram_rate_grid

-- Bounded scalar one-grid expected-maximum decoupling (Adamczak Lemma 10 / Theorem 6)
#print axioms SomeBounds.Decoupling.LargeTerms.Rows.Array.expected_maximum
#print axioms SomeBounds.Decoupling.SectionMaximum.one_term
#print axioms SomeBounds.Decoupling.SectionMaximum.moment

-- Mendelson hereditary discrepancy for countable classes with finite initial cost and vanishing population gamma tails
#print axioms SomeBounds.Discrepancy.Mendelson.assemble
#print axioms SomeBounds.Discrepancy.Mendelson.countable_of_nets
#print axioms SomeBounds.Discrepancy.Mendelson.countable_gamma
#print axioms SomeBounds.Discrepancy.Mendelson.countable_cutoff
#print axioms SomeBounds.Discrepancy.Mendelson.countable_full
#print axioms SomeBounds.Discrepancy.Mendelson.countable_hereditary
#print axioms SomeBounds.Discrepancy.Mendelson.population_hereditary

-- Item 28: one-call constructed scalar tangent wrappers
#print axioms SomeBounds.Decoupling.Martingales.tangent_rectangles
#print axioms SomeBounds.Decoupling.Martingales.constructed_tangent_scalar_moment_le
#print axioms SomeBounds.Decoupling.Martingales.constructed_tangent_scalar_controlled_le
#print axioms SomeBounds.Decoupling.Martingales.exists_tangent_scalar_decoupling
#print axioms SomeBounds.Decoupling.Martingales.exists_tangent_scalar_moment_le

-- Item 14: a.e.-bounded order-two kernels and Hilbert operator / bilinear equivalence
#print axioms SomeBounds.Decoupling.Chaos.order_two_operator_iff_bilinear
#print axioms SomeBounds.Decoupling.Chaos.order_two_clip_assumptions
#print axioms SomeBounds.Decoupling.Chaos.order_two_four_terms_ae
#print axioms SomeBounds.Decoupling.Chaos.order_two_moment_ae
#print axioms SomeBounds.Decoupling.Chaos.order_two_exponential_tail_ae
#print axioms SomeBounds.Decoupling.Chaos.order_two_tail_min_ae

-- Item 12: Dudley entropy-integral and Gamma-function polynomial covering bounds
#print axioms SomeBounds.Decoupling.Chaos.sign_poly_dyadic_le_dudley_integral
#print axioms SomeBounds.Decoupling.Chaos.sign_poly_dudley_integral_chain
#print axioms SomeBounds.Decoupling.Chaos.sign_poly_dudley_integral_sup
#print axioms SomeBounds.Decoupling.Chaos.sign_poly_entropy_integral_le
#print axioms SomeBounds.Decoupling.Chaos.sign_poly_gamma_chain
#print axioms SomeBounds.Decoupling.Chaos.sign_poly_gamma_sup

-- Mendelson Gaussian pregaussian bridge and sample-path transfer (6 modules, 10 public declarations)
#print axioms SomeBounds.Discrepancy.Mendelson.Gaussian.factor_pos
#print axioms SomeBounds.Discrepancy.Mendelson.Gaussian.finite_width
#print axioms SomeBounds.Discrepancy.Mendelson.Local.FiniteCost.nets
#print axioms SomeBounds.Discrepancy.Mendelson.Local.tendsto_gamma
#print axioms SomeBounds.Discrepancy.Mendelson.Pregaussian.comp
#print axioms SomeBounds.Discrepancy.Mendelson.Pregaussian.costs_gamma
#print axioms SomeBounds.Discrepancy.Mendelson.pregaussian_hereditary
#print axioms SomeBounds.Discrepancy.Mendelson.PointwiseCore.transfer
#print axioms SomeBounds.Discrepancy.Mendelson.pointwise_hereditary
#print axioms SomeBounds.Discrepancy.Mendelson.pregaussian_pointwise_hereditary

-- Item 15b: Adamczak original ungridded block L2 section norms (bounded real case, K_d^p on pth moment)
#print axioms SomeBounds.Decoupling.Chaos.higher_order_scalar_native_moment
#print axioms SomeBounds.Decoupling.Chaos.higher_order_scalar_native_maximal_lp
#print axioms SomeBounds.Decoupling.Chaos.higher_order_scalar_native_moment_of_lp
#print axioms SomeBounds.Decoupling.Chaos.higher_order_scalar_native_order_tail
#print axioms SomeBounds.Decoupling.Chaos.higher_order_scalar_native_threshold_tail

-- Common admissible chain for two pullback pseudometrics
#print axioms GenericChaining.Admissible.common

-- Mixed two-distance chaining tails (single chain and two separate chains via CommonChain)
#print axioms GenericChaining.mixed_chaining_tail
#print axioms GenericChaining.mixed_chaining_tail_dist
#print axioms GenericChaining.mixed_chaining_tail_of_chains

-- Donsker Gaussian multiplier bridge (product-coordinate canonical and Pointwise routes, 37 public theorems)
#print axioms SomeBounds.Discrepancy.DonskerColoring.measurePreserving_sampleRow
#print axioms SomeBounds.Discrepancy.DonskerColoring.canonicalIID
#print axioms SomeBounds.Discrepancy.DonskerColoring.canonical_row_outer_eq
#print axioms SomeBounds.Discrepancy.DonskerColoring.donsker_of_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.gaussianMultiplier_of_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.gaussianMultiplier_of_pointwise
#print axioms SomeBounds.Discrepancy.DonskerColoring.gaussianMultiplierRule_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.gaussianMultiplierRule_of_pointwise
#print axioms SomeBounds.Discrepancy.DonskerColoring.gaussianMultiplierRule_of_canonical_witness
#print axioms SomeBounds.Discrepancy.DonskerColoring.mean_width_of_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.mean_tail_of_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.mean_width_of_pointwise
#print axioms SomeBounds.Discrepancy.DonskerColoring.mean_tail_of_pointwise
#print axioms SomeBounds.Discrepancy.DonskerColoring.mean_hereditary_of_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.hereditary_of_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.hereditary_raw_of_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.hereditary_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.hereditary_raw_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.mean_hereditary_of_pointwise
#print axioms SomeBounds.Discrepancy.DonskerColoring.hereditary_of_pointwise
#print axioms SomeBounds.Discrepancy.DonskerColoring.hereditary_raw_of_pointwise
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_mean_tail_of_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_mean_hereditary_of_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_hereditary_of_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_raw_of_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_hereditary_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_raw_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_mean_tail_of_pointwise
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_mean_hereditary_of_pointwise
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_hereditary_of_pointwise
#print axioms SomeBounds.Discrepancy.DonskerColoring.weighted_raw_of_pointwise
#print axioms SomeBounds.Discrepancy.DonskerColoring.binary_hereditary_of_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.binary_raw_of_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.binary_hereditary_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.binary_raw_canonical
#print axioms SomeBounds.Discrepancy.DonskerColoring.binary_hereditary_of_pointwise
#print axioms SomeBounds.Discrepancy.DonskerColoring.binary_raw_of_pointwise

-- Gaussian comparison, concentration and decoupling
#print axioms FoML.ToMathlib.integral_iSup_linear_le
#print axioms FoML.ToMathlib.integral_iSup_mulVec_le
#print axioms FoML.ToMathlib.integral_mulVec_mul_eq_sum_integral
#print axioms FoML.ToMathlib.integral_mul_gaussianReal_eq_integral_deriv
#print axioms FoML.ToMathlib.integral_mul_stdGaussianPi_eq_integral_partial
#print axioms GaussianLipConcen.gaussian_lipschitz_concentration
#print axioms GaussianLipConcen.lipschitz_cgf_bound
#print axioms SomeBounds.Decoupling.Adjacent.every_threshold
#print axioms SomeBounds.Decoupling.Adjacent.long_window
#print axioms SomeBounds.Decoupling.Adjacent.sharp_tail
#print axioms SomeBounds.Decoupling.Complementary.one_pair
#print axioms SomeBounds.Decoupling.Complementary.order_two
#print axioms SomeBounds.Decoupling.Complementary.strict_window
#print axioms SomeBounds.Decoupling.GeneralMoment.moment_tail
#print axioms SomeBounds.Decoupling.LargeTerms.Low.hoffmann_jorgensen
#print axioms SomeBounds.Decoupling.Rare.failure
#print axioms SomeBounds.Decoupling.ScalarSections.grid_le
#print axioms SomeBounds.Decoupling.Singletons.strict
#print axioms SomeBounds.Decoupling.StoppedBlocks.finite_ae
#print axioms SomeBounds.Decoupling.TableTransfer.mean_eq
#print axioms SomeBounds.Decoupling.TableTransfer.moment
#print axioms SomeBounds.Decoupling.TableTransfer.order_tail
#print axioms SomeBounds.Decoupling.TableTransfer.paired
#print axioms SomeBounds.Decoupling.TableTransfer.summed
#print axioms SomeBounds.Decoupling.TableTransfer.threshold_tail
#print axioms SomeBounds.Decoupling.Travel.uniform_moment
#print axioms SomeBounds.Decoupling.Tree.failure
#print axioms SomeBounds.Decoupling.UniformTail.fixed_mean
#print axioms SomeBounds.Decoupling.UniformTail.pair_total
#print axioms SomeBounds.Decoupling.UniformTail.uniform_tail
#print axioms SomeBounds.Decoupling.WholeRange.every_threshold
#print axioms dudley

#print axioms SomeBounds.HilbertMartingaleFreedman.HilbertDifferences.adapted
#print axioms SomeBounds.HilbertMartingaleFreedman.HilbertDifferences.adapted_pinelis
#print axioms SomeBounds.HilbertMartingaleFreedman.HilbertDifferences.adapted_totalV
#print axioms SomeBounds.HilbertMartingaleFreedman.HilbertDifferences.adapted_totalY
#print axioms SomeBounds.HilbertMartingaleFreedman.HilbertDifferences.bound
#print axioms SomeBounds.HilbertMartingaleFreedman.HilbertDifferences.centered
#print axioms SomeBounds.HilbertMartingaleFreedman.HilbertDifferences.intSq
#print axioms SomeBounds.HilbertMartingaleFreedman.HilbertDifferences.intY
#print axioms SomeBounds.HilbertMartingaleFreedman.HilbertDifferences.nonneg_L
#print axioms SomeBounds.HilbertMartingaleFreedman.HilbertDifferences.nonneg_V
#print axioms SomeBounds.HilbertMartingaleFreedman.HilbertDifferences.pred_V
#print axioms SomeBounds.HilbertMartingaleFreedman.HilbertDifferences.var_le
#print axioms SomeBounds.HilbertMartingaleFreedman.OperatorMartingaleData.adapted
#print axioms SomeBounds.HilbertMartingaleFreedman.OperatorMartingaleData.bound
#print axioms SomeBounds.HilbertMartingaleFreedman.OperatorMartingaleData.centered
#print axioms SomeBounds.HilbertMartingaleFreedman.OperatorMartingaleData.intZ
#print axioms SomeBounds.HilbertMartingaleFreedman.OperatorMartingaleData.nonneg_L
#print axioms SomeBounds.HilbertMartingaleFreedman.OperatorMartingaleData.pos_v
#print axioms SomeBounds.HilbertMartingaleFreedman.OperatorMartingaleData.summable
#print axioms SomeBounds.HilbertMartingaleFreedman.OperatorMartingaleData.symmetric
#print axioms SomeBounds.HilbertMartingaleFreedman.OperatorMartingaleData.variance_le
#print axioms SomeBounds.HilbertMartingaleFreedman.OperatorMartingaleData.weights
#print axioms SomeBounds.HilbertMartingaleFreedman.cosh_step
#print axioms SomeBounds.HilbertMartingaleFreedman.freeze_normed
#print axioms SomeBounds.HilbertMartingaleFreedman.hilbert_freedman_bennett_maximal
#print axioms SomeBounds.HilbertMartingaleFreedman.hilbert_freedman_maximal
#print axioms SomeBounds.HilbertMartingaleFreedman.norm_sectionCompression_le
#print axioms SomeBounds.HilbertMartingaleFreedman.operator_freedman
#print axioms SomeBounds.HilbertMartingaleFreedman.pinelisProcess_nonneg
#print axioms SomeBounds.HilbertMartingaleFreedman.pinelisProcess_zero
#print axioms SomeBounds.HilbertMartingaleFreedman.pinelis_supermartingale
#print axioms SomeBounds.IndependentProcesses.Pn_add
#print axioms SomeBounds.IndependentProcesses.Pn_mono
#print axioms SomeBounds.IndependentProcesses.Pn_nonneg
#print axioms SomeBounds.IndependentProcesses.Pn_smul
#print axioms SomeBounds.IndependentProcesses.Pn_sq_le
#print axioms SomeBounds.IndependentProcesses.Pn_sum_comm
#print axioms SomeBounds.IndependentProcesses.efron_stein_countable
#print axioms SomeBounds.IndependentProcesses.efron_stein_family
#print axioms SomeBounds.IndependentProcesses.efron_stein_family_printed
#print axioms SomeBounds.IndependentProcesses.extend_convex
#print axioms SomeBounds.IndependentProcesses.ghost_convex
#print axioms SomeBounds.IndependentProcesses.ghost_convex_abs
#print axioms SomeBounds.IndependentProcesses.ghost_convex_abs_countable
#print axioms SomeBounds.IndependentProcesses.ghost_convex_abs_countable_prod
#print axioms SomeBounds.IndependentProcesses.ghost_convex_centered
#print axioms SomeBounds.IndependentProcesses.ghost_convex_countable
#print axioms SomeBounds.IndependentProcesses.ghost_convex_countable_prod
#print axioms SomeBounds.IndependentProcesses.iSup_Pn_nonneg
#print axioms SomeBounds.IndependentProcesses.iSup_abs_nonneg
#print axioms SomeBounds.IndependentProcesses.iSup_sgn_abs
#print axioms SomeBounds.IndependentProcesses.integrable_iSup
#print axioms SomeBounds.IndependentProcesses.max_iSup_abs
#print axioms SomeBounds.IndependentProcesses.max_two_iSup_abs
#print axioms SomeBounds.IndependentProcesses.measurable_supPn
#print axioms SomeBounds.IndependentProcesses.memLp_of_rhs
#print axioms SomeBounds.IndependentProcesses.posSq_add
#print axioms SomeBounds.IndependentProcesses.posSq_mono
#print axioms SomeBounds.IndependentProcesses.posSq_pair
#print axioms SomeBounds.IndependentProcesses.prefix_sup_eq
#print axioms SomeBounds.IndependentProcesses.prefix_tendsto_prod
#print axioms SomeBounds.IndependentProcesses.replacement_sum
#print axioms SomeBounds.IndependentProcesses.sgn_false
#print axioms SomeBounds.IndependentProcesses.sgn_not
#print axioms SomeBounds.IndependentProcesses.sgn_true
#print axioms SomeBounds.IndependentProcesses.sq_le_signs
#print axioms SomeBounds.IndependentProcesses.sum_signs_posSq
#print axioms SomeBounds.IndependentProcesses.variance_envelope
#print axioms SomeBounds.Symmetrizable.CondSymmetrizable.fiber
#print axioms SomeBounds.Symmetrizable.CondSymmetrizable.fiber_averageLaw_ref_eq
#print axioms SomeBounds.Symmetrizable.CondSymmetrizable.fiber_rademacher_sq_eq
#print axioms SomeBounds.Symmetrizable.CondSymmetrizable.fiber_symmetrize_frozen
#print axioms SomeBounds.Symmetrizable.CondSymmetrizable.meas_apply
#print axioms SomeBounds.Symmetrizable.CondSymmetrizable.prob
#print axioms SomeBounds.Symmetrizable.CondSymmetrizable.step
#print axioms SomeBounds.Symmetrizable.StepKernel.condSymmetrizable_of_independent
#print axioms SomeBounds.Symmetrizable.StepKernel.law
#print axioms SomeBounds.Symmetrizable.StepKernel.meas_apply
#print axioms SomeBounds.Symmetrizable.StepKernel.prob
#print axioms SomeBounds.Symmetrizable.averageLaw_ref_eq
#print axioms SomeBounds.Symmetrizable.c_S_pos
#print axioms SomeBounds.Symmetrizable.c_V_pos
#print axioms SomeBounds.Symmetrizable.card_bool_fun
#print axioms SomeBounds.Symmetrizable.cosh_le_exp_sq_div_two
#print axioms SomeBounds.Symmetrizable.exists_stepKernel
#print axioms SomeBounds.Symmetrizable.fixed_center
#print axioms SomeBounds.Symmetrizable.hasSquareMgfBound_of_quota
#print axioms SomeBounds.Symmetrizable.independent_assignment
#print axioms SomeBounds.Symmetrizable.independent_rows
#print axioms SomeBounds.Symmetrizable.inid_symmetrize_id
#print axioms SomeBounds.Symmetrizable.integral_rademacherAvg_exp_le_of_squareMgfBound
#print axioms SomeBounds.Symmetrizable.integral_rademacher_sq_eq
#print axioms SomeBounds.Symmetrizable.integral_ref_eq
#print axioms SomeBounds.Symmetrizable.isPowerLoss_isConvexMonotone
#print axioms SomeBounds.Symmetrizable.loss_ok
#print axioms SomeBounds.Symmetrizable.marginal_eq
#print axioms SomeBounds.Symmetrizable.meas_U
#print axioms SomeBounds.Symmetrizable.meas_ref
#print axioms SomeBounds.Symmetrizable.prob_sup_ge_le
#print axioms SomeBounds.Symmetrizable.rademacherAvg_const
#print axioms SomeBounds.Symmetrizable.rademacherAvg_exp_eq_prod_cosh
#print axioms SomeBounds.Symmetrizable.rademacherAvg_exp_le
#print axioms SomeBounds.Symmetrizable.rademacherAvg_exp_le_of_envelope
#print axioms SomeBounds.Symmetrizable.rademacherAvg_mono
#print axioms SomeBounds.Symmetrizable.rademacherAvg_sq_eq_sum_sq
#print axioms SomeBounds.Symmetrizable.separate_draws
#print axioms SomeBounds.Symmetrizable.sgn_mul_self
#print axioms SomeBounds.Symmetrizable.sgn_not
#print axioms SomeBounds.Symmetrizable.sgn_sq
#print axioms SomeBounds.Symmetrizable.sum_sgn_mul_sgn_of_ne
#print axioms SomeBounds.Symmetrizable.symmetrizable_inid
#print axioms SomeBounds.Symmetrizable.symmetrize_pos
#print axioms SomeBounds.Symmetrizable.uniform_rows
#print axioms SomeBounds.Symmetrizable.var_sup_le

#print axioms SomeBounds.Symmetrizable.CondSymmetrizable.hilbert_condLExp
#print axioms SomeBounds.Symmetrizable.CondSymmetrizable.hilbert_fiber
#print axioms SomeBounds.Symmetrizable.StepKernel.conditional_integral
#print axioms SomeBounds.Symmetrizable.StepKernel.conditional_lintegral
#print axioms SomeBounds.Symmetrizable.StepKernel.independent_hilbert_condLExp
#print axioms SomeBounds.Symmetrizable.hilbert_second_moment
#print axioms SomeBounds.Symmetrizable.independent_second_moment

/-! ## Uniform permutations and independent reference ranks -/
#print axioms SomeBounds.PermutationSymmetrization.Coupling.centered_eq
#print axioms SomeBounds.PermutationSymmetrization.Coupling.comparison
#print axioms SomeBounds.PermutationSymmetrization.Coupling.couple_law
#print axioms SomeBounds.PermutationSymmetrization.Coupling.couple_mean
#print axioms SomeBounds.PermutationSymmetrization.Coupling.exists_compatible
#print axioms SomeBounds.PermutationSymmetrization.Coupling.hit_ge
#print axioms SomeBounds.PermutationSymmetrization.Coupling.iid_sum_zero
#print axioms SomeBounds.PermutationSymmetrization.Coupling.image_card_sum
#print axioms SomeBounds.PermutationSymmetrization.Coupling.jensen
#print axioms SomeBounds.PermutationSymmetrization.Coupling.perm_apply_sum
#print axioms SomeBounds.PermutationSymmetrization.Coupling.perm_pair_sum
#print axioms SomeBounds.PermutationSymmetrization.Coupling.scale_ge
#print axioms SomeBounds.PermutationSymmetrization.Coupling.shrink_ge
#print axioms SomeBounds.PermutationSymmetrization.Coupling.supTest_convex
#print axioms SomeBounds.PermutationSymmetrization.FlatLaw.expectation
#print axioms SomeBounds.PermutationSymmetrization.FlatLaw.integral
#print axioms SomeBounds.PermutationSymmetrization.FlatLaw.pos
#print axioms SomeBounds.PermutationSymmetrization.FlatLaw.prod_integral
#print axioms SomeBounds.PermutationSymmetrization.assignment_of_laws
#print axioms SomeBounds.PermutationSymmetrization.average_comparison
#print axioms SomeBounds.PermutationSymmetrization.cD_ge
#print axioms SomeBounds.PermutationSymmetrization.compare_rank_countable
#print axioms SomeBounds.PermutationSymmetrization.compare_rank_loss
#print axioms SomeBounds.PermutationSymmetrization.compare_uncentered
#print axioms SomeBounds.PermutationSymmetrization.duembgen
#print axioms SomeBounds.PermutationSymmetrization.finiteMean_mono
#print axioms SomeBounds.PermutationSymmetrization.flat_draws
#print axioms SomeBounds.PermutationSymmetrization.independent_max_variance
#print axioms SomeBounds.PermutationSymmetrization.independent_pairs
#print axioms SomeBounds.PermutationSymmetrization.integrable_average
#print axioms SomeBounds.PermutationSymmetrization.integral_average
#print axioms SomeBounds.PermutationSymmetrization.permutation_marginal
#print axioms SomeBounds.PermutationSymmetrization.permutation_signed
#print axioms SomeBounds.PermutationSymmetrization.prefixArray_centered
#print axioms SomeBounds.PermutationSymmetrization.prefixComparison
#print axioms SomeBounds.PermutationSymmetrization.prefix_signed
#print axioms SomeBounds.PermutationSymmetrization.processMax_memLp
#print axioms SomeBounds.PermutationSymmetrization.reference_sign
#print axioms SomeBounds.PermutationSymmetrization.test_max
#print axioms SomeBounds.PermutationSymmetrization.upper_permutation
#print axioms SomeBounds.PermutationSymmetrization.variance_max_sum
#print axioms SomeBounds.PermutationSymmetrization.variance_mixture
#print axioms SomeBounds.PermutationSymmetrization.variance_permuted_empirical
#print axioms SomeBounds.PermutationSymmetrization.variance_permuted_finite
#print axioms SomeBounds.PermutationSymmetrization.variance_random_rows
#print axioms SomeBounds.PermutationSymmetrization.variance_rank_average
#print axioms SomeBounds.RandomTransposition.poincare
#print axioms SomeBounds.RandomTransposition.poincare_positive
#print axioms SomeBounds.RandomTransposition.spectral_gap
#print axioms SomeBounds.Symmetrizable.permuted_assignment
