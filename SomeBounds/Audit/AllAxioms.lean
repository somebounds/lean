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
import SomeBounds.Matrix.CausalAR
import SomeBounds.Matrix.MatrixDeviation
import SomeBounds.EmpiricalProcess.MultiplierProcess
import SomeBounds.Matrix.QuadraticDecoupling
import SomeBounds.Chaining.DirksenMoments
import SomeBounds.Discrepancy.LSVRounding
import SomeBounds.Chaining.FiniteDudley
import SomeBounds.Discrepancy.GramSchmidtWalk
import SomeBounds.Concentration.BBMLocalBall
import SomeBounds.Discrepancy.MendelsonPartialColoring
import SomeBounds.EmpiricalProcess.DonskerEmpiricalProcess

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
-- Empirical multiplier process inequality (Mendelson 2016 Theorem 4.4)
#print axioms MultiplierProcess.multiplierProcess
#print axioms MultiplierProcess.mendelsonMultiplier
-- Quadratic decoupling (Vershynin Thm 6.1.1 + Gaussian chaos diagonal comparison)
#print axioms QuadraticDecoupling.offDiagonal
#print axioms QuadraticDecoupling.diagonalComparison
#print axioms QuadraticDecoupling.quadraticDecoupling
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
-- Empirical processes (van der Vaart & Wellner: squares GC, Hoffmann–Jørgensen 3rd moment, uniform entropy, symmetric convex hull)
#print axioms DonskerEmpiricalProcess.squaresGC
#print axioms DonskerEmpiricalProcess.thirdMoment
#print axioms DonskerEmpiricalProcess.uniformEntropyRule
#print axioms DonskerEmpiricalProcess.symmetricHullRule
