# SomeBounds

Some probability inequalities and statistical inference theorems in Lean 4.

- David suggested some problems and gave feedback. AI agents did the mathematical and Lean work. See [sources and credits](PROVENANCE.md).
- **Toolchain:** Lean `4.36.0` · Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Checks** cover the 903 named declarations in SomeBounds.Audit.AllAxioms.
- **License & Third-Party Notices:** Apache 2.0 ([LICENSE](LICENSE), [PROVENANCE.md](PROVENANCE.md)).

## Highlights

- **Unified interfaces (`SomeBounds.Interfaces`):** single-import canonical facades and bidirectional equivalence bridges across the library for sub-Gaussian variables/processes/rows (`SomeBounds.Interfaces.SubGaussian`), covering numbers, packings, and nets (`SomeBounds.Interfaces.Covering`), and scalar/Hilbert/matrix/operator/martingale Bernstein, Bennett, Freedman, and Azuma inequalities (`SomeBounds.Interfaces.Bernstein`).
- **Martingale concentration & anytime-valid bounds (`SomeBounds.Concentration.MartingaleConcentration`, `SomeBounds.Matrix.MatrixFreedman`):** discrete-time Doob $L^2$ maximal inequality (scalar and general Hilbert space), finite- and infinite-horizon Ville inequality, maximal Azuma–Hoeffding, Freedman's martingale Bernstein and Bennett inequalities, Robbins normal-mixture and stitched anytime-valid confidence sequences, and Tropp's (2011, 2015) Matrix Freedman and Matrix Azuma (Hermitian, rectangular via Jordan–Wielandt dilation, and intrinsic-dimension).
- **Random matrices, operators & decoupling (`SomeBounds.Matrix`):** separable-Hilbert intrinsic-dimension operator Bernstein (Minsker 2017 / Tropp 2015), RKHS whitened covariance concentration (Fischer–Steinwart 2020 Lemma 6.8), scalar & Hilbert Bernstein/Bennett, complex non-Hermitian intrinsic matrix Bernstein & saddle-point whitening conditioning, Liaw–Mehrabian–Plan–Vershynin (2017) matrix deviation inequality, quadratic chaos decoupling (Vershynin Thm 6.1.1 + Ledoux–Talagrand Lemmas 6.3 & 4.6 + Gaussian chaos lower tail), intrinsic-dimension matrix Bernstein, and stationary causal $\mathrm{AR}(d)$ spectral/precision/Markov properties.
- **Generic chaining & majorizing measures (`SomeBounds.Chaining`):** Talagrand's majorizing measures theorem ($\gamma_2(T) \lesssim w(T)$), generic chaining upper bounds (Vershynin Thm 8.5.5 / Cor 8.6.3), finite sign-cube sub-Gaussian Dudley & Pollard (7.10), and Dirksen (2015) Lemmas A.1, A.4, A.5 tail-to-$L_p$ and decoupled chaining moment bounds.
- **Gaussian analysis & Stein's method (`SomeBounds.Gaussian`):** locally-Lipschitz $W^{1,2}(\gamma_N)$ density, first-order Gaussian IBP, Bellec–Zhang second-order Stein identity, Stampacchia's lemma, Ross's $W_1$ normal approximation bound, Pinsker & exact Gaussian KL, Dual Sudakov minoration (Ledoux–Talagrand eq. 3.15), Gaussian comparison, Chevet, and Gram concentration.
- **Stochastic calculus & continuous-time martingales (`SomeBounds.Stochastic`):** $L^2$ Itô stochastic integral against Mathlib's Brownian motion (scalar and vector isometry, Martingale/Supermartingale laws, Doléans-Dade bounded-clock MGF, continuous hitting-time localization), $C^{1,2}$ multidimensional Itô's formula, Ornstein–Uhlenbeck SDE & Gaussian transition/stationary laws, pure-jump & jump-diffusion Dynkin formulas with predictable compensators and continuous-time CAR, and stopped-clock chaining maximal inequalities.
- **Longitudinal causal identification (`SomeBounds.Causal`):** Robins g-formula via Markov kernels (`Kernel.compProd`), IPW martingale, Bang–Robins iterated conditional expectations, doubly robust telescoping, and Robins structural nested mean models (blip telescoping, sequential exchangeability, parallel-trends orthogonal G-estimation, and weighted factor identification).
- **Discrepancy & combinatorial rounding (`SomeBounds.Discrepancy`):** Gram–Schmidt walk sub-Gaussian coloring (Bansal–Dadush–Garg–Lovett Thm 1.4 / Harshaw–Sävje–Spielman–Zhang 1-sub-Gaussianity), Mendelson (2011) Thm 3.5 partial coloring, and Lovász–Spencer–Vesztergombi hereditary-discrepancy integer rounding.
- **Empirical processes (`SomeBounds.EmpiricalProcess`):** Mendelson (2016) Thm 4.4 empirical multiplier process inequality, van der Vaart & Wellner Donsker theorems (squares Glivenko–Cantelli, Hoffmann–Jørgensen 3rd moment, uniform entropy integral, closed symmetric convex hull preservation), half-space VC dimension, and one-sided Rademacher contraction.
- **Concentration & complex phase randomization (`SomeBounds.Concentration`):** Boucheron–Lugosi–Massart Thm 6.16 (exponential Efron–Stein / positive replacement), Bartlett–Bousquet–Mendelson (2005) Cor 2.2 local $L_2$-ball concentration, coupled $S^3$ cardioid phase randomization & sharp modulus optimality, Hilbert complexification & spanning-tree $L^2$ bilinear Neumann bounds, Rosenthal's inequality for unequal row laws (`IndependentRowMoments`), Hoeffding, Chernoff, Lévy maximal, von Bahr–Esseen, maximal Efron–Stein, and unequal-row symmetrization.
- **Limit theorems & inference (`SomeBounds.LimitTheorems`, `SomeBounds.Inference`):** Hall–Heyde & McLeish martingale CLTs, self-normalized martingales, Lindeberg–Feller independent-array CLT, multivariate CLT, Lévy–Prokhorov bounded-Lipschitz metrization, vector multiplier bootstrap CLT, design-conditional CLT, and Slutsky/coverage/truncation toolkit.
- **Analysis, duality & measurability (`SomeBounds.Analysis`):** Gelfand holomorphic functional calculus on Banach algebras, Moreau–Rockafellar sum/chain rules, Fenchel–Moreau duality, Krein–Šmulian $L^\infty$/$L^1$ & finite-$L^p$ Riesz representation, Choquet capacitability, measurable projection on complete probability spaces, and Shapiro measurable-infimum rules.

## Installation

For [v0.3.0](https://github.com/somebounds/lean/releases/tag/v0.3.0), use `164ce14d900d4531d31198376b32319188396c91` and the [examples shipped with that release](https://github.com/somebounds/lean/blob/v0.3.0/SomeBounds/Decoupling/Examples/ConsumerTests.lean). The Linux archive belongs to that tag. On the development branch, run [the examples](release/ConsumerTests.lean) from the repository root with `lake env lean release/ConsumerTests.lean`. Cite the tag or full commit you used.

Use Lean 4.36.0. Add this requirement to your `lakefile.toml`, replacing `REVISION` with the full commit ID from this checkout.

```toml
[[require]]
name = "SomeBounds"
git = "https://github.com/somebounds/lean.git"
rev = "REVISION"
```

Run `lake update`, `lake exe cache get` and `lake build SomeBounds`. The four compatibility packages are pinned automatically. See [changes since v0.2.0](RELEASE-NOTES.md).

Import a unified facade or any specific module directly, e.g.:

```lean
import SomeBounds.Interfaces.Bernstein
import SomeBounds.Interfaces.SubGaussian
import SomeBounds.Interfaces.Covering
import SomeBounds.Interfaces.PermutationSymmetrization
```

[The permutation example](release/PermutationExample.lean) applies `permuted_assignment` to uniform data, a uniform permutation and independent uniform reference ranks. It covers every cutoff for each sample size of at least two.

## Module index

673 modules including the [umbrella import](SomeBounds.lean).

### Analysis (9)

- [`SomeBounds.Analysis.BlockAverageKernel`](SomeBounds/Analysis/BlockAverageKernel.lean)
- [`SomeBounds.Analysis.CompactSelection`](SomeBounds/Analysis/CompactSelection.lean)
- [`SomeBounds.Analysis.ConvexDuality`](SomeBounds/Analysis/ConvexDuality.lean)
- [`SomeBounds.Analysis.HolomorphicFunctionalCalculus`](SomeBounds/Analysis/HolomorphicFunctionalCalculus.lean)
- [`SomeBounds.Analysis.MeasurableFeatureMap`](SomeBounds/Analysis/MeasurableFeatureMap.lean)
- [`SomeBounds.Analysis.MeasurableProjection`](SomeBounds/Analysis/MeasurableProjection.lean)
- [`SomeBounds.Analysis.RieszBounded`](SomeBounds/Analysis/RieszBounded.lean)
- [`SomeBounds.Analysis.RieszFinite`](SomeBounds/Analysis/RieszFinite.lean)
- [`SomeBounds.Analysis.Shapiro`](SomeBounds/Analysis/Shapiro.lean)

### Audit (1)

- [`SomeBounds.Audit.AllAxioms`](SomeBounds/Audit/AllAxioms.lean)

### Causal (2)

- [`SomeBounds.Causal.GFormula`](SomeBounds/Causal/GFormula.lean)
- [`SomeBounds.Causal.SNMM`](SomeBounds/Causal/SNMM.lean)

### Chaining (23)

- [`SomeBounds.Chaining.DirksenMoments`](SomeBounds/Chaining/DirksenMoments.lean)
- [`SomeBounds.Chaining.FiniteDudley`](SomeBounds/Chaining/FiniteDudley.lean)
- [`SomeBounds.Chaining.GenericChaining.AdmissibleChain`](SomeBounds/Chaining/GenericChaining/AdmissibleChain.lean)
- [`SomeBounds.Chaining.GenericChaining.CommonChain`](SomeBounds/Chaining/GenericChaining/CommonChain.lean)
- [`SomeBounds.Chaining.GenericChaining.GrowthCondition`](SomeBounds/Chaining/GenericChaining/GrowthCondition.lean)
- [`SomeBounds.Chaining.GenericChaining.Main`](SomeBounds/Chaining/GenericChaining/Main.lean)
- [`SomeBounds.Chaining.GenericChaining.MajorizingMeasures`](SomeBounds/Chaining/GenericChaining/MajorizingMeasures.lean)
- [`SomeBounds.Chaining.GenericChaining.Partition`](SomeBounds/Chaining/GenericChaining/Partition.lean)
- [`SomeBounds.Chaining.GenericChaining.Sudakov`](SomeBounds/Chaining/GenericChaining/Sudakov.lean)
- [`SomeBounds.Chaining.GenericChaining.Tail`](SomeBounds/Chaining/GenericChaining/Tail.lean)
- [`SomeBounds.Chaining.GenericChaining.UpperBound`](SomeBounds/Chaining/GenericChaining/UpperBound.lean)
- [`SomeBounds.Chaining.GenericChaining.Width`](SomeBounds/Chaining/GenericChaining/Width.lean)
- [`SomeBounds.Chaining.L1Width`](SomeBounds/Chaining/L1Width.lean)
- [`SomeBounds.Chaining.LocalizedQuadratic`](SomeBounds/Chaining/LocalizedQuadratic.lean)
- [`SomeBounds.Chaining.LocalizedQuadraticTail`](SomeBounds/Chaining/LocalizedQuadraticTail.lean)
- [`SomeBounds.Chaining.MixedChains`](SomeBounds/Chaining/MixedChains.lean)
- [`SomeBounds.Chaining.MixedTail`](SomeBounds/Chaining/MixedTail.lean)
- [`SomeBounds.Chaining.ProductWidth`](SomeBounds/Chaining/ProductWidth.lean)
- [`SomeBounds.Chaining.ProjectedGrid`](SomeBounds/Chaining/ProjectedGrid.lean)
- [`SomeBounds.Chaining.SparseBlocks`](SomeBounds/Chaining/SparseBlocks.lean)
- [`SomeBounds.Chaining.SparseGramGrid`](SomeBounds/Chaining/SparseGramGrid.lean)
- [`SomeBounds.Chaining.SparseGramRate`](SomeBounds/Chaining/SparseGramRate.lean)
- [`SomeBounds.Chaining.SparseNet`](SomeBounds/Chaining/SparseNet.lean)

### Concentration (42)

- [`SomeBounds.Concentration.PermutationAssignment`](SomeBounds/Concentration/PermutationAssignment.lean)
- [`SomeBounds.Concentration.PermutationAverages`](SomeBounds/Concentration/PermutationAverages.lean)
- [`SomeBounds.Concentration.PermutationComparison`](SomeBounds/Concentration/PermutationComparison.lean)
- [`SomeBounds.Concentration.PermutationComparisonCountable`](SomeBounds/Concentration/PermutationComparisonCountable.lean)
- [`SomeBounds.Concentration.PermutationCountable`](SomeBounds/Concentration/PermutationCountable.lean)
- [`SomeBounds.Concentration.PermutationEnvelope`](SomeBounds/Concentration/PermutationEnvelope.lean)
- [`SomeBounds.Concentration.PermutationIntegral`](SomeBounds/Concentration/PermutationIntegral.lean)
- [`SomeBounds.Concentration.PermutationLaw`](SomeBounds/Concentration/PermutationLaw.lean)
- [`SomeBounds.Concentration.PermutationLoss`](SomeBounds/Concentration/PermutationLoss.lean)
- [`SomeBounds.Concentration.PermutationMarginals`](SomeBounds/Concentration/PermutationMarginals.lean)
- [`SomeBounds.Concentration.PermutationMixture`](SomeBounds/Concentration/PermutationMixture.lean)
- [`SomeBounds.Concentration.PermutationReference`](SomeBounds/Concentration/PermutationReference.lean)
- [`SomeBounds.Concentration.PermutationRows`](SomeBounds/Concentration/PermutationRows.lean)
- [`SomeBounds.Concentration.PermutationSymmetrization`](SomeBounds/Concentration/PermutationSymmetrization.lean)
- [`SomeBounds.Concentration.PermutationUpper`](SomeBounds/Concentration/PermutationUpper.lean)
- [`SomeBounds.Concentration.PermutationVariance`](SomeBounds/Concentration/PermutationVariance.lean)
- [`SomeBounds.Concentration.RandomTransposition`](SomeBounds/Concentration/RandomTransposition.lean)
- [`SomeBounds.Concentration.BBMLocalBall`](SomeBounds/Concentration/BBMLocalBall.lean)
- [`SomeBounds.Concentration.BLM616`](SomeBounds/Concentration/BLM616.lean)
- [`SomeBounds.Concentration.BoundedVPlus`](SomeBounds/Concentration/BoundedVPlus.lean)
- [`SomeBounds.Concentration.CenteredGram`](SomeBounds/Concentration/CenteredGram.lean)
- [`SomeBounds.Concentration.ChernoffLowerTail`](SomeBounds/Concentration/ChernoffLowerTail.lean)
- [`SomeBounds.Concentration.ComplexBilinearNeumann`](SomeBounds/Concentration/ComplexBilinearNeumann.lean)
- [`SomeBounds.Concentration.ComplexPhase`](SomeBounds/Concentration/ComplexPhase.lean)
- [`SomeBounds.Concentration.GaussianMatrix`](SomeBounds/Concentration/GaussianMatrix.lean)
- [`SomeBounds.Concentration.GaussianNormSq`](SomeBounds/Concentration/GaussianNormSq.lean)
- [`SomeBounds.Concentration.GaussianPsi2`](SomeBounds/Concentration/GaussianPsi2.lean)
- [`SomeBounds.Concentration.HilbertFourthMoment`](SomeBounds/Concentration/HilbertFourthMoment.lean)
- [`SomeBounds.Concentration.Hoeffding`](SomeBounds/Concentration/Hoeffding.lean)
- [`SomeBounds.Concentration.IndependentProcesses`](SomeBounds/Concentration/IndependentProcesses.lean)
- [`SomeBounds.Concentration.IndependentRowMoments`](SomeBounds/Concentration/IndependentRowMoments.lean)
- [`SomeBounds.Concentration.LevyMaximal`](SomeBounds/Concentration/LevyMaximal.lean)
- [`SomeBounds.Concentration.LqEfronStein`](SomeBounds/Concentration/LqEfronStein.lean)
- [`SomeBounds.Concentration.MartingaleConcentration`](SomeBounds/Concentration/MartingaleConcentration.lean)
- [`SomeBounds.Concentration.MaximalEfronStein`](SomeBounds/Concentration/MaximalEfronStein.lean)
- [`SomeBounds.Concentration.PositiveReplacement`](SomeBounds/Concentration/PositiveReplacement.lean)
- [`SomeBounds.Concentration.Psi2Conversions`](SomeBounds/Concentration/Psi2Conversions.lean)
- [`SomeBounds.Concentration.Psi2Links`](SomeBounds/Concentration/Psi2Links.lean)
- [`SomeBounds.Concentration.Psi2Restriction`](SomeBounds/Concentration/Psi2Restriction.lean)
- [`SomeBounds.Concentration.ReplacementPair`](SomeBounds/Concentration/ReplacementPair.lean)
- [`SomeBounds.Concentration.UnequalRowSymmetrization`](SomeBounds/Concentration/UnequalRowSymmetrization.lean)
- [`SomeBounds.Concentration.VonBahrEsseen`](SomeBounds/Concentration/VonBahrEsseen.lean)

### Decoupling (441)

Import [`SomeBounds.Interfaces.Decoupling`](SomeBounds/Interfaces/Decoupling.lean) for all six topics, or choose one of the following modules.

- [`SomeBounds.Decoupling.Core`](SomeBounds/Decoupling/Core.lean)
- [`SomeBounds.Decoupling.UStats`](SomeBounds/Decoupling/UStats.lean)
- [`SomeBounds.Decoupling.Chaos`](SomeBounds/Decoupling/Chaos.lean)
- [`SomeBounds.Decoupling.IndependentSums`](SomeBounds/Decoupling/IndependentSums.lean)
- [`SomeBounds.Decoupling.Stopping`](SomeBounds/Decoupling/Stopping.lean)
- [`SomeBounds.Decoupling.Martingales`](SomeBounds/Decoupling/Martingales.lean)

The six modules draw on [435 internal modules](SomeBounds/Decoupling).

### Discrepancy (34)

- [`SomeBounds.Discrepancy.AdaptiveCosts`](SomeBounds/Discrepancy/AdaptiveCosts.lean)
- [`SomeBounds.Discrepancy.BalancedSigns`](SomeBounds/Discrepancy/BalancedSigns.lean)
- [`SomeBounds.Discrepancy.DonskerChains`](SomeBounds/Discrepancy/DonskerChains.lean)
- [`SomeBounds.Discrepancy.DonskerCompact`](SomeBounds/Discrepancy/DonskerCompact.lean)
- [`SomeBounds.Discrepancy.DonskerEnvelope`](SomeBounds/Discrepancy/DonskerEnvelope.lean)
- [`SomeBounds.Discrepancy.DonskerGlue`](SomeBounds/Discrepancy/DonskerGlue.lean)
- [`SomeBounds.Discrepancy.DonskerHereditary`](SomeBounds/Discrepancy/DonskerHereditary.lean)
- [`SomeBounds.Discrepancy.DonskerLinks`](SomeBounds/Discrepancy/DonskerLinks.lean)
- [`SomeBounds.Discrepancy.DonskerMean`](SomeBounds/Discrepancy/DonskerMean.lean)
- [`SomeBounds.Discrepancy.DonskerMultiplier`](SomeBounds/Discrepancy/DonskerMultiplier.lean)
- [`SomeBounds.Discrepancy.DonskerPopulation`](SomeBounds/Discrepancy/DonskerPopulation.lean)
- [`SomeBounds.Discrepancy.DonskerSelectors`](SomeBounds/Discrepancy/DonskerSelectors.lean)
- [`SomeBounds.Discrepancy.DonskerWalkLinks`](SomeBounds/Discrepancy/DonskerWalkLinks.lean)
- [`SomeBounds.Discrepancy.DonskerWeighted`](SomeBounds/Discrepancy/DonskerWeighted.lean)
- [`SomeBounds.Discrepancy.DonskerWeightedMean`](SomeBounds/Discrepancy/DonskerWeightedMean.lean)
- [`SomeBounds.Discrepancy.GramSchmidtWalk`](SomeBounds/Discrepancy/GramSchmidtWalk.lean)
- [`SomeBounds.Discrepancy.HereditaryColoring`](SomeBounds/Discrepancy/HereditaryColoring.lean)
- [`SomeBounds.Discrepancy.LSVRounding`](SomeBounds/Discrepancy/LSVRounding.lean)
- [`SomeBounds.Discrepancy.LinkCosts`](SomeBounds/Discrepancy/LinkCosts.lean)
- [`SomeBounds.Discrepancy.MendelsonAssembly`](SomeBounds/Discrepancy/MendelsonAssembly.lean)
- [`SomeBounds.Discrepancy.MendelsonCountable`](SomeBounds/Discrepancy/MendelsonCountable.lean)
- [`SomeBounds.Discrepancy.MendelsonCutoff`](SomeBounds/Discrepancy/MendelsonCutoff.lean)
- [`SomeBounds.Discrepancy.MendelsonGamma`](SomeBounds/Discrepancy/MendelsonGamma.lean)
- [`SomeBounds.Discrepancy.MendelsonGaussian`](SomeBounds/Discrepancy/MendelsonGaussian.lean)
- [`SomeBounds.Discrepancy.MendelsonGaussianWidth`](SomeBounds/Discrepancy/MendelsonGaussianWidth.lean)
- [`SomeBounds.Discrepancy.MendelsonHereditary`](SomeBounds/Discrepancy/MendelsonHereditary.lean)
- [`SomeBounds.Discrepancy.MendelsonLocalNets`](SomeBounds/Discrepancy/MendelsonLocalNets.lean)
- [`SomeBounds.Discrepancy.MendelsonLocalize`](SomeBounds/Discrepancy/MendelsonLocalize.lean)
- [`SomeBounds.Discrepancy.MendelsonNets`](SomeBounds/Discrepancy/MendelsonNets.lean)
- [`SomeBounds.Discrepancy.MendelsonPartialColoring`](SomeBounds/Discrepancy/MendelsonPartialColoring.lean)
- [`SomeBounds.Discrepancy.MendelsonPointwise`](SomeBounds/Discrepancy/MendelsonPointwise.lean)
- [`SomeBounds.Discrepancy.MendelsonSamples`](SomeBounds/Discrepancy/MendelsonSamples.lean)
- [`SomeBounds.Discrepancy.SupportCosts`](SomeBounds/Discrepancy/SupportCosts.lean)
- [`SomeBounds.Discrepancy.WeightedHereditary`](SomeBounds/Discrepancy/WeightedHereditary.lean)

### EmpiricalProcess (4)

- [`SomeBounds.EmpiricalProcess.DonskerEmpiricalProcess`](SomeBounds/EmpiricalProcess/DonskerEmpiricalProcess.lean)
- [`SomeBounds.EmpiricalProcess.HalfspaceVC`](SomeBounds/EmpiricalProcess/HalfspaceVC.lean)
- [`SomeBounds.EmpiricalProcess.MultiplierProcess`](SomeBounds/EmpiricalProcess/MultiplierProcess.lean)
- [`SomeBounds.EmpiricalProcess.RademacherContraction`](SomeBounds/EmpiricalProcess/RademacherContraction.lean)

### Gaussian (18)

- [`SomeBounds.Gaussian.ChevetGauss`](SomeBounds/Gaussian/ChevetGauss.lean)
- [`SomeBounds.Gaussian.ChevetSymm`](SomeBounds/Gaussian/ChevetSymm.lean)
- [`SomeBounds.Gaussian.DualSudakov`](SomeBounds/Gaussian/DualSudakov.lean)
- [`SomeBounds.Gaussian.GaussianAdapters`](SomeBounds/Gaussian/GaussianAdapters.lean)
- [`SomeBounds.Gaussian.GaussianCDF`](SomeBounds/Gaussian/GaussianCDF.lean)
- [`SomeBounds.Gaussian.GaussianChevet`](SomeBounds/Gaussian/GaussianChevet.lean)
- [`SomeBounds.Gaussian.GaussianComparison`](SomeBounds/Gaussian/GaussianComparison.lean)
- [`SomeBounds.Gaussian.GaussianGramConc`](SomeBounds/Gaussian/GaussianGramConc.lean)
- [`SomeBounds.Gaussian.GaussianStein.FirstOrderIBP`](SomeBounds/Gaussian/GaussianStein/FirstOrderIBP.lean)
- [`SomeBounds.Gaussian.GaussianStein.GaussianKLPinsker`](SomeBounds/Gaussian/GaussianStein/GaussianKLPinsker.lean)
- [`SomeBounds.Gaussian.GaussianStein.Mollification`](SomeBounds/Gaussian/GaussianStein/Mollification.lean)
- [`SomeBounds.Gaussian.GaussianStein.Pinsker`](SomeBounds/Gaussian/GaussianStein/Pinsker.lean)
- [`SomeBounds.Gaussian.GaussianStein.SecondOrderStein`](SomeBounds/Gaussian/GaussianStein/SecondOrderStein.lean)
- [`SomeBounds.Gaussian.GaussianStein.SmoothStein`](SomeBounds/Gaussian/GaussianStein/SmoothStein.lean)
- [`SomeBounds.Gaussian.GaussianStein.SobolevLipschitz`](SomeBounds/Gaussian/GaussianStein/SobolevLipschitz.lean)
- [`SomeBounds.Gaussian.GaussianStein.Stampacchia`](SomeBounds/Gaussian/GaussianStein/Stampacchia.lean)
- [`SomeBounds.Gaussian.GaussianStein.SteinFactors`](SomeBounds/Gaussian/GaussianStein/SteinFactors.lean)
- [`SomeBounds.Gaussian.GaussianStein.SteinW1`](SomeBounds/Gaussian/GaussianStein/SteinW1.lean)

### Inference (8)

- [`SomeBounds.Inference.InferenceConditional`](SomeBounds/Inference/InferenceConditional.lean)
- [`SomeBounds.Inference.InferenceCoverage`](SomeBounds/Inference/InferenceCoverage.lean)
- [`SomeBounds.Inference.InferenceLindeberg`](SomeBounds/Inference/InferenceLindeberg.lean)
- [`SomeBounds.Inference.InferenceMultiplier`](SomeBounds/Inference/InferenceMultiplier.lean)
- [`SomeBounds.Inference.InferencePoisson`](SomeBounds/Inference/InferencePoisson.lean)
- [`SomeBounds.Inference.InferenceSlutsky`](SomeBounds/Inference/InferenceSlutsky.lean)
- [`SomeBounds.Inference.InferenceTruncation`](SomeBounds/Inference/InferenceTruncation.lean)
- [`SomeBounds.Inference.InferenceVariance`](SomeBounds/Inference/InferenceVariance.lean)

### Interfaces (10)

- [`SomeBounds.Interfaces.PermutationSymmetrization`](SomeBounds/Interfaces/PermutationSymmetrization.lean)
- [`SomeBounds.Interfaces.Bernstein`](SomeBounds/Interfaces/Bernstein.lean)
- [`SomeBounds.Interfaces.CondSymmetrizable`](SomeBounds/Interfaces/CondSymmetrizable.lean)
- [`SomeBounds.Interfaces.ConditionalHilbert`](SomeBounds/Interfaces/ConditionalHilbert.lean)
- [`SomeBounds.Interfaces.Covering`](SomeBounds/Interfaces/Covering.lean)
- [`SomeBounds.Interfaces.Decoupling`](SomeBounds/Interfaces/Decoupling.lean)
- [`SomeBounds.Interfaces.HilbertSecondMoment`](SomeBounds/Interfaces/HilbertSecondMoment.lean)
- [`SomeBounds.Interfaces.SubGaussian`](SomeBounds/Interfaces/SubGaussian.lean)
- [`SomeBounds.Interfaces.SymmetrizableAssignment`](SomeBounds/Interfaces/SymmetrizableAssignment.lean)
- [`SomeBounds.Interfaces.Symmetrizable`](SomeBounds/Interfaces/Symmetrizable.lean)

### LimitTheorems (15)

- [`SomeBounds.LimitTheorems.DesignCLT`](SomeBounds/LimitTheorems/DesignCLT.lean)
- [`SomeBounds.LimitTheorems.IndependentArrayCLT`](SomeBounds/LimitTheorems/IndependentArrayCLT.lean)
- [`SomeBounds.LimitTheorems.LevyProkhorovBL`](SomeBounds/LimitTheorems/LevyProkhorovBL.lean)
- [`SomeBounds.LimitTheorems.MartingaleBounds`](SomeBounds/LimitTheorems/MartingaleBounds.lean)
- [`SomeBounds.LimitTheorems.MartingaleCLT`](SomeBounds/LimitTheorems/MartingaleCLT.lean)
- [`SomeBounds.LimitTheorems.MartingaleCharFun`](SomeBounds/LimitTheorems/MartingaleCharFun.lean)
- [`SomeBounds.LimitTheorems.MartingaleMcLeish`](SomeBounds/LimitTheorems/MartingaleMcLeish.lean)
- [`SomeBounds.LimitTheorems.MartingaleMcLeishRow`](SomeBounds/LimitTheorems/MartingaleMcLeishRow.lean)
- [`SomeBounds.LimitTheorems.MartingaleOrthogonal`](SomeBounds/LimitTheorems/MartingaleOrthogonal.lean)
- [`SomeBounds.LimitTheorems.MartingalePredictable`](SomeBounds/LimitTheorems/MartingalePredictable.lean)
- [`SomeBounds.LimitTheorems.MartingaleProduct`](SomeBounds/LimitTheorems/MartingaleProduct.lean)
- [`SomeBounds.LimitTheorems.MartingaleQV`](SomeBounds/LimitTheorems/MartingaleQV.lean)
- [`SomeBounds.LimitTheorems.MartingaleSelfNormalized`](SomeBounds/LimitTheorems/MartingaleSelfNormalized.lean)
- [`SomeBounds.LimitTheorems.MultivariateCLT`](SomeBounds/LimitTheorems/MultivariateCLT.lean)
- [`SomeBounds.LimitTheorems.VectorBootstrapCLT`](SomeBounds/LimitTheorems/VectorBootstrapCLT.lean)

### MEstimation (5)

- [`SomeBounds.MEstimation.OffsetConcentration`](SomeBounds/MEstimation/OffsetConcentration.lean)
- [`SomeBounds.MEstimation.OffsetLocalization`](SomeBounds/MEstimation/OffsetLocalization.lean)
- [`SomeBounds.MEstimation.OffsetPrediction`](SomeBounds/MEstimation/OffsetPrediction.lean)
- [`SomeBounds.MEstimation.OffsetRadius`](SomeBounds/MEstimation/OffsetRadius.lean)
- [`SomeBounds.MEstimation.QuadraticComparison`](SomeBounds/MEstimation/QuadraticComparison.lean)

### Matrix (10)

- [`SomeBounds.Matrix.CausalAR`](SomeBounds/Matrix/CausalAR.lean)
- [`SomeBounds.Matrix.ComplexMatrixBernstein`](SomeBounds/Matrix/ComplexMatrixBernstein.lean)
- [`SomeBounds.Matrix.HilbertMartingaleFreedman`](SomeBounds/Matrix/HilbertMartingaleFreedman.lean)
- [`SomeBounds.Matrix.HilbertOperatorBernstein`](SomeBounds/Matrix/HilbertOperatorBernstein.lean)
- [`SomeBounds.Matrix.MatBernIntrinsic`](SomeBounds/Matrix/MatBernIntrinsic.lean)
- [`SomeBounds.Matrix.MatrixBernsteinWrapper`](SomeBounds/Matrix/MatrixBernsteinWrapper.lean)
- [`SomeBounds.Matrix.MatrixDeviation`](SomeBounds/Matrix/MatrixDeviation.lean)
- [`SomeBounds.Matrix.MatrixFreedman`](SomeBounds/Matrix/MatrixFreedman.lean)
- [`SomeBounds.Matrix.QuadraticDecoupling`](SomeBounds/Matrix/QuadraticDecoupling.lean)
- [`SomeBounds.Matrix.SchattenGaussianIBP`](SomeBounds/Matrix/SchattenGaussianIBP.lean)

### Reader (3)

- [`SomeBounds.Reader.ReaderMeasures`](SomeBounds/Reader/ReaderMeasures.lean)
- [`SomeBounds.Reader.ReaderPanels`](SomeBounds/Reader/ReaderPanels.lean)
- [`SomeBounds.Reader.ReaderProbability`](SomeBounds/Reader/ReaderProbability.lean)

### Stochastic (4)

- [`SomeBounds.Stochastic.ItoFormula`](SomeBounds/Stochastic/ItoFormula.lean)
- [`SomeBounds.Stochastic.ItoIntegral`](SomeBounds/Stochastic/ItoIntegral.lean)
- [`SomeBounds.Stochastic.JumpProcess`](SomeBounds/Stochastic/JumpProcess.lean)
- [`SomeBounds.Stochastic.StoppedClockChaining`](SomeBounds/Stochastic/StoppedClockChaining.lean)

### Vendor (43)

- [`SomeBounds.Vendor.FoML.ToMathlib.GaussianIntegrationByParts`](SomeBounds/Vendor/FoML/ToMathlib/GaussianIntegrationByParts.lean)
- [`SomeBounds.Vendor.FoML.ToMathlib.GaussianPi`](SomeBounds/Vendor/FoML/ToMathlib/GaussianPi.lean)
- [`SomeBounds.Vendor.FoML.ToMathlib.LogSumExp`](SomeBounds/Vendor/FoML/ToMathlib/LogSumExp.lean)
- [`SomeBounds.Vendor.FoML.ToMathlib.SudakovFernique`](SomeBounds/Vendor/FoML/ToMathlib/SudakovFernique.lean)
- [`SomeBounds.Vendor.SLT.Chaining`](SomeBounds/Vendor/SLT/Chaining.lean)
- [`SomeBounds.Vendor.SLT.ConvergenceL1Subseq`](SomeBounds/Vendor/SLT/ConvergenceL1Subseq.lean)
- [`SomeBounds.Vendor.SLT.CoveringNumber`](SomeBounds/Vendor/SLT/CoveringNumber.lean)
- [`SomeBounds.Vendor.SLT.Dudley`](SomeBounds/Vendor/SLT/Dudley.lean)
- [`SomeBounds.Vendor.SLT.EfronStein`](SomeBounds/Vendor/SLT/EfronStein.lean)
- [`SomeBounds.Vendor.SLT.GaussianLSI.BernoulliLSI`](SomeBounds/Vendor/SLT/GaussianLSI/BernoulliLSI.lean)
- [`SomeBounds.Vendor.SLT.GaussianLSI.DualEntApp`](SomeBounds/Vendor/SLT/GaussianLSI/DualEntApp.lean)
- [`SomeBounds.Vendor.SLT.GaussianLSI.DualityEntropy`](SomeBounds/Vendor/SLT/GaussianLSI/DualityEntropy.lean)
- [`SomeBounds.Vendor.SLT.GaussianLSI.Entropy`](SomeBounds/Vendor/SLT/GaussianLSI/Entropy.lean)
- [`SomeBounds.Vendor.SLT.GaussianLSI.OneDimGLSI`](SomeBounds/Vendor/SLT/GaussianLSI/OneDimGLSI.lean)
- [`SomeBounds.Vendor.SLT.GaussianLSI.OneDimGLSICompSmo`](SomeBounds/Vendor/SLT/GaussianLSI/OneDimGLSICompSmo.lean)
- [`SomeBounds.Vendor.SLT.GaussianLSI.SubAddEnt.Basic`](SomeBounds/Vendor/SLT/GaussianLSI/SubAddEnt/Basic.lean)
- [`SomeBounds.Vendor.SLT.GaussianLSI.SubAddEnt.Decomposition`](SomeBounds/Vendor/SLT/GaussianLSI/SubAddEnt/Decomposition.lean)
- [`SomeBounds.Vendor.SLT.GaussianLSI.SubAddEnt.Subadditivity`](SomeBounds/Vendor/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean)
- [`SomeBounds.Vendor.SLT.GaussianLSI.TensorizedGLSI`](SomeBounds/Vendor/SLT/GaussianLSI/TensorizedGLSI.lean)
- [`SomeBounds.Vendor.SLT.GaussianLSI.TwoPoint`](SomeBounds/Vendor/SLT/GaussianLSI/TwoPoint.lean)
- [`SomeBounds.Vendor.SLT.GaussianLipConcen`](SomeBounds/Vendor/SLT/GaussianLipConcen.lean)
- [`SomeBounds.Vendor.SLT.GaussianMeasure`](SomeBounds/Vendor/SLT/GaussianMeasure.lean)
- [`SomeBounds.Vendor.SLT.GaussianPoincare.EfronSteinApp`](SomeBounds/Vendor/SLT/GaussianPoincare/EfronSteinApp.lean)
- [`SomeBounds.Vendor.SLT.GaussianPoincare.LevyContinuity`](SomeBounds/Vendor/SLT/GaussianPoincare/LevyContinuity.lean)
- [`SomeBounds.Vendor.SLT.GaussianPoincare.Limit`](SomeBounds/Vendor/SLT/GaussianPoincare/Limit.lean)
- [`SomeBounds.Vendor.SLT.GaussianPoincare.RademacherApprox`](SomeBounds/Vendor/SLT/GaussianPoincare/RademacherApprox.lean)
- [`SomeBounds.Vendor.SLT.GaussianPoincare.TaylorBound`](SomeBounds/Vendor/SLT/GaussianPoincare/TaylorBound.lean)
- [`SomeBounds.Vendor.SLT.GaussianSobolevDense.Cutoff`](SomeBounds/Vendor/SLT/GaussianSobolevDense/Cutoff.lean)
- [`SomeBounds.Vendor.SLT.GaussianSobolevDense.Defs`](SomeBounds/Vendor/SLT/GaussianSobolevDense/Defs.lean)
- [`SomeBounds.Vendor.SLT.GaussianSobolevDense.Density`](SomeBounds/Vendor/SLT/GaussianSobolevDense/Density.lean)
- [`SomeBounds.Vendor.SLT.GaussianSobolevDense.LipschitzMollification`](SomeBounds/Vendor/SLT/GaussianSobolevDense/LipschitzMollification.lean)
- [`SomeBounds.Vendor.SLT.GaussianSobolevDense.Mollification`](SomeBounds/Vendor/SLT/GaussianSobolevDense/Mollification.lean)
- [`SomeBounds.Vendor.SLT.HansonWright`](SomeBounds/Vendor/SLT/HansonWright.lean)
- [`SomeBounds.Vendor.SLT.LipschitzProperty`](SomeBounds/Vendor/SLT/LipschitzProperty.lean)
- [`SomeBounds.Vendor.SLT.MatrixInfra.Basic`](SomeBounds/Vendor/SLT/MatrixInfra/Basic.lean)
- [`SomeBounds.Vendor.SLT.MatrixInfra.CourantFischer`](SomeBounds/Vendor/SLT/MatrixInfra/CourantFischer.lean)
- [`SomeBounds.Vendor.SLT.MatrixInfra.MatCalc`](SomeBounds/Vendor/SLT/MatrixInfra/MatCalc.lean)
- [`SomeBounds.Vendor.SLT.MeasureInfrastructure`](SomeBounds/Vendor/SLT/MeasureInfrastructure.lean)
- [`SomeBounds.Vendor.SLT.MetricEntropy`](SomeBounds/Vendor/SLT/MetricEntropy.lean)
- [`SomeBounds.Vendor.SLT.RMT.Lieb`](SomeBounds/Vendor/SLT/RMT/Lieb.lean)
- [`SomeBounds.Vendor.SLT.RMT.MatBern`](SomeBounds/Vendor/SLT/RMT/MatBern.lean)
- [`SomeBounds.Vendor.SLT.SeparableSpaceSup`](SomeBounds/Vendor/SLT/SeparableSpaceSup.lean)
- [`SomeBounds.Vendor.SLT.SubGaussian`](SomeBounds/Vendor/SLT/SubGaussian.lean)
