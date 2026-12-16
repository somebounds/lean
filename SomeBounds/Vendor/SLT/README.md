# Shared SLT Matrix Bernstein Library (Lean v4.36.0 Port)

- **Upstream repository:** `https://github.com/YuanheZ/lean-stat-learning-theory`
- **Pinned upstream commit:** `d0f506f0a695018265dccb33bcb05e2f5ca1c876` (Apache License 2.0; full text in `SLT/LICENSE` and `../licenses/Apache-2.0.txt`)
- **Upstream authors:** Yuanhe Zhang, Jason D. Lee, Fanghui Liu
- **Pinned target toolchain:** Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, flags `-j1 -DwarningAsError=true`

## Included modules (exact 5-module transitive closure + neutral wrapper)

1. `SLT/MatrixInfra/Basic.lean` (minimal v4.36 port: +16/-4 lines including 2-line provenance header)
2. `SLT/MatrixInfra/CourantFischer.lean` (minimal v4.36 port: +38/-36 lines, `haveI` -> `have` + 2-line header)
3. `SLT/MatrixInfra/MatCalc.lean` (minimal v4.36 port: +14/-11 lines + 2-line header)
4. `SLT/RMT/Lieb.lean` (mathematical body verbatim from upstream `d0f506f0`, with two added header provenance lines)
5. `SLT/RMT/MatBern.lean` (minimal v4.36 port: +15/-12 lines + 2-line header)
6. `../MatrixBernsteinWrapper.lean` (84-line neutral two-sided operator-norm wrapper `MatrixBernstein.matrixBernstein_twoSided` covering all `p, n : ℕ`, `BorelSpace.measurable_eq`, square integrability from boundedness, and variance-proxy monotonicity)

## Dudley entropy integral (branch `lean/slt-gaussian-lsi`)

- **Modules added:** `SLT/CoveringNumber.lean`, `SLT/Chaining.lean`, `SLT/MetricEntropy.lean`, `SLT/SeparableSpaceSup.lean` and `SLT/Dudley.lean`. Together with the existing `SLT.SubGaussian` and `SLT.MeasureInfrastructure`, these are the import closure of `SLT.Dudley`.
- **Upstream:** pinned commit `d0f506f0`, the same as above; `Dudley.lean` itself was last changed at `148db35`.
- **The port to 4.36** is in `patches/Dudley-closure-4.36.patch`, a CR-insensitive diff against upstream.
  - Each file gets two lint-only options: `linter.deprecated false` and `linter.style.haveILetI false`.
  - `euclideanBall` is marked `noncomputable`.
  - `Dudley.lean` gets five Mathlib-API repairs: `ENNReal.coe_nnreal_eq`, the new `iSup` hypothesis of `ae_bdd_liminf_atTop_of_eLpNorm_bdd`, `Measurable.abs` (three times), and the `AEStronglyMeasurable` side goal of `eLpNorm_one_eq_lintegral_enorm`.
  - No statement changed.
- **Headline:** `dudley`. A sub-Gaussian process with a centered point, on a totally bounded index set, satisfies `∫ ⨆ X ≤ 12√2 σ · entropyIntegral s D`.
- **Origin:** this port was done first in `survival-dynamics-lean` (`41ef679`, where QTM lane `sdyn-dud-6` gave rc=0 on all 7 modules) and moved here at the delegator's request.

## Gaussian Lipschitz concentration (branch `lean/slt-gaussian-lsi`)

- **Modules added:** the import closure of `SLT.GaussianLipConcen` under upstream `d0f506f0`. That is 27 modules, of which `SLT.MeasureInfrastructure` and `SLT.EfronStein` were already here. They comprise:
  - `SLT/GaussianMeasure.lean`;
  - `SLT/GaussianSobolevDense/{Defs,Cutoff,Mollification,Density,LipschitzMollification}.lean`;
  - `SLT/GaussianPoincare/{RademacherApprox,EfronSteinApp,TaylorBound,LevyContinuity,Limit}.lean`;
  - `SLT/GaussianLSI/{Entropy,TwoPoint,BernoulliLSI,OneDimGLSICompSmo,OneDimGLSI,DualityEntropy,DualEntApp,TensorizedGLSI}.lean`;
  - `SLT/GaussianLSI/SubAddEnt/{Basic,Decomposition,Subadditivity}.lean`;
  - `SLT/ConvergenceL1Subseq.lean`, `SLT/LipschitzProperty.lean` and `SLT/GaussianLipConcen.lean`.
- **Headlines:** `GaussianLipConcen.lipschitz_cgf_bound`, the CGF bound `s²L²/2` for `L`-Lipschitz `f` of a standard Gaussian vector, and `gaussian_lipschitz_concentration`.
- **Audit:** `SLT/GaussianLSIAudit.lean` prints the axioms of both headlines and of `dudley`. All three are `[propext, Classical.choice, Quot.sound]`.
- **Fresh QTM build:** lane `sdyn-glc-receipt-1`, 34 modules, all rc=0. The build order is `build-order-glc.txt` at the repository root, and the hashes are in `SOURCE-SHA256-GLSI`.
- **The port** is in `patches/GaussianLSI-closure-4.36.patch` (CR-insensitive). Every change beyond the two lint options is marked `PORT-4.36` in the source. They respond to three Mathlib (`fc4f59e5`) changes:
  1. **`MemLp f p μ` is now `eLpNorm f p μ < ∞`, and `eLpNorm` is `∞` off a.e.-strongly-measurable functions.**
     - Destructurings of `MemLp` are replaced by `.aestronglyMeasurable` and `.eLpNorm_lt_top`.
     - `eLpNorm_norm`, `eLpNorm_mono(_ae,_real)`, `eLpNorm_restrict_eq_of_support_subset` and `eLpNorm_eq_lintegral_rpow_eNorm_toReal` now take a measurability argument.
     - `eLpNorm_add_le`, `eLpNorm_eq_zero_iff`, `tendsto_integral_of_L1'` and `tendstoInMeasure_of_tendsto_eLpNorm` dropped theirs.
     - Two unused `Mollification` lemmas, `eLpNorm_tendsto_zero_of_tendstoUniformly_{restrict,general}`, gain a measurability hypothesis, because their old statements relied on the previous junk value.
  2. **`Measure.map` of a non-a.e.-measurable map is now a Dirac mass, not `0`.** `AEMeasurable.of_map_ne_zero` is gone. `EfronSteinApp` gains `aemeasurable_of_map_eq_rademacherMeasure`: a Dirac mass is never the two-point Rademacher law.
  3. **Slower or looping elaboration.**
     - Heartbeat limits are raised in `Mollification`, `Limit` and `Subadditivity`.
     - Loops are removed: a `congrArg₂` with `RCLike.real_smul_eq_coe_mul`, `apply integral_nonneg_of_ae` against an unfolded integral, and `Integrable.fintype_prod` without its factor family.
  - Smaller items:
    - renames: `isProbabilityMeasure_map` is now `_iff`, `mgf_gaussianReal` takes `HasLaw`, and the Hölder bound's argument order changed;
    - `Measure.map_smul` needs `hf`;
    - `MeasurableSet.inter` must be given its explicit sets for `{x | A ∧ B}`;
    - `fun_prop` no longer proves preimage measurability.
  - No upstream headline statement changed.
