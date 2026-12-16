# Third-Party Sources and Licensing

`SomeBounds` is licensed under the [Apache License 2.0](LICENSE). It incorporates and adapts code from three upstream Lean 4 libraries, each retained with full license and attribution notices.

Toolchain: Lean 4.36.0 · Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Statistical Learning Theory in Lean (`SLT`, Apache License 2.0)

- **Upstream:** <https://github.com/YuanheZ/lean-stat-learning-theory> at `d0f506f0a695018265dccb33bcb05e2f5ca1c876`
- **Authors:** Yuanhe Zhang, Jason D. Lee, Fanghui Liu
- **Location:** `SomeBounds/Vendor/SLT/`
- **License:** [Apache 2.0](SomeBounds/Vendor/SLT/LICENSE) (also in `licenses/SLT-LICENSE` and `licenses/Apache-2.0.txt`)
- **Modifications:** Updated imports and syntax for Lean 4.36.0 / Mathlib `fc4f59e5` and relocated under `SomeBounds.Vendor.SLT.*`. Per Apache 2.0 §4(b), modified files carry header notices and diffs are archived in `SomeBounds/Vendor/SLT/patches/`.

## Foundations of Machine Learning / `lean-rademacher` (`FoML`, MIT License)

- **Upstream:** <https://github.com/auto-res/lean-rademacher> at `db9f18714b0b9934553c37db1b41250462dc7faa`
- **Copyright:** (c) 2025 AutoRes
- **Location:** `SomeBounds/Vendor/FoML/` and `SomeBounds/EmpiricalProcess/RademacherContraction.lean`
- **License:** [MIT](licenses/MIT-FoML.txt)
- **Modifications:** Updated imports and syntax for Lean 4.36.0 / Mathlib `fc4f59e5` and relocated under `SomeBounds.Vendor.FoML.*` and `SomeBounds.EmpiricalProcess.RademacherContraction`.

## Measurable Projection & Choquet Capacitability (Apache License 2.0)

- **Upstream:** <https://github.com/Zetetic-Dhruv/formal-learning-theory-kernel> (`FLT_Proofs/PureMath/{ChoquetCapacity,AnalyticMeasurability}`) at `cdc4fc3df3d4f9487c7f91872487a8eff120d188`
- **Copyright:** (c) 2026 Dhruv Gupta
- **Location:** `SomeBounds/Analysis/MeasurableProjection.lean`
- **License:** [Apache 2.0](licenses/Apache-2.0.txt)
- **Modifications:** Ported to Lean 4.36.0 / Mathlib `fc4f59e5`, extended with measurable projection on complete finite measure spaces and Shapiro measurable-infimum corollaries.
