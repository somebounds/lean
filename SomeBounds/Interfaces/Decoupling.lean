import SomeBounds.Decoupling.Core
import SomeBounds.Decoupling.UStats
import SomeBounds.Decoupling.Chaos
import SomeBounds.Decoupling.IndependentSums
import SomeBounds.Decoupling.Stopping
import SomeBounds.Decoupling.Martingales

/-!
# Unified decoupling facade

Single-import entry point matching `SomeBounds.Interfaces.{SubGaussian, Covering, Bernstein}`.
For lighter imports by use case, import any of the five topic facades directly:

- `SomeBounds.Decoupling.UStats` — Items 1–9 (fixed-size splits, canonical variance,
  Hoeffding decomposition, forward/reverse convex & tail decoupling, maxima, polynomials).
- `SomeBounds.Decoupling.Chaos` — Items 10–15 (U-process randomization, Bonami–Beckner,
  sign-polynomial chaining, Rosenthal/HJ, order-2 and higher-order exponential bounds).
- `SomeBounds.Decoupling.IndependentSums` — Items 16–18 (Lévy, Hoffmann–Jørgensen,
  Khinchin–Kahane, Latała sharp scalar moments, dependent nonnegative copies / Horvitz–Thompson).
- `SomeBounds.Decoupling.Stopping` — Items 19–23 (Wald identities, stopped maxima,
  stopped canonical U-statistics, running-path martingale balance, exact Ville crossing).
- `SomeBounds.Decoupling.Martingales` — Items 24–31 (tangent sequence construction,
  sharp variance & Markov chains, products/exponentials/without-replacement, scalar tangent
  moments & counterexamples, Burkholder subordination, martingale Rosenthal, self-normalized tails).
-/
