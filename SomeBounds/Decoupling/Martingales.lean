import SomeBounds.Decoupling.TangentVariance
import SomeBounds.Decoupling.Draws
import SomeBounds.Decoupling.TangentLaw
import SomeBounds.Decoupling.CopyVariance
import SomeBounds.Decoupling.MarkovCopies
import SomeBounds.Decoupling.Products
import SomeBounds.Decoupling.ProductExp
import SomeBounds.Decoupling.TangentProducts
import SomeBounds.Decoupling.WithoutReplacement
import SomeBounds.Decoupling.ScalarTangent.UniformScalar
import SomeBounds.Decoupling.ScalarTangent.ConstructedScalar
import SomeBounds.Decoupling.ScalarTangent.TailFailure
import SomeBounds.Decoupling.ScalarTangent.VectorFailure
import SomeBounds.Decoupling.Subordination
import SomeBounds.Decoupling.SignTransform
import SomeBounds.Decoupling.MaxSquare
import SomeBounds.Decoupling.Rosenthal
import SomeBounds.Decoupling.RosenthalLower
import SomeBounds.Decoupling.SelfNormalized

/-!
# Tangent sequences, Burkholder subordination, martingale Rosenthal, and self-normalized tails (Items 24–31)

Single-import facade for:
- **Item 24:** Construction of a decoupled tangent sequence on a standard Borel space (`Tangent.construct`).
- **Item 25:** Sharp factor-2 variance & second-moment comparisons for tangent sequences (`TangentVariance`, `CopyVariance`).
- **Item 26:** Finite-sample Markov chain variance comparison via tangent transitions (`MarkovCopies`).
- **Item 27:** Nonnegative product, exponential, and sampling-without-replacement decoupling (`Products`).
- **Item 28:** Universal scalar tangent `L^p` (`p ≥ 1`) and controlled-growth comparisons (`Travel`),
  one-call constructed scalar tangent wrappers (`ConstructedScalar`), plus
  finite tail and vector counterexamples (`Rare`, `Tree`).
- **Item 29:** Burkholder Hilbert-space differential subordination and predictable sign transforms (`Burkholder`).
- **Item 30:** Martingale running-maximum vs. square-function equivalence and two-sided Rosenthal bounds (`Burkholder`).
- **Item 31:** Anytime self-normalized and ratio tail bounds under conditional symmetry (`SelfNormalized`).
-/

noncomputable section

namespace SomeBounds.Decoupling.Martingales

/-! ## Item 24: Tangent sequence construction -/

alias tangent_construct := Tangent.construct

/-! ## Item 25: Sharp variance comparison for tangent sequences -/

alias tangent_variance_identity := TangentVariance.variance_identity
alias tangent_variance_le := TangentVariance.variance_le
alias tangent_second_moment_le := TangentVariance.second_moment_le
alias tangent_variance_sharp := TangentVariance.Sharp.equality
alias constructed_tangent_hypotheses := Tangent.satisfies
alias constructed_tangent_variance_le := Tangent.variance
alias constructed_tangent_observable_variance_le := Tangent.observable

/-! ## Item 26: Stationary Markov chain tangent variance -/

alias markov_tangent_variance_le := Tangent.markov_variance
alias markov_observable_variance_le := Tangent.markov
alias markov_variance_limit := Tangent.variance_limit

/-! ## Item 27: Products, exponentials, and sampling without replacement -/

alias tangent_product_le := Products.any_product
alias tangent_exponential_le := Products.any_exponential
alias predictable_product_le := Products.comparison
alias predictable_exponential_le := Products.exponential
alias without_replacement_exponential_le := Products.without_replacement

/-! ## Item 28: Scalar tangent moments and counterexamples -/

alias tangent_scalar_moment_le := Travel.uniform_moment
alias tangent_scalar_controlled_le := Travel.controlled
alias tangent_scalar_comparison := Travel.comparison
alias tangent_rectangles := Tangent.rectangles
alias constructed_tangent_scalar_moment_le := Travel.constructed_uniform_moment
alias constructed_tangent_scalar_controlled_le := Travel.constructed_controlled
alias exists_tangent_scalar_decoupling := Travel.exists_tangent_scalar_decoupling
alias exists_tangent_scalar_moment_le := Travel.exists_tangent_uniform_moment
alias tangent_tail_counterexample := Rare.failure
alias tangent_vector_counterexample := Tree.failure

/-! ## Item 29: Differential subordination and predictable sign transforms -/

alias burkholder_differential_subordination := Burkholder.differential
alias burkholder_moment := Burkholder.moment
alias burkholder_predictable_signs := Burkholder.predictable

/-! ## Item 30: Square function and martingale Rosenthal bounds -/

alias martingale_max_square_equiv := Burkholder.maximum_square
alias martingale_rosenthal_upper := Burkholder.rosenthal
alias martingale_rosenthal_terminal := Burkholder.rosenthal_terminal
alias martingale_rosenthal_lower := Burkholder.rosenthal_lower

/-! ## Item 31: Self-normalized anytime martingale tails -/

alias self_normalized_supermartingale := SelfNormalized.exponential
alias self_normalized_crossing := SelfNormalized.crossing
alias self_normalized_upper := SelfNormalized.upper
alias self_normalized_ratio := SelfNormalized.ratio

end SomeBounds.Decoupling.Martingales
