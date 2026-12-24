import SomeBounds.Decoupling.SymmetricSums
import SomeBounds.Decoupling.ScalarMoments
import SomeBounds.Decoupling.NonnegativeCopies

/-!
# Independent sums, Latała sharp moments, and marginal-copy comparisons (Items 16–18)

Single-import facade for:
- **Item 16:** Lévy maximal inequalities, Hoffmann–Jørgensen large-jump & quantile bounds,
  and Khinchin–Kahane moment comparison for symmetric Banach-valued independent sums (`Reflection`).
- **Item 17:** Sharp scalar `L^p` moment estimates via marginal laws (`MomentProduct` / Latała).
- **Item 18:** Sharp factor-2 second-moment comparison for dependent nonnegative summands and
  Horvitz–Thompson sums (`NonnegativeCopies`).
-/

noncomputable section

namespace SomeBounds.Decoupling.IndependentSums

/-! ## Item 16: Symmetric Banach-valued independent sums -/

alias levy_maximal := Reflection.levy
alias levy_partial := Reflection.levy_partial
alias levy_individual := Reflection.levy_individual
alias hoffmann_jorgensen_large_jump := Reflection.large_jump
alias hoffmann_jorgensen_moment := Reflection.hoffmann
alias khinchin_kahane := Reflection.kahane
alias symmetric_compare_moments := Reflection.compare_moments

/-! ## Item 17: Sharp scalar moments (Latała) -/

alias latala_nonnegative := MomentProduct.nonnegative_sums
alias latala_symmetric := MomentProduct.symmetric_sums
alias latala_comparison := MomentProduct.comparison

/-! ## Item 18: Dependent nonnegative summands and Horvitz–Thompson -/

alias nonnegative_copies_identity := NonnegativeCopies.identity
alias nonnegative_copies_sharpened := NonnegativeCopies.sharpened
alias nonnegative_copies_second_moment := NonnegativeCopies.second_moment
alias horvitz_thompson_second_moment := NonnegativeCopies.horvitz_thompson
alias nonnegative_copies_sharp := NonnegativeCopies.sharp

end SomeBounds.Decoupling.IndependentSums
