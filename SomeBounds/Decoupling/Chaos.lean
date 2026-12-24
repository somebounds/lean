import SomeBounds.Decoupling.Core
import SomeBounds.Decoupling.Rectangular
import SomeBounds.Decoupling.One
import SomeBounds.Decoupling.TwoBlocks
import SomeBounds.Decoupling.Partial
import SomeBounds.Decoupling.Separate
import SomeBounds.Decoupling.SignedCopies
import SomeBounds.Decoupling.SignedSlots
import SomeBounds.Decoupling.Bonami
import SomeBounds.Decoupling.Supremum
import SomeBounds.Decoupling.SupremumIntegral
import SomeBounds.Decoupling.Nonnegative
import SomeBounds.Decoupling.Rows
import SomeBounds.Decoupling.CanonicalRows
import SomeBounds.Decoupling.SliceMax
import SomeBounds.Decoupling.OriginalQuantile
import SomeBounds.Decoupling.CanonicalLow
import SomeBounds.Decoupling.InvariantSigns
import SomeBounds.Decoupling.Sections
import SomeBounds.Decoupling.SectionsAE
import SomeBounds.Decoupling.FourTerms
import SomeBounds.Decoupling.HilbertStep
import SomeBounds.Decoupling.Scalar
import SomeBounds.Decoupling.BanachExpansion
import SomeBounds.Decoupling.ArrayMoment
import SomeBounds.Decoupling.FiniteTail
import SomeBounds.Decoupling.PartitionNorms
import SomeBounds.Decoupling.ScalarTails
import SomeBounds.Decoupling.UniformTail.UResult
import SomeBounds.Decoupling.UniformTail.AResult
import SomeBounds.Decoupling.UniformTail.OneLongBlock
import SomeBounds.Decoupling.Adjacent.NearLong
import SomeBounds.Decoupling.Adjacent.NearSharp
import SomeBounds.Decoupling.Complementary.CoupleSharp
import SomeBounds.Decoupling.Complementary.CoupleMix
import SomeBounds.Decoupling.TableTransfer.UResult
import SomeBounds.Decoupling.NativeResult
import SomeBounds.Decoupling.NativeTails

/-!
# Randomization, chaos, chaining, Rosenthal/HJ, and higher-order exponential bounds (Items 10–15)

Single-import facade combining both previously colliding frontier families
(`SomeBounds.Decoupling.TableTransfer.*` and `SomeBounds.Decoupling.UniformTail.*`)
alongside `SomeBounds.Decoupling.SliceMax` (`LargeTerms.Low`) in one unified namespace:

- **Item 10:** Canonical and partially degenerate moment randomization (`Randomization`, `Partial`),
  signed and unsigned rectangular tails (`Rectangular`, `One`, `TwoBlocks`, `Singletons.strict`,
  `UniformTail.uniform_tail`, `WholeRange.every_threshold`).
  *Open range:* unsigned factor `2^m` in the intermediate tail range `η_m < q < 2⁻ᵐ`
  for `≥ 2` nonsingleton blocks outside proved special cases.
- **Item 11:** Bonami–Beckner hypercontractivity and Paley–Zygmund lower tail (`FiniteOrder`).
- **Item 12:** Expected maximum, dyadic `L²` chaining, Dudley entropy-integral bounds, and
  Gamma-function polynomial covering bounds for sign polynomials (`FiniteOrder`, `SupremumIntegral`).
- **Item 13:** High- and low-moment Rosenthal and Hoffmann–Jørgensen bounds for nonnegative,
  canonical, and sign-invariant U-arrays (`LargeTerms`).
- **Item 14:** Order-2 four-term `L^p` and exponential tail bounds for pointwise- or a.e.-bounded
  canonical kernels with Hilbert operator-norm / bilinear-supremum equivalence (`Kernels`, `SectionsAE`).
- **Item 15:** Higher-order Banach moment/tail (`GeneralMoment.moment_tail`, true original section
  supremum), higher-order bounded real scalar moment and both Theorem 7 tail forms with original
  ungridded block `L²` section norms (`NativeSections.{bounded_moment, maximal_lp, moment, order_tail,
  threshold_tail}`: common a.e. bound is an explicit restriction; the moment factor is `K_d` on the
  `L^p` norm / `K_d^p` on the `p`th moment rather than `K_d` on the `p`th moment as printed in Adamczak
  Theorem 6, which suffices directly for Theorem 7; no grid, norm-comparison, cost-integrability, or
  supremum-measurability assumptions), and separate finite-grid scalar moment/tails
  (`TableTransfer.{summed, moment, order_tail, threshold_tail}`).
-/

noncomputable section

namespace SomeBounds.Decoupling.Chaos

/-! ## Item 10: Randomization of U-processes -/

alias randomize_canonical_process := Randomization.process_U
alias randomize_canonical_process_reverse := Randomization.process_U_reverse
alias randomize_canonical_independent := Randomization.process_independent
alias randomize_partial_lower := Partial.lower
alias randomize_partial_upper := Partial.upper
alias randomize_partial_copies_lower := Partial.copies_lower
alias randomize_partial_copies_upper := Partial.copies_upper
alias randomize_partial_separate_lower := Partial.separate_lower
alias randomize_partial_separate_upper := Partial.separate_upper

alias randomize_signed_tail := Rectangular.signed_tail
alias randomize_signed_tail_order_one := One.signed_tail
alias randomize_unsigned_tail_closed := Rectangular.unsigned_tail
alias randomize_unsigned_tail_gap := Rectangular.unsigned_gap
alias randomize_unsigned_tail_large := Rectangular.unsigned_large
alias randomize_unsigned_tail_two_blocks := TwoBlocks.strict
alias randomize_unsigned_tail_one_long_block := Singletons.strict
alias randomize_unsigned_tail_small := UniformTail.uniform_tail
alias randomize_unsigned_tail_all_thresholds := WholeRange.every_threshold
alias randomize_unsigned_tail_adjacent := Adjacent.every_threshold
alias randomize_unsigned_tail_adjacent_sharp := Adjacent.sharp_tail
alias randomize_unsigned_tail_complementary := Complementary.strict_window
alias randomize_unsigned_tail_complementary_order_two := Complementary.order_two

/-! ## Item 11: Bonami–Beckner sign polynomials -/

alias bonami_moment := FiniteOrder.bonami
alias bonami_fourth := FiniteOrder.bonami_fourth
alias bonami_lower_tail := FiniteOrder.bonami_lower
alias bonami_walsh_moment := FiniteOrder.walsh_moment

/-! ## Item 12: Supremum and chaining of sign polynomials -/

alias sign_poly_max_log := FiniteOrder.max_log
alias sign_poly_chaining := FiniteOrder.chain_bound
alias sign_poly_covering_chain := FiniteOrder.polynomial_chain
alias sign_poly_covering_sup := FiniteOrder.polynomial_supremum
alias sign_poly_dyadic_le_dudley_integral := FiniteOrder.dyadic_sum_le_dudley_integral
alias sign_poly_dudley_integral_chain := FiniteOrder.dudley_integral_chain
alias sign_poly_dudley_integral_sup := FiniteOrder.dudley_integral_supremum
alias sign_poly_entropy_integral_le := FiniteOrder.polynomial_entropy_integral_integrable_and_le
alias sign_poly_gamma_chain := FiniteOrder.polynomial_gamma_chain
alias sign_poly_gamma_sup := FiniteOrder.polynomial_gamma_supremum

/-! ## Item 13: Rosenthal and Hoffmann–Jørgensen bounds -/

alias rosenthal_nonnegative := LargeTerms.Rows.Array.rosenthal
alias hj_nonnegative := LargeTerms.Rows.Array.hoffmann_jorgensen
alias rosenthal_canonical := LargeTerms.Rows.Canonical.Centered.rosenthal
alias hj_canonical := LargeTerms.Rows.Canonical.Centered.hoffmann_jorgensen
alias rosenthal_canonical_low := LargeTerms.LowSigns.rosenthal
alias hj_canonical_low := LargeTerms.LowSigns.hoffmann_jorgensen
alias rosenthal_invariant_low := LargeTerms.LowSigns.Invariant.rosenthal
alias hj_low_original_quantile := LargeTerms.Low.hoffmann_jorgensen

/-! ## Item 14: Order-2 four-term exponential bound -/

alias order_two_moment := Kernels.moment
alias order_two_four_terms := Kernels.four_terms
alias order_two_exponential_tail := Kernels.exponential_tail
alias order_two_tail_min := Kernels.tail_min
alias order_two_operator_iff_bilinear := Kernels.operator_iff_bilinear
alias order_two_clip_assumptions := Kernels.clip_assumptions
alias order_two_four_terms_ae := Kernels.four_terms_ae
alias order_two_moment_ae := Kernels.moment_ae
alias order_two_exponential_tail_ae := Kernels.exponential_tail_ae
alias order_two_tail_min_ae := Kernels.tail_min_ae
alias scalar_rosenthal := Scalar.rosenthal
alias hilbert_step_moment := HilbertStep.moment

/-! ## Item 15: Higher-order Banach and scalar bounds -/

alias higher_order_banach_finite_moment := BanachMoments.finite_moment
alias higher_order_banach_finite_tail := BanachMoments.finite_tail
alias higher_order_banach_moment_tail := GeneralMoment.moment_tail
alias higher_order_scalar_table_summed := TableTransfer.summed
alias higher_order_scalar_moment_grid := TableTransfer.moment
alias higher_order_scalar_order_tail_grid := TableTransfer.order_tail
alias higher_order_scalar_threshold_tail_grid := TableTransfer.threshold_tail
alias higher_order_scalar_native_moment := NativeSections.bounded_moment
alias higher_order_scalar_native_maximal_lp := NativeSections.maximal_lp
alias higher_order_scalar_native_moment_of_lp := NativeSections.moment
alias higher_order_scalar_native_order_tail := NativeSections.order_tail
alias higher_order_scalar_native_threshold_tail := NativeSections.threshold_tail

end SomeBounds.Decoupling.Chaos
