import SomeBounds.Decoupling.Core
import SomeBounds.Decoupling.PartitionLoss
import SomeBounds.Decoupling.Canonical
import SomeBounds.Decoupling.Hoeffding
import SomeBounds.Decoupling.ArgumentSymmetry
import SomeBounds.Decoupling.Polynomial

/-!
# U-statistics, sample-splitting partitions, Hoeffding decomposition, and decoupling (Items 1–9)

Single-import facade for:
- **Items 1–2:** Fixed-size uniform labeled partition averaging, variance, and convex-loss transfer (`FixedPartition`, `PartitionLoss`).
- **Item 3:** Exact full and split variances for canonical kernels (`FixedPartition.Canonical`).
- **Item 4:** Hoeffding orthogonal decomposition and variance by order (`Hoeffding`).
- **Items 5–6:** Forward and reverse Banach-valued convex decoupling and argument-symmetry counterexample (`ConvexDecoupling`, `ArgumentSymmetry`).
- **Items 7–8:** Tail decoupling and maxima over countable kernel classes (`ConvexDecoupling`, `Maxima`).
- **Item 9:** Homogeneous multilinear forms and mixed-degree polynomials (`Polynomial`).
-/

open MeasureTheory Finset

noncomputable section

namespace SomeBounds.Decoupling.UStats

/-! ## Normalization bridge -/

/-- `Hoeffding.statistic` agrees definitionally with `uStatAvgOf`. -/
theorem hoeffding_statistic_eq_uStatAvgOf {I S : Type*} [Fintype I] {m : ℕ}
    (h : (Fin m → S) → ℝ) (x : I → S) :
    Hoeffding.statistic h x = uStatAvgOf h x :=
  rfl

/-! ## Items 1–2: Uniform fixed-size splits and loss transfer -/

alias split_average_eq_full := FixedPartition.normalized
alias split_card := FixedPartition.aligned_card
alias split_exists := FixedPartition.available
alias independent_blocks := FixedPartition.independent_blocks
alias independent_selected := FixedPartition.independent_selected
alias variance_le_avg_split := FixedPartition.variance_bound
alias variance_le_fixed_split_iid := FixedPartition.iid_fixed
alias convex_loss_le_avg_split := FixedPartition.convexSplit
alias convex_loss_le_fixed_split_iid := FixedPartition.convexFixed
alias convex_loss_le_avg_split_extended := FixedPartition.convexSplitExtended
alias convex_loss_le_fixed_split_iid_extended := FixedPartition.convexFixedExtended

/-! ## Item 3: Exact variance for canonical kernels -/

alias canonical_variance_full := FixedPartition.Canonical.iid_exact
alias canonical_variance_split := FixedPartition.Canonical.iid_split
alias canonical_variance_ratio := FixedPartition.Canonical.iid_cost
alias canonical_variance_halves := FixedPartition.Canonical.iid_halves

/-! ## Item 4: Hoeffding orthogonal decomposition -/

alias hoeffding_decomposition := Hoeffding.decomposition
alias hoeffding_expansion := Hoeffding.expansion
alias hoeffding_orthogonal := Hoeffding.orthogonal
alias hoeffding_canonical := Hoeffding.canonical
alias hoeffding_projection := Hoeffding.projection
alias hoeffding_variance_by_order := Hoeffding.variance_by_order
alias hoeffding_kernel_variance := Hoeffding.kernel_variance
alias hoeffding_after_linear := Hoeffding.after_linear

/-! ## Items 5–6: Forward and reverse convex decoupling -/

alias convex_forward := SomeBounds.Decoupling.convexDecoupling
alias convex_forward_two := SomeBounds.Decoupling.convexDecoupling_two
alias convex_forward_canonical := SomeBounds.Decoupling.convexDecoupling_canonical
alias convex_forward_offDiag_canonical := SomeBounds.Decoupling.convexDecoupling_offDiag_canonical
alias convex_reverse := SomeBounds.Decoupling.convexDecoupling_reverse
alias argument_symmetry_counterexample := ArgumentSymmetry.fails

/-! ## Items 7–8: Tail decoupling and countable-class maxima -/

alias tail_forward := SomeBounds.Decoupling.tailDecoupling
alias tail_reverse := SomeBounds.Decoupling.tailDecoupling_reverse
alias maxima_convex_forward := Maxima.forward
alias maxima_convex_reverse := Maxima.reverse
alias maxima_tail_forward := Maxima.forward_tail
alias maxima_tail_reverse := Maxima.reverse_tail
alias maxima_moment_forward := Maxima.forward_moment
alias maxima_moment_reverse := Maxima.reverse_moment

/-! ## Item 9: Homogeneous and mixed-degree polynomials -/

alias poly_homogeneous_forward := Polynomial.homogeneous_forward
alias poly_homogeneous_reverse := Polynomial.homogeneous_reverse
alias poly_homogeneous_tail := Polynomial.homogeneous_tail
alias poly_homogeneous_tail_reverse := Polynomial.homogeneous_tail_reverse
alias poly_mixed_convex := Polynomial.mixed_convex
alias poly_mixed_tails := Polynomial.mixed_tails

end SomeBounds.Decoupling.UStats
