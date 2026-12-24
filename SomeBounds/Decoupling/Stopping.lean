import SomeBounds.Decoupling.WaldIdentities
import SomeBounds.Decoupling.StoppedMaxima
import SomeBounds.Decoupling.StoppedLimit
import SomeBounds.Decoupling.StoppedU
import SomeBounds.Decoupling.StoppingIdentities
import SomeBounds.Decoupling.StoppedGrowth.BlockFiniteAE

/-!
# Stopped sums, stopped canonical U-statistics, and exact crossing identities (Items 19–23)

Single-import facade for:
- **Item 19:** Wald's first and second identities (`Wald`).
- **Item 20:** Two-sided stopped-maxima decoupling for independent Banach-valued increments,
  both bounded and unbounded stopping times (`StoppedMax`).
- **Item 21:** Stopped canonical U-statistics: martingale property, bounded/dominated mean zero
  (`StoppedU`), and maximal moment bound + a.s.-finite integrability/zero mean for `1 ≤ p ≤ 2`
  (`StoppedBlocks.finite_ae`).
- **Item 22:** Stopped martingale running-paths identity and limit (`Stopping`).
- **Item 23:** Exact Ville crossing probability decomposition (`Stopping`).
-/

noncomputable section

namespace SomeBounds.Decoupling.Stopping

/-! ## Item 19: Wald's identities -/

alias wald_first := Wald.first
alias wald_second := Wald.second

/-! ## Item 20: Stopped maxima of independent Banach sums -/

alias stopped_max_powers := StoppedMax.powers
alias stopped_max_growth := StoppedMax.both
alias stopped_max_good_lambda := StoppedMax.good_lambda
alias stopped_max_powers_unbounded := StoppedMax.powers_unbounded
alias stopped_max_growth_unbounded := StoppedMax.both_unbounded

/-! ## Item 21: Stopped canonical U-statistics -/

alias stopped_ustat_martingale := StoppedU.martingale
alias stopped_ustat_bounded_mean_zero := StoppedU.bounded
alias stopped_ustat_unbounded_mean_zero := StoppedU.unbounded
alias stopped_ustat_maximal_le_two := StoppedBlocks.finite_ae

/-! ## Item 22: Running paths of stopped martingales -/

alias martingale_stopped_split := split
alias martingale_running_paths := running
alias martingale_finite_limit := finite_limit
alias martingale_running_paths_limit := running_limit

/-! ## Item 23: Exact Ville crossing balance -/

alias ville_exact_crossing := crossing
alias ville_exact_deductions_nonneg := losses_nonneg

end SomeBounds.Decoupling.Stopping
