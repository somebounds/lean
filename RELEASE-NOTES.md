# Changes since v0.2.0

SomeBounds now imports four packages that adapt existing Lean proofs to Lean 4.36.0 and Mathlib at fc4f59e5. SLTCompat covers chaining, concentration and matrix inequalities. AutoResCompat supplies Gaussian comparisons and one-sided contraction. FLTCompat supplies analytic measurability. StatLeanCompat handles probability spaces that change between rows. See [sources, adaptations and authors](PROVENANCE.md) and [notices](licenses/).

The library has 654 SomeBounds modules and 46 modules in its dependencies. The earlier imports for adapted code still work. The search index lists 9,254 declarations, including 6,485 theorems.

For users of v0.2.0, the Partition import still forwards to AdmissibleChain. Positional calls work. For named arguments in Admissible, costLE, gamma2_le_of_chain and chaining_tail, replace p with π. In the last two replace hp with hπ as well.

The 700 designated checks use at most propositional extensionality, classical choice and quotient soundness. The check concerns the formal statements in Lean.
