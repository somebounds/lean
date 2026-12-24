import SomeBounds.Decoupling.StoppedGrowth.BlockEntry

/-!
# At order zero nothing changes

The empty tuple contributes the same kernel at every time. This is
the starting case for induction on the number of original arguments.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {E H : Type*} [MeasurableSpace E] [Fintype H] {h b n : ℕ}
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (Fin h ⊕ H → E) → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → E} {T : Ω → ℕ} {k : ℕ} {f : (Fin k → E) → ℝ}

omit [MeasurableSpace Ω] [MeasurableSpace E] [Fintype H] in
lemma no_old (g : (Fin 0 ⊕ H → E) → ℝ) (X : ℕ → Ω → E) (s : ℕ) (ω : Ω) (z : H → E) :
    partialAt X g s ω z = g (Sum.elim Fin.elim0 z) := by
  let i : Fin 0 ↪ Fin s := ⟨Fin.elim0,fun a => Fin.elim0 a⟩
  have hi : initial i (Fin.last s).val := ⟨fun {a} => Fin.elim0 a,fun a => Fin.elim0 a⟩
  rw [partialAt,advance_sum,sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,hi⟩)]
  · have he : sample X s ω ∘ i = Fin.elim0 := funext fun a => Fin.elim0 a
    rw [he]
  intro j _ hn
  exact (hn (Function.Embedding.ext fun a => Fin.elim0 a)).elim

omit [IsProbabilityMeasure μ] in
lemma null_D (hp : 1 ≤ p) (b : ℕ) : D (Fin b) μ p (0 : (H → E) → ℝ) = 0 := by
  have hp0 := (zero_lt_one.trans_le hp).ne'
  simp [D,moment,box,Real.zero_rpow hp0,Real.zero_rpow (inv_ne_zero hp0)]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem no_change (g : (Fin 0 ⊕ H → E) → ℝ) (hp : 1 ≤ p) (X : ℕ → Ω → E)
    (T : Ω → ℕ) (B : ℕ → ℕ) (j : ℕ) (ω : Ω) :
    changeValue B μ p T (partialAt X g) j ω = 0 := by
  let F := fun s => partialAt X g s ω
  have he (s : ℕ) : F (B j) - F s = 0 := by
    apply sub_eq_zero.mpr
    funext z
    exact (no_old g X _ ω z).trans (no_old g X _ ω z).symm
  have hz : oscillation μ p F (B j) (B (j+1)) = 0 := by
    refine le_antisymm (sup'_le _ _ fun s _ => ?_) (osc_nonneg _ _ _ _ _)
    rw [he,null_D hp]
  change (if B j ≤ T ω then ENNReal.ofReal
    (oscillation μ p F (B j) (B (j+1)) ^ p) else 0) = 0
  simp [hz,Real.zero_rpow (zero_lt_one.trans_le hp).ne']

end SomeBounds.Decoupling.StoppedBlocks
end
