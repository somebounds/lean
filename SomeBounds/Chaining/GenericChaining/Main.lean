import SomeBounds.Chaining.GenericChaining.UpperBound

/-!
# Generic chaining

The two comparison inequalities use the same universal constant.
For the process and linear bounds see Vershynin (2018), Theorem 8.5.5
and Corollary 8.6.3. The finite Euclidean majorizing measures theorem
(Talagrand, 2014, Theorem 2.4.1) is proved in MajorizingMeasures.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace GenericChaining

/-- Comparison with the Gaussian process indexed by the range of y. -/
def ProcessBound (C : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type} [Nonempty ι] [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι]
    {d : ℕ} (Z : ι → Ω → ℝ) (y : ι → V d) (t0 : ι) (L D : ℝ),
    0 ≤ L → 0 ≤ D →
    (∀ t, Measurable (Z t)) → (∀ ω, Continuous (fun t ↦ Z t ω)) →
    (∀ ω, Z t0 ω = 0) →
    (∀ s t, HasPsi2Bound P (fun ω ↦ Z t ω - Z s ω) (L * ‖y t - y s‖)) →
    (∀ s t, ‖y t - y s‖ ≤ D) →
    ∀ u : ℝ, 0 ≤ u →
      P.real {ω | ∃ t : ι, C * L * (gaussWidth (Set.range y) + u * D) < |Z t ω|} ≤
        2 * Real.exp (-u ^ 2)

/-- The linear comparison uses the radius about zero. -/
def LinearBound (C : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (z : Ω → V d) (T : Set (V d)) (L : ℝ),
    0 ≤ L → (0 : V d) ∈ T → Bornology.IsBounded T →
    (∀ v : V d, HasPsi2Bound P (fun ω ↦ ⟪v, z ω⟫) (L * ‖v‖)) →
    ∀ u : ℝ, 0 ≤ u →
      P.real {ω | ∃ x ∈ T, C * L * (gaussWidth T + u * setRad T) < |⟪z ω, x⟫|} ≤
        2 * Real.exp (-u ^ 2)

theorem genericChaining_process : ProcessBound C_gc := by
  intro Ω _ P _ ι _ _ _ d Z y t0 L D hL hD _ hcont h0 hZ hd u hu
  have hb : Bornology.IsBounded (Set.range y) := by
    apply Metric.isBounded_range_iff.mpr
    exact ⟨D, fun x z => by rw [dist_eq_norm]; exact hd z x⟩
  exact genericChaining_separable Z y t0 hL hD hb (fun t => Set.mem_range_self t) hcont h0 hZ
    (hd t0) hu

theorem genericChaining_linear : LinearBound C_gc := by
  intro Ω _ P _ d z T L hL h0 hT hz u hu
  let a : T := ⟨0, h0⟩
  have : Nonempty T := ⟨a⟩
  let Z (t : T) (ω : Ω) := ⟪z ω, t.val⟫
  have hD := (norm_nonneg _).trans (norm_le_setRad hT h0)
  have hZ (s t : T) : HasPsi2Bound P (fun ω => Z t ω - Z s ω) (L * ‖t.val - s.val‖) := by
    have h := hz (t.val - s.val)
    simp_rw [real_inner_comm _ (t.val - s.val), inner_sub_right] at h
    exact h
  have h := genericChaining_separable Z (fun t => t.val) a hL hD hT
    (fun t => t.property) (fun ω => (continuous_const (y := z ω)).inner continuous_subtype_val)
    (fun ω => by simp [Z, a]) hZ (fun t => by
      simpa [a] using norm_le_setRad hT t.property) hu
  simpa only [Z, Subtype.exists, exists_prop] using h

/-- One universal constant works for both the process and the linear comparison. -/
theorem genericChaining : ∃ C : ℝ, 1 ≤ C ∧ ProcessBound C ∧ LinearBound C :=
  ⟨C_gc, one_le_C_gc, genericChaining_process, genericChaining_linear⟩

end GenericChaining
