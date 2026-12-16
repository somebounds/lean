import Mathlib

open Set

namespace MeasurableMinimum

variable {W : Type*} [MeasurableSpace W]

/-- On the Cantor set break ties by taking the leftmost minimizer.
It lies below a cut iff the minimum on the closed initial segment equals
the global minimum. Extended real infima handle empty initial segments. -/
private theorem leftmost (g : W → cantorSet → ℝ)
    (hm : ∀ t, Measurable (fun w => g w t)) (hc : ∀ w, Continuous (g w)) :
    ∃ s : W → cantorSet, Measurable s ∧ ∀ w t, g w (s w) ≤ g w t := by
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let : Nonempty cantorSet := ⟨cantorSetHomeomorphNatToBool.symm (fun _ => false)⟩
  let A (w : W) := {t | ∀ u, g w t ≤ g w u}
  have pick (w : W) : ∃ t ∈ A w, ∀ u ∈ A w, (t : ℝ) ≤ (u : ℝ) := by
    have closed : IsClosed (A w) := by
      simp only [A, ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_le (hc w) continuous_const
    obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hc w).continuousOn
    obtain ⟨s, hs, h⟩ := closed.isCompact.exists_isMinOn
      ⟨t, fun u => ht (mem_univ u)⟩ continuous_subtype_val.continuousOn
    exact ⟨s, hs, fun _ hu => h hu⟩
  choose s hs least using pick
  refine ⟨s, ?_, hs⟩
  let val (B : Set cantorSet) (w : W) := ⨅ t : B, (g w t : EReal)
  have mv (B : Set cantorSet) : Measurable (val B) := by
    have h := measurable_iInf_of_upperSemicontinuous
      (f := fun t : B => fun w => (g w t : EReal))
      (fun t => continuous_coe_real_ereal.measurable.comp (hm t))
      (fun w => (continuous_coe_real_ereal.comp ((hc w).comp continuous_subtype_val)).upperSemicontinuous)
    convert h using 1
    ext w
    rw [iInf_apply]
  have eq (B : Set cantorSet) (w : W) (t : cantorSet) (ht : t ∈ B)
      (h : ∀ u ∈ B, g w t ≤ g w u) : val B w = (g w t : EReal) :=
    le_antisymm (iInf_le _ (⟨t, ht⟩ : B))
      (le_iInf fun u => EReal.coe_le_coe_iff.mpr (h u u.property))
  suffices Measurable (fun w => (s w : ℝ)) from this.subtype_mk
  apply measurable_of_Iic
  intro x
  let B := {t : cantorSet | (t : ℝ) ≤ x}
  have cut : (fun w => (s w : ℝ)) ⁻¹' Iic x = {w | val B w = val univ w} := by
    ext w
    change s w ∈ B ↔ val B w = val univ w
    rw [eq univ w (s w) (mem_univ _) (fun u _ => hs w u)]
    refine ⟨fun h => eq B w (s w) h (fun u _ => hs w u), fun h => ?_⟩
    have ne : B.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn] at h
      simp [val] at h
    have compact : IsCompact B := (isClosed_le continuous_subtype_val continuous_const).isCompact
    obtain ⟨t, ht, hmin⟩ := compact.exists_isMinOn ne (hc w).continuousOn
    rw [eq B w t ht (fun _ hu => hmin hu), EReal.coe_eq_coe_iff] at h
    exact (least w t (fun u => h.trans_le (hs w u))).trans ht
  rw [cut]
  exact measurableSet_eq_fun (mv B) (mv univ)

/-- A measurable minimizer over a fixed nonempty compact metric set. -/
theorem compactSelection {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (K : Set F) (ne : K.Nonempty) (compact : IsCompact K) (f : W → F → ℝ)
    (hm : Measurable (Function.uncurry f)) (hc : ∀ w, ContinuousOn (f w) K) :
    ∃ g : W → F, Measurable g ∧ ∀ w, g w ∈ K ∧ ∀ v ∈ K, f w (g w) ≤ f w v := by
  let : Nonempty K := ne.to_subtype
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  obtain ⟨p, hp, surj⟩ := exists_nat_bool_continuous_surjective_of_compact K
  let q := p ∘ cantorSetHomeomorphNatToBool
  have cq : Continuous q := hp.comp cantorSetHomeomorphNatToBool.continuous
  obtain ⟨s, ms, hs⟩ := leftmost (fun w t => f w (q t))
    (fun t => hm.comp (measurable_id.prodMk measurable_const))
    (fun w => (hc w).domRestrict.comp cq)
  refine ⟨fun w => q (s w), (continuous_subtype_val.comp cq).measurable.comp ms,
    fun w => ⟨(q (s w)).property, ?_⟩⟩
  intro v hv
  obtain ⟨t, ht⟩ := (surj.comp cantorSetHomeomorphNatToBool.surjective) (⟨v, hv⟩ : K)
  have h := hs w t
  change q t = _ at ht
  rw [ht] at h
  exact h

end MeasurableMinimum
