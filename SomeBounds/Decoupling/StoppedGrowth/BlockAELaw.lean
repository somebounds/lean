import SomeBounds.Decoupling.StoppedGrowth.BlockSelection

/-!
# Restrict the source to a set of probability one

This lets us omit the paths on which a stopping time is infinite.
No event at a finite time has to decide membership in that set.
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

open ProbabilityTheory

lemma full_set {τ : Ω → WithTop ℕ}
    (ha : ∀ᵐ ω ∂P, τ ω = ↑(T ω)) :
    ∃ S : Set Ω, MeasurableSet S ∧ (∀ᵐ ω ∂P, ω ∈ S) ∧ ∀ ω ∈ S, τ ω = ↑(T ω) := by
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  refine ⟨Nᶜ,hm.compl,?_,fun ω h => Classical.byContradiction fun he => h (hN he)⟩
  rw [ae_iff]
  simpa using hn

lemma full_law {S : Set Ω} (hm : MeasurableSet S) (ha : ∀ᵐ ω ∂P, ω ∈ S) :
    MeasurePreserving (Subtype.val : S → Ω) (P.comap Subtype.val) P := by
  refine ⟨measurable_subtype_coe,?_⟩
  rw [map_comap_subtype_coe hm,Measure.restrict_eq_self_of_ae_mem ha]

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma Source.pull {W : Type*} [MeasurableSpace W] {Q : Measure W} [IsProbabilityMeasure Q]
    {u : W → Ω} (hx : Source P μ X) (hv : MeasurePreserving u Q P) :
    Source Q μ (fun j w => X j (u w)) := by
  have h (j) := (hx.draws j).comp hv
  refine ⟨h,?_⟩
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (P := Q) (fun j => (h j).measurable)).mpr ?_
  let F := fun ω j => X j ω
  have hf : Measurable F := Measurable.of_eval (fun j => (hx.draws j).measurable)
  change Q.map (F ∘ u) = _
  rw [← Measure.map_map hf hv.measurable,hv.map_eq]
  refine (hx.indep.map_fun_eq_infinitePi_map (fun j => (hx.draws j).measurable)).trans ?_
  have he : (fun j => P.map (X j)) = (fun j => Q.map (X j ∘ u)) :=
    funext fun j => (hx.draws j).map_eq.trans (h j).map_eq.symm
  rw [he]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma Source.pull_stop {W : Type*} [MeasurableSpace W] {Q : Measure W}
    {u : W → Ω} (hx : Source P μ X) (hy : Source Q μ (fun j w => X j (u w)))
    {τ : Ω → WithTop ℕ} (ht : IsStoppingTime (StoppedU.past hx.obs) τ)
    (he : ∀ w, τ (u w) = ↑(T (u w))) :
    IsStoppingTime (StoppedU.past hy.obs) (fun w => (T (u w) : WithTop ℕ)) := by
  intro b
  obtain ⟨A,ha,hh⟩ := hx.event (ht b)
  have hm : Measurable[StoppedU.past hy.obs b] (fun w => sample X b (u w)) := by
    have h (j : Fin b) := StoppedU.before hy.obs j.isLt
    let : MeasurableSpace W := StoppedU.past hy.obs b
    exact Measurable.of_eval h
  have hset : {w | (T (u w) : WithTop ℕ) ≤ ↑b} = (fun w => sample X b (u w)) ⁻¹' A := by
    ext w
    change (T (u w) : WithTop ℕ) ≤ ↑b ↔ u w ∈ sample X b ⁻¹' A
    rw [hh,← he w]
    rfl
  exact hset.symm ▸ hm ha

end SomeBounds.Decoupling.StoppedBlocks
end
