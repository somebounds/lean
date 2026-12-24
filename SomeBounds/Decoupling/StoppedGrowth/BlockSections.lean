import SomeBounds.Decoupling.StoppedGrowth.BlockRestriction

/-!
# Conditioning on some arguments of a canonical kernel

Fubini preserves the moment and the centering conditions for almost
every choice of the fixed arguments. There are finitely many slots,
so all remaining centering conditions hold together.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {J H E : Type*} [Fintype J] [Fintype H] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (J ⊕ H → E) → ℝ}

def attachRows (q : (H → E) × (J → E)) : J ⊕ H → E := Sum.elim q.2 q.1

lemma attach_law (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (attachRows (J := J) (H := H) (E := E))
      ((iid H μ).prod (iid J μ)) (iid (J ⊕ H) μ) :=
  (measurePreserving_sumPiEquivProdPi_symm (fun _ : J ⊕ H => μ)).comp
    Measure.measurePreserving_swap

def fixRows (g : (J ⊕ H → E) → ℝ) (y : H → E) (x : J → E) := g (Sum.elim x y)

lemma Kernel.meas_fix (hg : Kernel μ p g) (y : H → E) : Measurable (fixRows g y) :=
  hg.meas.comp ((attach_law (J := J) (H := H) μ).measurable.comp measurable_prodMk_left)

lemma Kernel.lp_fix (hg : Kernel μ p g) (hp : 1 ≤ p) :
    ∀ᵐ y ∂iid H μ, MemLp (fixRows g y) (ENNReal.ofReal p) (iid J μ) := by
  have hp0 := zero_lt_one.trans_le hp
  have hi := (attach_law (J := J) (H := H) μ).integrable_comp_of_integrable (hg.power_int hp)
  filter_upwards [hi.prod_right_ae] with y hy
  refine (integrable_norm_rpow_iff (hg.meas_fix y).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  exact hy

lemma Kernel.average_fix (hg : Kernel μ p g) (j : J) (y : H → E) (x : J → E) :
    marginal (fun _ => μ) {j} (fixRows g y) x =
    marginal (fun _ => μ) {Sum.inl j} g (Sum.elim x y) := by
  let u : J ↪ J ⊕ H := ⟨Sum.inl, Sum.inl_injective⟩
  have hm := keep_law μ u
  let f := fun z => fixRows g y (draw {j} x z)
  have hf : Measurable f := (hg.meas_fix y).comp
    ((draw_law (P := fun _ : J => μ) {j}).measurable.comp measurable_prodMk_left)
  have he := integral_map (μ := iid (J ⊕ H) μ) hm.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hm.map_eq] at he
  refine he.trans ?_
  unfold marginal
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  apply congrArg g
  funext l
  cases l with
  | inl i => by_cases h : i = j <;> simp [u,draw,h]
  | inr i => simp [draw]

lemma Kernel.fix (hg : Kernel μ p g) (hp : 1 ≤ p) :
    ∀ᵐ y ∂iid H μ, Kernel μ p (fixRows g y) := by
  have hm := attach_law (J := J) (H := H) μ
  have hh (j : J) := Measure.ae_ae_of_ae_prod
    (hm.quasiMeasurePreserving.ae (hg.zero (Sum.inl j)))
  filter_upwards [hg.lp_fix hp,ae_all_iff.mpr hh] with y hy hz
  refine ⟨hg.meas_fix y,hy,?_⟩
  intro j
  filter_upwards [hz j] with x hx
  exact (hg.average_fix j y x).trans hx

lemma Kernel.sum {K : Type*} [Fintype K] {F : K → (J → E) → ℝ}
    (h : ∀ k, Kernel μ p (F k)) (hp : 1 ≤ p) :
    Kernel μ p (row univ F) := by
  have hi (k) := (h k).lp.integrable (ENNReal.one_le_ofReal.mpr hp)
  refine ⟨Finset.measurable_fun_sum univ (fun k _ => (h k).meas),
    memLp_finsetSum univ (fun k _ => (h k).lp),?_⟩
  intro j
  filter_upwards [marginal_row (P := fun _ => μ) univ {j} hi,
    ae_all_iff.mpr (fun k => (h k).zero j)] with x hx he
  exact hx.trans (sum_eq_zero fun k _ => he k)

end SomeBounds.Decoupling.StoppedBlocks
end
