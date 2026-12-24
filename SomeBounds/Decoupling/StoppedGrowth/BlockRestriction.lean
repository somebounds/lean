import SomeBounds.Decoupling.StoppedGrowth.BlockMask
import SomeBounds.Decoupling.StoppedGrowth.BlockProduct

/-!
# Comparing arbitrary row lengths

Keep the entries indexed by an embedding of the shorter row into
the longer one. Their product law gives exactly the shorter row norm.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

open ProbabilityTheory
variable {J I B E : Type*} [Fintype J] [Fintype I] [Fintype B] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (J → E) → ℝ}

lemma keep_law (μ : Measure E) [IsProbabilityMeasure μ] (u : B ↪ I) :
    MeasurePreserving (fun x : I → E => x ∘ u) (iid I μ) (iid B μ) := by
  have hi : iIndepFun (fun a : I => fun x : I → E => x a) (iid I μ) :=
    iIndepFun_pi (μ := fun _ => μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨Measurable.of_eval (fun j => measurable_pi_apply (u j)), ?_⟩
  have h := (hi.precomp u.injective).map_fun_eq_pi_map
    (fun j => (measurable_pi_apply (u j)).aemeasurable)
  refine h.trans (congrArg (fun Q : B → Measure E => Measure.pi Q) ?_)
  exact funext (fun j => (measurePreserving_eval (fun _ : I => μ) (u j)).map_eq)

def keep (u : B ↪ I) (z : J × I) : Bool := decide (z.2 ∈ Set.range u)

omit [MeasurableSpace E] in
lemma partial_eq [MeasurableSpace E] (u : B ↪ I) (g : (J → E) → ℝ) (x : J → I → E) :
    partialBox (keep u) g x = box B g (fun j => x j ∘ u) := by
  let f : (J → B) ↪ (J → I) := ⟨fun k => u ∘ k,fun _ _ he =>
    funext fun j => u.injective (congrFun he j)⟩
  have hh (k : J → I) :
      colors choices (keep u) k = (fun _ => true) ↔ k ∈ univ.map f := by
    rw [mem_map]
    constructor
    · intro he
      have he' (j) : k j ∈ Set.range u := by
        simpa [colors,keep,choices] using congrFun he j
      choose l hl using he'
      exact ⟨l,mem_univ _,funext hl⟩
    · rintro ⟨l,_,rfl⟩
      funext j
      exact decide_eq_true (show u (l j) ∈ Set.range u from ⟨l j,rfl⟩)
  unfold partialBox
  simp only [hh,← sum_filter]
  rw [show univ.filter (fun k => k ∈ univ.map f) = univ.map f by ext; simp,sum_map]
  rfl

theorem Kernel.mono (hg : Kernel μ p g) (hp : 1 ≤ p) (u : B ↪ I) :
    D B μ p g ≤ D I μ p g := by
  have h := hg.blocks B hp
  have hm : MeasurePreserving (fun x : J → I → E => fun j => x j ∘ u)
      (iid J (iid I μ)) (iid J (iid B μ)) :=
    measurePreserving_pi _ _ (fun _ => keep_law μ u)
  have hi := hm.integrable_comp_of_integrable (h.power_int hp)
  have he := integral_map (μ := iid J (iid I μ)) (f := fun x => |box B g x|^p)
    hm.measurable.aemeasurable ((continuous_abs.measurable.comp h.meas).pow_const p).aestronglyMeasurable
  rw [hm.map_eq] at he
  have hu := hg.retained hp (keep (J := J) u) (by simp only [partial_eq]; exact hi)
  unfold moment at hu
  simp only [partial_eq] at hu
  unfold D moment
  rw [he]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hu
    (inv_nonneg.mpr (zero_le_one.trans hp))

theorem Kernel.shorter (hg : Kernel μ p g) (hp : 1 ≤ p) {b n : ℕ} (hb : b ≤ n) :
    D (Fin b) μ p g ≤ D (Fin n) μ p g :=
  hg.mono hp (Fin.castLEEmb hb)

theorem Kernel.backward [Nonempty J] (hg : Kernel μ p g) (hp : 1 ≤ p)
    (hu : p ≤ 2) {b n : ℕ} (hb : 65536 * b ≤ n) :
    D (Fin b) μ p g ≤ D (Fin n) μ p g / 4 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 65536 × Fin b) ≤ Fintype.card (Fin n) by simpa using hb)
  exact (hg.product_growth (Fin 65536) (Fin b) hp hu (by simp)).trans
    (div_le_div_of_nonneg_right (hg.mono hp e) (by norm_num))

end SomeBounds.Decoupling.StoppedBlocks
end
