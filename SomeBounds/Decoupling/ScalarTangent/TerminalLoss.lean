import SomeBounds.Decoupling.ScalarTangent.SeedMarginals

/-!
# Undoing symmetrization

Pay for taking a difference twice, once to split the copied
difference and once to put the first copy back. All probabilities
here refer to the actual draws, even when the losses are unbounded.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval Real
open scoped ENNReal
namespace SomeBounds.Decoupling.Travel
open Tangent Tangent.Pair TangentGrowth Products SmallTail

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
  {P : Measure Ω} {D Y : ℕ → Ω → ℝ} {F : ℕ → Ω → I → ℝ} {ψ : I → I × I}
  {Φ : ℝ → ℝ} {q : ℝ}

lemma split_cost {X Y Z : Ω → ℝ} (P : Measure Ω) (hc : Measurable Φ)
    (hm : MonotoneOn Φ (Ici 0)) (hg : ∀ u, 0 ≤ u → Φ (2*u) ≤ (2:ℝ)^q * Φ u)
    (mx : Measurable X) (my : Measurable Y) (hz : ∀ ω, 0 ≤ Z ω)
    (h : ∀ ω, Z ω ≤ X ω + Y ω) :
    cost P Φ Z ≤ ENNReal.ofReal ((2:ℝ)^q) * (cost P Φ X + cost P Φ Y) := by
  unfold cost
  have m1 : Measurable (fun ω => ENNReal.ofReal (Φ (X ω))) := (hc.comp mx).ennreal_ofReal
  have m2 : Measurable (fun ω => ENNReal.ofReal (Φ (Y ω))) := (hc.comp my).ennreal_ofReal
  have m3 : Measurable (fun ω => ENNReal.ofReal (Φ (X ω)) + ENNReal.ofReal (Φ (Y ω))) := m1.add m2
  rw [← lintegral_add_left m1,← lintegral_const_mul _ m3]
  apply lintegral_mono
  intro ω
  let a := max (X ω) (Y ω)
  have hu : Z ω ≤ 2*a := (h ω).trans (by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _))
  have ha : 0 ≤ a := by linarith [hz ω]
  have he := ENNReal.ofReal_le_ofReal ((hm (hz ω) ((hz ω).trans hu) hu).trans (hg a ha))
  rw [ENNReal.ofReal_mul (by positivity)] at he
  refine he.trans (mul_le_mul_right ?_ _)
  rcases le_total (X ω) (Y ω) with hxy|hxy
  · rw [show a = Y ω from max_eq_right hxy]
    exact le_add_of_nonneg_left bot_le
  rw [show a = X ω from max_eq_left hxy]
  exact le_add_of_nonneg_right bot_le

variable (h : ∀ i, Draw P (ℱ i) (D i) (F i))
include h

lemma copied_split (hψ : MeasurePreserving ψ volume seeds₂)
    (hc : Measurable Φ) (hm : MonotoneOn Φ (Ici 0))
    (hg : ∀ u, 0 ≤ u → Φ (2*u) ≤ (2:ℝ)^q * Φ u) (n : ℕ) :
    cost ((P.prod uniforms).prod uniforms) Φ (last (copy (newDifference ψ F)) n) ≤
    ENNReal.ofReal ((2:ℝ)^q) *
      (cost (P.prod uniforms) Φ (last (copy F) n) + cost (P.prod uniforms) Φ (last (copy F) n)) := by
  let f := Prod.fst ∘ ψ
  let g := Prod.snd ∘ ψ
  have hf : MeasurePreserving f volume volume := measurePreserving_fst.comp hψ
  have hg' : MeasurePreserving g volume volume := measurePreserving_snd.comp hψ
  have mc (i) : Measurable (copy F i) := (draw_meas (h i)).mono ((enlarged ℱ).le _) le_rfl
  have hl := last_meas mc n
  have he (z : (Ω × Seeds) × Seeds) :
      path (copy (newDifference ψ F)) n z =
      path (copy F) n (projectSeed f z) - path (copy F) n (projectSeed g z) := by
    unfold path
    rw [← Finset.sum_sub_distrib]
    rfl
  have hs := split_cost ((P.prod uniforms).prod uniforms) hc hm hg
    (hl.comp (project_law P hf).measurable) (hl.comp (project_law P hg').measurable)
    (Z := last (copy (newDifference ψ F)) n) (fun _ => abs_nonneg _) (fun z => by
      rw [last,he]
      exact abs_sub _ _)
  rwa [pull_cost (project_law P hf) hl hc,pull_cost (project_law P hg') hl hc] at hs

variable (hd : ∀ i, Measurable[ℱ (i+1)] (D i))
include hd

lemma original_split (hc : Measurable Φ) (hm : MonotoneOn Φ (Ici 0))
    (hg : ∀ u, 0 ≤ u → Φ (2*u) ≤ (2:ℝ)^q * Φ u) (n : ℕ) :
    cost P Φ (last D n) ≤ ENNReal.ofReal ((2:ℝ)^q) *
      (cost (P.prod uniforms) Φ (peak (difference D F) n) +
        cost (P.prod uniforms) Φ (last (copy F) n)) := by
  have mc (i) : Measurable (copy F i) := (draw_meas (h i)).mono ((enlarged ℱ).le _) le_rfl
  have md (i) := (hd i).mono (ℱ.le _) le_rfl
  have mg (i) : Measurable (difference D F i) := (md i).comp measurable_fst |>.sub (mc i)
  rw [← pull_cost (measurePreserving_fst (μ := P) (ν := uniforms)) (last_meas md n) hc]
  refine split_cost _ hc hm hg (peak_meas mg n) (last_meas mc n) (fun _ => abs_nonneg _) ?_
  intro z
  have he : path D n z.1 = path (difference D F) n z + path (copy F) n z := by
    have eq : path (difference D F) n z = path D n z.1 - path (copy F) n z := by
      unfold path
      rw [← Finset.sum_sub_distrib]
      rfl
    rw [eq,sub_add_cancel]
  change |path D n z.1| ≤ _
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (below_peak le_rfl _ _) le_rfl)

end SomeBounds.Decoupling.Travel
end
