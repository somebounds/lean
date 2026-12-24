import SomeBounds.Decoupling.CopyMean
import SomeBounds.Decoupling.TangentVariance

/-! The constructed sequence meets the hypotheses of the sharp factor-two inequality. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval
open scoped ProbabilityTheory

namespace SomeBounds.Decoupling.Tangent
variable {Ω E : Type*} {m : MeasurableSpace Ω} [mE : MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
  {d : ℕ → Ω → E} {F : ℕ → Ω → I → E}

omit [IsProbabilityMeasure P] in
lemma original_dist {X : Ω → ℝ} (hX : Measurable X) :
    IdentDistrib X (X ∘ Prod.fst) P (P.prod uniforms) := by
  refine ⟨hX.aemeasurable,(hX.comp measurable_fst).aemeasurable,?_⟩
  rw [← Measure.map_map hX measurable_fst,marginal]

lemma copy_dist (h : ∀ i, Draw P (ℱ i) (d i) (F i))
    (hd : ∀ i, Measurable[ℱ (i+1)] (d i)) (i : ℕ) :
    IdentDistrib (original d i) (copy F i) (P.prod uniforms) (P.prod uniforms) := by
  have m1 := (original_meas hd i).mono ((enlarged ℱ).le _) le_rfl
  have m2 := copy_meas h i
  refine ⟨m1.aemeasurable,m2.aemeasurable,?_⟩
  ext s hs
  rw [Measure.map_apply m1 hs,Measure.map_apply m2 hs]
  simpa only [univ_inter] using
    (original_law h hd i hs MeasurableSet.univ).symm.trans (copy_law h i hs MeasurableSet.univ)

omit [IsProbabilityMeasure P] in
lemma Draw.comp {i : ℕ} (h : Draw P (ℱ i) (d i) (F i)) {f : E → ℝ}
    (hf : Measurable f) :
    Draw P (ℱ i) (f ∘ d i) (fun ω => f ∘ F i ω) :=
  ⟨hf.comp h.meas,fun hs ht => h.law (hf hs) ht⟩

section Real
variable {X : ℕ → Ω → ℝ} {R : ℕ → Ω → I → ℝ}
  (h : ∀ i, Draw P (ℱ i) (X i) (R i))
  (hm : ∀ i, Measurable[ℱ (i+1)] (X i))
  (h2 : ∀ i, MemLp (X i) 2 P)
include h hm h2

theorem satisfies (n : ℕ) :
    TangentVariance.Hypotheses (P.prod uniforms) (enlarged ℱ) (given m)
      (fun i : Fin n => original X i.val) (fun i : Fin n => copy R i.val) := by
  have hX (i : ℕ) : MemLp (original X i) 2 (P.prod uniforms) :=
    (original_dist ((hm i).mono (ℱ.le _) le_rfl)).memLp_snd (h2 i)
  exact ⟨given_le,fun i => hX i.val,
    fun i => (copy_dist h hm i.val).memLp_snd (hX i.val),
    fun i => original_meas hm i.val, fun i => draw_meas (h i.val),
    fun i _ hf hi hj => test_law h hm i.val hf hi hj,
    fun i j hij _ _ hf hg hi hj => factor h i.val j.val (fun e => hij (Fin.ext e)) hf hg hi hj⟩

theorem variance (n : ℕ) :
    Var[∑ i : Fin n, X i.val; P] ≤
      2 * Var[∑ i : Fin n, copy R i.val; P.prod uniforms] := by
  have hsum : Measurable (∑ i : Fin n, X i.val) := by
    rw [show (∑ i : Fin n, X i.val) = fun ω => ∑ i : Fin n, X i.val ω by ext; simp]
    exact Finset.measurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ => (hm i.val).mono (ℱ.le _) le_rfl
  have he : (∑ i : Fin n, X i.val) ∘ (Prod.fst : Ω × Seeds → Ω) =
      ∑ i : Fin n, original X i.val := by ext; simp [original]
  rw [(original_dist (P := P) hsum).variance_eq,he]
  exact TangentVariance.variance_le (satisfies h hm h2 n)
end Real

theorem observable (h : ∀ i, Draw P (ℱ i) (d i) (F i))
    (hd : ∀ i, Measurable[ℱ (i+1)] (d i)) {f : E → ℝ}
    (hf : Measurable f) (h2 : ∀ i, MemLp (f ∘ d i) 2 P) (n : ℕ) :
    Var[∑ i : Fin n, f ∘ d i.val; P] ≤
      2 * Var[∑ i : Fin n, f ∘ copy F i.val; P.prod uniforms] :=
  variance (fun i => (h i).comp hf) (fun i => hf.comp (hd i)) h2 n

end SomeBounds.Decoupling.Tangent
end
