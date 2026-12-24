import SomeBounds.Decoupling.CopyVariance

/-! A fresh transition from each visited state of a Markov chain. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval Filter
open scoped ProbabilityTheory Topology

namespace SomeBounds.Decoupling.Tangent
variable {Ω E : Type*} {m : MeasurableSpace Ω} [mE : MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
  {X : ℕ → Ω → E} {K : Kernel E E} {π : Measure E}

/-- Conditional transition probabilities given the history of the chain. -/
structure Chain (P : Measure Ω) (ℱ : Filtration ℕ m) (X : ℕ → Ω → E) (K : Kernel E E) :
    Prop where
  adapted : ∀ i, Measurable[ℱ i] (X i)
  law : ∀ i {s : Set E}, MeasurableSet s →
    ∀ A : Set Ω, MeasurableSet[ℱ i] A →
      (∫⁻ ω in A, K (X i ω) s ∂P) = P (A ∩ X (i+1) ⁻¹' s)

def nextDraw (X : ℕ → Ω → E) (φ : E → I → E) (i : ℕ) (ω : Ω) := φ (X i ω)

variable (h : Chain P ℱ X K)
include h

omit [IsProbabilityMeasure P] in
theorem transition {φ : E → I → E} (hφ : Measurable (uncurry φ))
    (hk : ∀ x, volume.map (φ x) = K x) (i : ℕ) :
    Draw P (ℱ i) (X (i+1)) (nextDraw X φ i) := by
  refine ⟨hφ.comp (((h.adapted i).comp measurable_fst).prodMk measurable_snd),?_⟩
  intro s A hs hA
  have he (ω : Ω) : volume (nextDraw X φ i ω ⁻¹' s) = K (X i ω) s := by
    rw [← hk,Measure.map_apply hφ.of_uncurry_left hs]
    rfl
  simp_rw [he]
  exact h.law i hs A hA

/-- The factor two holds for any realization of the transition by a uniform draw. -/
theorem markov_variance {φ : E → I → E} (hφ : Measurable (uncurry φ))
    (hk : ∀ x, volume.map (φ x) = K x)
    (hπ : ∀ i, P.map (X i) = π) {f : E → ℝ} (hf : Measurable f)
    (h2 : MemLp f 2 π) (n : ℕ) :
    Var[∑ i : Fin n, f ∘ X (i.val+1); P] ≤
      2 * Var[∑ i : Fin n, f ∘ copy (nextDraw X φ) i.val; P.prod uniforms] := by
  have hf2 (i : ℕ) : MemLp (f ∘ X (i+1)) 2 P := by
    have hx : MemLp f 2 (P.map (X (i+1))) := by rw [hπ]; exact h2
    exact hx.comp_of_map (((h.adapted _).mono (ℱ.le _) le_rfl).aemeasurable)
  exact observable (d := fun i => X (i+1)) (transition h hφ hk)
    (fun i => h.adapted (i+1)) hf hf2 n

/-- One realization works for all sample sizes and all square-integrable observables. -/
theorem markov [StandardBorelSpace E] [Nonempty E] [IsMarkovKernel K]
    (hπ : ∀ i, P.map (X i) = π) :
    ∃ φ : E → I → E, Measurable (uncurry φ) ∧ (∀ x, volume.map (φ x) = K x) ∧
      ∀ f : E → ℝ, Measurable f → MemLp f 2 π → ∀ n : ℕ,
        Var[∑ i : Fin n, f ∘ X (i.val+1); P] ≤
          2 * Var[∑ i : Fin n, f ∘ copy (nextDraw X φ) i.val; P.prod uniforms] := by
  obtain ⟨φ,hφ,hk⟩ := K.exists_measurable_map_eq_unitInterval
  exact ⟨φ,hφ,hk,fun _ hf h2 n => markov_variance h hφ hk hπ hf h2 n⟩

theorem variance_limit {φ : E → I → E} (hφ : Measurable (uncurry φ))
    (hk : ∀ x, volume.map (φ x) = K x)
    (hπ : ∀ i, P.map (X i) = π) {f : E → ℝ} (hf : Measurable f) (h2 : MemLp f 2 π)
    {a b : ℝ}
    (ha : Tendsto (fun n : ℕ => Var[∑ i : Fin n, f ∘ X (i.val+1); P] / n) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ =>
      Var[∑ i : Fin n, f ∘ copy (nextDraw X φ) i.val; P.prod uniforms] / n) atTop (𝓝 b)) :
    a ≤ 2 * b := by
  refine le_of_tendsto_of_tendsto ha (hb.const_mul 2) (Eventually.of_forall fun n => ?_)
  simp only [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (markov_variance h hφ hk hπ hf h2 n) (Nat.cast_nonneg n)

end SomeBounds.Decoupling.Tangent
end
