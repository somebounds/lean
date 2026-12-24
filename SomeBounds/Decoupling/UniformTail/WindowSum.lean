import SomeBounds.Decoupling.UniformTail.WindowBase

/-!
# A bound with a factor from the unused observations

Write the union with the empty choice as a separate product event.
The other choices have strictly larger sample sizes for nonempty blocks.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.StrictWindow
open Rectangular

variable {m : ℕ} {S E H : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    {D : Fin m → Type*} [∀ j, Fintype (D j)] (ν : Measure S) [IsProbabilityMeasure ν]
    (h : H → (Fin m → S) → E) (t : ℝ)

variable [NormedSpace ℝ E]

theorem cover (b : ℕ) (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (x : Fin b → S) (y : (Σ j, D j) → S) (hy : y ∈ box h t D) :
    x ∈ hit h t b ∨ ∃ a ∈ rest m, combine b D (x,y) ∈ onSet h t (chosen D b a) := by
  let X := combine b D (x,y)
  let e := fun (j : Fin m) (_ : D j) => true
  have he (l : H) :
      rectangle (tag b D) (extend b e) (entries (h l) X) = unsigned D (h l) y := by
    rw [← product_eq]
    change productSum e (h l) y = unsigned D (h l) y
    simp [productSum,e,weight,sign,unsigned]
  have hr : ENNReal.ofReal (2^m * t / m.factorial) ≤
      ⨆ l, ENNReal.ofReal ‖rectangle (tag b D) (extend b e) (entries (h l) X)‖ := by
    simp only [he]
    exact hy
  obtain ⟨a,ha⟩ := class_witness (tag b D) (extend b e) (fun l => entries (h l) X)
    (fun l i p => hs l (X ∘ i) p) hr
  by_cases hz : a = fun _ => false
  · subst a
    left
    have ht' : X ∈ onSet h t (chosen D b (fun _ => false)) := ha
    simp only [onSet,Set.mem_ofPred_eq,empty_eq] at ht'
    exact ht'
  right
  exact ⟨a,mem_erase.mpr ⟨hz,mem_univ _⟩,ha⟩

lemma product_bound {U V J : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ρ : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (A : Set U) (B : Set V) (s : Finset J) (F : J → Set (U × V))
    (q : J → ℝ) (hf : ∀ i ∈ s, (μ.prod ρ).real (F i) ≤ q i)
    (hc : ∀ u v, v ∈ B → u ∈ A ∨ ∃ i ∈ s, (u,v) ∈ F i) :
    (1 - μ.real A) * ρ.real B ≤ ∑ i ∈ s, q i := by
  have hi : Set.univ ×ˢ B ⊆ (A ×ˢ B) ∪ (⋃ i ∈ s, F i) := by
    rintro ⟨u,v⟩ ⟨_,hv⟩
    rcases hc u v hv with hu | ⟨i,hs,hF⟩
    · exact Or.inl ⟨hu,hv⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hs,hF⟩⟩)
  have ho := (measureReal_mono (μ := μ.prod ρ) hi).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl
      ((measureReal_biUnion_finset_le s F).trans (sum_le_sum hf))))
  simp only [Measure.real,Measure.prod_prod,measure_univ,one_mul,ENNReal.toReal_mul] at ho
  rw [sub_mul,one_mul,sub_le_iff_le_add',Measure.real,Measure.real]
  exact ho

theorem weighted (b : ℕ) (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x) :
    (1 - prob ν h t b) * rect ν h t D ≤
    ∑ a ∈ rest m, prob ν h t (size D b a) :=
  product_bound (law (Fin b) ν) (law (Σ j, D j) ν) (hit h t b) (box h t D) (rest m)
    (fun a => combine b D ⁻¹' onSet h t (chosen D b a)) _
    (fun a _ => other_le ν h t b a) (cover h t b hs)

end SomeBounds.Decoupling.StrictWindow
end
