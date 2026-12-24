import SomeBounds.Decoupling.UniformTail.PLabels

/-!
# The same ordinary sum for each placement of the distinguished rectangle
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Packing
open Rectangular StrictWindow


variable {m : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
  {b r : ℕ} {S E H I J : Type*} [NormedAddCommGroup E]
  (h : H → (Fin m → S) → E) (t : ℝ)

def used (D : Fin m → Type*) [∀ j, Fintype (D j)] (a : Fin m → Bool) :=
  (univ : Finset (Σ j, D j)).filter (fun w => a w.1 = true)

lemma choice (a : Fin m → Bool) :
    chosen D b a = (univ : Finset (Fin b)).disjSum (used D a) := by
  ext j
  rw [chosen,block,mem_filter]
  cases j with
  | inl i => simp [tag]
  | inr w =>
    rw [used,inr_mem_disjSum,mem_filter]
    simp [tag,Rectangular.extend]

lemma size_eq (a : Fin m → Bool) : size D b a = b + (used D a).card := by
  have he : (chosen D b a).card = size D b a := selected_size b a
  rw [← he,choice,card_disjSum,card_univ,Fintype.card_fin]

variable [Fintype I] [Fintype J]

lemma reindexed (A : Finset I) (u : I ↪ J) (x : J → S) :
    x ∘ u ∈ onSet h t A ↔ x ∈ onSet h t (A.map u) := by
  let v : Fin A.card ↪ I := A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  have hv (i) : v i ∈ A := (A.equivFin.symm i).property
  have he (l) (hl : l ∈ A) : ∃ i, v i = l := by
    obtain ⟨i,hi⟩ := A.equivFin.symm.surjective ⟨l,hl⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have hu (i) : (v.trans u) i ∈ A.map u := mem_map.mpr ⟨_,hv i,rfl⟩
  have hf (l) (hl : l ∈ A.map u) : ∃ i, (v.trans u) i = l := by
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hl
    obtain ⟨i,rfl⟩ := he k hk
    exact ⟨i,rfl⟩
  simp only [onSet,Set.mem_ofPred_eq,rewrite_on A _ v hv he,rewrite_on (A.map u) _ (v.trans u) hu hf]
  rfl

def bothEvents (D : Fin m → Type*) [∀ j, Fintype (D j)] (b : ℕ) (a : Fin m → Bool) : Set (Labels b D → S) :=
  {x | x ∘ Sum.inr ∈ box h t D} ∩ onSet h t (chosen D b a)

lemma included (a : Fin m → Bool) (c : ℕ) (i : Fin r)
    (hc : c + r * (used D a).card = b + (used D a).card)
    (x : Pool (Σ j, D j) c r → S) (hx : x ∘ place (used D a) c i hc ∈ bothEvents h t D b a) :
    x ∘ row c i ∈ box h t D ∧ x ∈ onSet h t (positions (used D a) c r) := by
  refine ⟨hx.1,?_⟩
  have hu := hx.2
  rw [reindexed,choice,covers] at hu
  exact hu

end SomeBounds.Decoupling.Packing
end
