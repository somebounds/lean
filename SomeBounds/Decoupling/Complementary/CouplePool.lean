import SomeBounds.Decoupling.Complementary.CoupleLaw

/-!
# Place two disjoint lists of ordinary observations in the same sample
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Complementary
open Rectangular StrictWindow Packing BinomialTest

variable {c d l b r m : ℕ} {W : Type*}

def widen (r : ℕ) (e : Fin c ↪ Fin l) : Pool W c r ↪ Pool W l r where
  toFun := Sum.map e id
  inj' := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (e.injective (Sum.inl.inj he))
    · cases he
    · cases he
    · exact congrArg Sum.inr (Sum.inr.inj he)

def labels (r : ℕ) (e : Fin c ↪ Fin l) (V : Finset W) :=
  (positions V c r).map (widen r e)

lemma labels_size (r : ℕ) (e : Fin c ↪ Fin l) (V : Finset W) :
    (labels r e V).card = c + r*V.card := by rw [labels,card_map,positions_card]

lemma separate (r : ℕ) {U V : Finset W} (hu : Disjoint U V)
    {e : Fin c ↪ Fin l} {f : Fin d ↪ Fin l} (hd : ∀ i j, e i ≠ f j) :
    Disjoint (labels r e U) (labels r f V) := by
  apply disjoint_left.mpr
  intro x ha hb
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨j,hj,he⟩ := mem_map.mp hb
  rcases i with i|⟨s,w⟩ <;> rcases j with j|⟨t,v⟩
  · exact hd i j (Sum.inl.inj he.symm)
  · cases he
  · cases he
  have hh : v = w := (Prod.mk.inj (Sum.inr.inj he)).2
  subst v
  exact disjoint_left.mp hu ((row_in U c s w).mp hi) ((row_in V d t w).mp hj)

lemma split_extra (c d : ℕ) :
    ∃ (e : Fin c ↪ Fin (c+d)) (f : Fin d ↪ Fin (c+d)), ∀ i j, e i ≠ f j := by
  let g : Fin c ⊕ Fin d ≃ Fin (c+d) := finSumFinEquiv
  refine ⟨⟨fun i => g (.inl i),fun _ _ h => Sum.inl.inj (g.injective h)⟩,
    ⟨fun j => g (.inr j),fun _ _ h => Sum.inr.inj (g.injective h)⟩,?_⟩
  intro i j he
  have ht : (Sum.inl i : Fin c ⊕ Fin d) = .inr j := g.injective he
  cases ht

variable {D : Fin m → Type*} [∀ j, Fintype (D j)] {S H : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → ℝ) (t : ℝ)

lemma pooled (a : Fin m → Bool) (i : Fin r) (e : Fin c ↪ Fin l)
    (hc : c + r*(used D a).card = b + (used D a).card)
    {G : Set ((Σ j, D j) → S)} (hg : box h t D ⊆ G) :
    joint ν h t D b a ≤ (law (Pool (Σ j, D j) l r) ν).real
      ({x | x ∘ row l i ∈ G} ∩ cover ν h t (labels r e (used D a))) := by
  refine (cylinder ν ((place (used D a) c i hc).trans (widen r e))
    (bothEvents h t D b a)).trans (measureReal_mono ?_)
  intro x hx
  have hu := included h t (D := D) (b := b) a c i hc (x ∘ widen r e) hx
  exact ⟨hg hu.1,covered ν h t _ ((reindexed h t _ (widen r e) x).mp hu.2)⟩

end SomeBounds.Decoupling.Complementary
end
