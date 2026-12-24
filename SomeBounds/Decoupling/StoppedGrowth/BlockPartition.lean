import SomeBounds.Decoupling.StoppedGrowth.BlockPairs

/-!
# Sum first over the number of old labels

Partition the increasing tuples that use a fresh label. For each
possible split position the old and new labels range independently.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {h b n : ℕ}

lemma pair_onto (l : Fin h) (q : Fin (n+1)) {u : Fin h ↪ Fin (b+n)}
    (hu : crosses b q u) (hs : splitAt b l u) :
    ∃ i : Fin l.val ↪ Fin b, ∃ j : Fin (h-l.val) ↪ Fin n,
      StrictMono i ∧ initial j q.val ∧ pairIndex l i j = u := by
  have hl (a : Fin l.val) : (u (leftSlot l a)).val < b :=
    (hs _).mpr a.isLt
  have hr (a : Fin (h-l.val)) : b ≤ (u (rightSlot l a)).val :=
    le_of_not_gt fun ht => (show ¬ rightSlot l a < l by simp [rightSlot,Fin.lt_def]) ((hs _).mp ht)
  let i := fun a => (⟨(u (leftSlot l a)).val,hl a⟩ : Fin b)
  let j := fun a => (⟨(u (rightSlot l a)).val-b,by have := hr a; omega⟩ : Fin n)
  have hi : StrictMono i := fun a c hab => hu.1.1 (show leftSlot l a < leftSlot l c from hab)
  have hj : StrictMono j := by
    intro a c hac
    have he := hu.1.1 (show rightSlot l a < rightSlot l c by simp only [rightSlot,Fin.lt_def];omega)
    have hl' := hr a
    simp only [j,Fin.lt_def]
    omega
  let I : Fin l.val ↪ Fin b := ⟨i,hi.injective⟩
  let J : Fin (h-l.val) ↪ Fin n := ⟨j,hj.injective⟩
  refine ⟨I,J,hi,⟨hj,fun a => ?_⟩,?_⟩
  · have ht := hu.1.2 (rightSlot l a)
    have hh := hr a
    change (u (rightSlot l a)).val-b+1 ≤ q.val
    omega
  apply Function.Embedding.ext
  intro k
  apply Fin.ext
  rcases slot_cases l k with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [old_val]; rfl
  rw [new_val]
  exact Nat.add_sub_of_le (hr a)

def layer (b : ℕ) (l : Fin h) (q : Fin (n+1)) :=
  (univ.filter (fun u : Fin h ↪ Fin (b+n) => crosses b q u)).filter (splitAt b l)

lemma sum_layer (b : ℕ) (l : Fin h) (q : Fin (n+1)) (F : (Fin h ↪ Fin (b+n)) → ℝ) :
    (∑ u ∈ layer b l q, F u) =
      ∑ i ∈ univ.filter (fun i : Fin l.val ↪ Fin b => StrictMono i),
      ∑ j ∈ univ.filter (fun j : Fin (h-l.val) ↪ Fin n => initial j q.val), F (pairIndex l i j) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun ij _ => pairIndex l ij.1 ij.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ij h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,pair_cross l _ _ q
      (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩,pair_split _ _ _⟩
  · intro a _ c _ he
    obtain ⟨h₁,h₂⟩ := pair_inj l _ _ he
    exact Prod.ext h₁ h₂
  intro u hu
  obtain ⟨hc,hs⟩ := mem_filter.mp hu
  obtain ⟨i,j,hi,hj,he⟩ := pair_onto l q (mem_filter.mp hc).2 hs
  exact ⟨(i,j),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,
    mem_filter.mpr ⟨mem_univ _,hj⟩⟩,he⟩

lemma sum_layers (b : ℕ) (q : Fin (n+1)) (F : (Fin h ↪ Fin (b+n)) → ℝ) :
    (∑ u ∈ univ.filter (crosses b q), F u) = ∑ l : Fin h, ∑ u ∈ layer b l q, F u := by
  unfold layer
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  by_cases hu : crosses b q u
  · obtain ⟨l,hl,he⟩ := unique_split q hu
    rw [sum_eq_single_of_mem l (mem_univ l)]
    · simp [hl,hu]
    intro k _ hk
    have hn : ¬ splitAt b k u := fun h => hk (he _ h)
    simp [hn]
  simp [hu]

end SomeBounds.Decoupling.StoppedBlocks
end
