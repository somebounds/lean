import SomeBounds.Decoupling.StoppedGrowth.BlockIncreasing

/-!
# Split an increasing tuple at the first new label

A label below b belongs to the old sample. In an increasing tuple
meeting the new sample these labels form a unique proper prefix.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {h b n : ℕ}

def cutoff (b : ℕ) (q : Fin (n+1)) : Fin (b+n+1) := ⟨b+q.val,by omega⟩

def crosses (b : ℕ) (q : Fin (n+1)) (u : Fin h ↪ Fin (b+n)) :=
  initial u (b+q.val) ∧ ∃ i, b ≤ (u i).val

def splitAt (b : ℕ) (l : Fin h) (u : Fin h ↪ Fin (b+n)) :=
  ∀ i, (u i).val < b ↔ i < l

lemma unique_split (q : Fin (n+1)) {u : Fin h ↪ Fin (b+n)} (hu : crosses b q u) :
    ∃! l, splitAt b l u := by
  let s := univ.filter fun i => b ≤ (u i).val
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := hu.2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let l := s.min' hs
  have hl : b ≤ (u l).val := (mem_filter.mp (min'_mem s hs)).2
  have he : splitAt b l u := by
    intro i
    constructor
    · intro hi
      by_contra! hn
      exact hi.not_ge (hl.trans (hu.1.1.monotone hn))
    intro hi
    by_contra! hn
    exact hi.not_ge (min'_le s i (mem_filter.mpr ⟨mem_univ _,hn⟩))
  refine ⟨l,he,fun k hk => ?_⟩
  exact le_antisymm (le_of_not_gt fun h => lt_irrefl l ((he l).mp ((hk l).mpr h)))
    (le_of_not_gt fun h => lt_irrefl k ((hk k).mp ((he k).mpr h)))

def leftSlot (l : Fin h) (i : Fin l.val) : Fin h := ⟨i.val,by omega⟩
def rightSlot (l : Fin h) (j : Fin (h-l.val)) : Fin h := ⟨l.val+j.val,by omega⟩

def slots (l : Fin h) : Fin h ≃ Fin l.val ⊕ Fin (h-l.val) where
  toFun k := if ha : k < l then Sum.inl ⟨k.val,ha⟩ else Sum.inr ⟨k.val-l.val,by omega⟩
  invFun := Sum.elim (leftSlot l) (rightSlot l)
  left_inv k := by
    simp only
    split
    · rfl
    apply Fin.ext
    simp [rightSlot]
    omega
  right_inv z := by
    cases z with
    | inl i =>
      have hi : leftSlot l i < l := i.isLt
      simp only
      split
      · rfl
      next h => exact (h hi).elim
    | inr j =>
      have hj : ¬ rightSlot l j < l := by simp [rightSlot,Fin.lt_def]
      simp only
      split
      next h => exact (hj h).elim
      simp [rightSlot]

lemma slot_cases (l k : Fin h) :
    (∃ i, k = leftSlot l i) ∨ (∃ j, k = rightSlot l j) := by
  by_cases he : k < l
  · exact Or.inl ⟨⟨k.val,he⟩,rfl⟩
  exact Or.inr ⟨⟨k.val-l.val,by omega⟩,Fin.ext (by simp [rightSlot];omega)⟩

lemma slots_left (l : Fin h) (i : Fin l.val) : slots l (leftSlot l i) = Sum.inl i :=
  (slots l).apply_symm_apply (Sum.inl i)

lemma slots_right (l : Fin h) (j : Fin (h-l.val)) : slots l (rightSlot l j) = Sum.inr j :=
  (slots l).apply_symm_apply (Sum.inr j)

end SomeBounds.Decoupling.StoppedBlocks
end
