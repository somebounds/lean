import SomeBounds.Decoupling.StoppedGrowth.BlockLabels

/-!
# Pair old and fresh labels

For a fixed split, concatenation identifies the allowed global tuples
with a product of increasing tuples in the two samples.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {h b n : ℕ}

def concatIndex (l : Fin h) (i : Fin l.val ↪ Fin b) (j : Fin (h-l.val) ↪ Fin n)
    (k : Fin h) : Fin (b+n) := Sum.elim
  (fun a => ⟨(i a).val,by omega⟩) (fun a => ⟨b+(j a).val,by omega⟩) (slots l k)

def pairIndex (l : Fin h) (i : Fin l.val ↪ Fin b) (j : Fin (h-l.val) ↪ Fin n) :
    Fin h ↪ Fin (b+n) where
  toFun := concatIndex l i j
  inj' := by
    intro u v he
    apply (slots l).injective
    unfold concatIndex at he
    cases ha : slots l u <;> cases hb : slots l v <;>
      simp only [ha,hb,Sum.elim_inl,Sum.elim_inr,Fin.mk.injEq] at he
    · exact congrArg _ (i.injective (Fin.ext he))
    · omega
    · omega
    exact congrArg _ (j.injective (Fin.ext (by omega)))

variable (l : Fin h) (i : Fin l.val ↪ Fin b) (j : Fin (h-l.val) ↪ Fin n)

lemma old_val (a : Fin l.val) :
    (pairIndex l i j (leftSlot l a)).val = (i a).val := by
  change (concatIndex l i j _).val = _
  simp [concatIndex,slots_left]

lemma new_val (a : Fin (h-l.val)) :
    (pairIndex l i j (rightSlot l a)).val = b+(j a).val := by
  change (concatIndex l i j _).val = _
  simp [concatIndex,slots_right]

lemma pair_split : splitAt b l (pairIndex l i j) := by
  intro k
  rcases slot_cases l k with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [old_val]
    exact iff_of_true (i a).isLt a.isLt
  rw [new_val]
  simp [Fin.lt_def,rightSlot]

lemma pair_mono (hi : StrictMono i) (hj : StrictMono j) :
    StrictMono (pairIndex l i j) := by
  intro s t hst
  rcases slot_cases l s with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases slot_cases l t with ⟨c,rfl⟩|⟨c,rfl⟩ <;>
    simp only [Fin.lt_def,old_val,new_val] <;>
    simp only [Fin.lt_def,leftSlot,rightSlot] at hst
  · exact hi hst
  · omega
  · omega
  have he := hj (show a < c by omega)
  omega

lemma pair_cross (q : Fin (n+1)) (hi : StrictMono i) (hj : initial j q) :
    crosses b q (pairIndex l i j) := by
  refine ⟨⟨pair_mono l i j hi hj.1,?_⟩,?_⟩
  · intro s
    rcases slot_cases l s with ⟨a,rfl⟩|⟨a,rfl⟩
    · rw [old_val]
      omega
    rw [new_val]
    have ht := hj.2 a
    omega
  let a : Fin (h-l.val) := ⟨0,by omega⟩
  exact ⟨rightSlot l a,by rw [new_val]; omega⟩

lemma pair_inj {i' : Fin l.val ↪ Fin b} {j' : Fin (h-l.val) ↪ Fin n}
    (he : pairIndex l i j = pairIndex l i' j') : i = i' ∧ j = j' := by
  constructor
  · apply Function.Embedding.ext
    intro a
    apply Fin.ext
    rw [← old_val l i j,← old_val l i' j',he]
  apply Function.Embedding.ext
  intro a
  apply Fin.ext
  exact Nat.add_left_cancel (show b + (j a).val = b + (j' a).val by
    rw [← new_val l i j a,← new_val l i' j' a,he])

end SomeBounds.Decoupling.StoppedBlocks
end
