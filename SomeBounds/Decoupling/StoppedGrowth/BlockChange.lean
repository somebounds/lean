import SomeBounds.Decoupling.StoppedGrowth.BlockPartition
import SomeBounds.Decoupling.StoppedGrowth.BlockOld

/-!
# Decompose the change at every cutoff

For each possible number of old indices, first sum over the old sample,
leaving the fresh and free slots open. Then sum over the fresh sample.
Each increasing tuple occurs in exactly one of these sums.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {h b n : ℕ} {E H : Type*}

def pool (x : Fin b → E) (y : Fin n → E) (k : Fin (b+n)) :=
  if hk : k.val < b then x ⟨k.val,hk⟩ else y ⟨k.val-b,by omega⟩

def groupSlots (l : Fin h) (H : Type*) :
    Fin h ⊕ H ≃ Fin l.val ⊕ Fin (h-l.val) ⊕ H :=
  (Equiv.sumCongr (slots l) (Equiv.refl H)).trans (Equiv.sumAssoc _ _ _)

def piece (g : (Fin h ⊕ H → E) → ℝ) (l : Fin h) (q : Fin (n+1))
    (x : Fin b → E) (y : Fin n → E) :=
  advance (advance (relabel (groupSlots l H) g) (Fin.last b) x) q y

lemma pool_left (x : Fin b → E) (y : Fin n → E) (k : Fin (b+n)) (t : Fin b)
    (ht : k.val = t.val) : pool x y k = x t := by
  unfold pool
  split
  · exact congrArg x (Fin.ext ht)
  omega

lemma pool_right (x : Fin b → E) (y : Fin n → E) (k : Fin (b+n)) (t : Fin n)
    (ht : k.val = b+t.val) : pool x y k = y t := by
  unfold pool
  split
  · omega
  exact congrArg y (Fin.ext (by simp;omega))

lemma piece_eval (g : (Fin h ⊕ H → E) → ℝ) (l : Fin h)
    (i : Fin l.val ↪ Fin b) (j : Fin (h-l.val) ↪ Fin n)
    (x : Fin b → E) (y : Fin n → E) (z : H → E) :
    g (Sum.elim (pool x y ∘ pairIndex l i j) z) =
    relabel (groupSlots l H) g (Sum.elim (x ∘ i) (Sum.elim (y ∘ j) z)) := by
  unfold relabel
  apply congrArg g
  funext t
  cases t with
  | inr _ => rfl
  | inl k =>
    change pool x y (pairIndex l i j k) =
      Sum.elim (x ∘ i) (Sum.elim (y ∘ j) z)
        ((Equiv.sumAssoc _ _ _) (Sum.inl (slots l k)))
    rcases slot_cases l k with ⟨a,rfl⟩|⟨a,rfl⟩
    · rw [slots_left]
      exact pool_left x y _ (i a) (old_val l i j a)
    rw [slots_right]
    exact pool_right x y _ (j a) (new_val l i j a)

lemma advance_sum (g : (Fin h ⊕ H → E) → ℝ) (q : Fin (n+1)) (x : Fin n → E) (z : H → E) :
    advance g q x z =
      ∑ i ∈ univ.filter (fun i : Fin h ↪ Fin n => initial i q.val), g (Sum.elim (x ∘ i) z) := by
  rw [sum_filter]
  rfl

lemma piece_layer (g : (Fin h ⊕ H → E) → ℝ) (l : Fin h) (q : Fin (n+1))
    (x : Fin b → E) (y : Fin n → E) (z : H → E) :
    (∑ u ∈ layer b l q, g (Sum.elim (pool x y ∘ u) z)) = piece g l q x y z := by
  have he (i : Fin l.val ↪ Fin b) : initial i (Fin.last b).val ↔ StrictMono i :=
    ⟨fun h => h.1,fun h => ⟨h,fun j => (i j).isLt⟩⟩
  rw [sum_layer,piece,advance_sum,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [advance_sum]
  simp only [he]
  exact sum_congr rfl fun i _ => piece_eval g l i j x y z

lemma change_slots (g : (Fin h ⊕ H → E) → ℝ) (q : Fin (n+1))
    (x : Fin b → E) (y : Fin n → E) :
    advance g (cutoff b q) (pool x y) - advance g (cutoff b (0 : Fin (n+1))) (pool x y) =
      row univ (fun l => piece g l q x y) := by
  funext z
  let F := fun u : Fin h ↪ Fin (b+n) => g (Sum.elim (pool x y ∘ u) z)
  rw [Pi.sub_apply,row]
  refine Eq.trans ?_ ((sum_layers b q F).trans (sum_congr rfl fun l _ => piece_layer g l q x y z))
  rw [advance_sum,advance_sum,sum_filter,sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  change (if initial u (b+q.val) then F u else 0) - (if initial u b then F u else 0) =
    if crosses b q u then F u else 0
  by_cases hi : initial u b
  · have hj : initial u (b+q.val) := ⟨hi.1,fun i => (hi.2 i).trans (Nat.le_add_right _ _)⟩
    have hx : ¬ crosses b q u := by
      rintro ⟨_,i,he⟩
      have hh := hi.2 i
      omega
    simp [hi,hj,hx]
  have he : crosses b q u ↔ initial u (b+q.val) := by
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    by_contra! hn
    exact hi ⟨h.1,fun i => hn i⟩
  simp [hi,he]

end SomeBounds.Decoupling.StoppedBlocks
end
