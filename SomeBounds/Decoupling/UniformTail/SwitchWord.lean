import SomeBounds.Decoupling.UniformTail.PairLabels
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Switch the first paired position

Any fixed choice from the paired positions works, provided it depends
only on that set. Switching preserves the set, so the switch undoes itself.
-/
noncomputable section
open Finset Function
open scoped Classical
namespace SomeBounds.Decoupling.PairLabels

variable {I L : Type*}

def movable (f : L → L) (x : I → L) := {i | f (x i) ≠ x i}

def swapOne (f : L → L) (x : I → L) : I → L :=
  if h : (movable f x).Nonempty then
    update x h.choose (f (x h.choose))
  else x

lemma unchanged (f : L → L) (hf : Involutive f) (x : I → L) (i : I) :
    movable f (update x i (f (x i))) = movable f x := by
  ext j
  change (f (update x i (f (x i)) j) ≠ update x i (f (x i)) j) ↔ _
  by_cases e : j = i
  · subst j
    rw [update_self,hf]
    exact ne_comm
  rw [update_of_ne e]
  rfl

lemma undo (f : L → L) (hf : Involutive f) : Involutive (swapOne (I := I) f) := by
  intro x
  by_cases h : (movable f x).Nonempty
  · let j := h.choose
    let y := update x j (f (x j))
    have e : movable f y = movable f x := unchanged f hf x j
    have hy : (movable f y).Nonempty := e.symm ▸ h
    have same : hy.choose = j := by
      have eq (a b : Set I) (p : a.Nonempty) (q : b.Nonempty) (hab : a = b) :
          p.choose = q.choose := by subst b; rfl
      exact eq _ _ hy h e
    have step : swapOne f x = y := by rw [swapOne,dite_eq_left h]
    rw [step,swapOne,dite_eq_left hy,same]
    change update y j (f (y j)) = x
    simp only [y,update_self,hf _,update_idem,update_eq_self]
  simp [swapOne,h]

/-- The score is at most one. It is nonpositive off the paired positions,
and its sum over the two choices in any pair is nonpositive. -/
theorem average [Fintype I] [Fintype L] {D : L → L → Prop}
    (hs : ∀ i j, D i j → D j i) (hi : ∀ i, ¬ D i i) (score : (I → L) → ℝ)
    (left : ∀ x, (∀ i j, ¬ D (x i) (x j)) → score x ≤ 0)
    (flip : ∀ x i y, D (x i) y → score x + score (update x i y) ≤ 0) :
    ∑ x, score x ≤ 0 := by
  obtain ⟨f,hf,hm,hr⟩ := pair hs hi
  let e : Equiv.Perm (I → L) := ⟨swapOne f,swapOne f,undo f hf,undo f hf⟩
  have step (x : I → L) : score x + score (e x) ≤ 0 := by
    change score x + score (swapOne f x) ≤ 0
    by_cases h : (movable f x).Nonempty
    · rw [swapOne,dite_eq_left h]
      exact flip x h.choose _ (hm _ h.choose_spec)
    have fixed (i : I) : f (x i) = x i := Classical.byContradiction fun hn => h ⟨i,hn⟩
    rw [swapOne,dite_eq_right h]
    linarith [left x (fun i j => hr _ _ (fixed i) (fixed j))]
  have H := Finset.sum_nonpos (s := univ) (fun i _ => step i)
  rw [Finset.sum_add_distrib,Equiv.sum_comp e score] at H
  linarith

end SomeBounds.Decoupling.PairLabels
end
