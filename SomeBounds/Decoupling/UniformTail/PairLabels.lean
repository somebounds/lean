import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Pair off incompatible labels

A maximal collection of disjoint pairs gives an involution of the
labels. Its fixed points are mutually compatible.
-/
open Finset Function
open scoped Classical
noncomputable section
namespace SomeBounds.Decoupling.PairLabels
variable {L : Type*} {D : L → L → Prop}

lemma on_set (hs : ∀ i j, D i j → D j i) (hi : ∀ i, ¬ D i i) (s : Finset L) :
    ∃ f : L → L, Involutive f ∧ (∀ i, i ∉ s → f i = i) ∧
      (∀ i, f i ≠ i → D i (f i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = i → f j = j → ¬ D i j := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, ∃ j ∈ s, D i j
    · obtain ⟨a,ha,b,hb,hd⟩ := h
      have hab : a ≠ b := fun e => hi b (e ▸ hd)
      let r := (s.erase a).erase b
      have rs : r ⊂ s :=
        Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset ha)
      obtain ⟨g,hg,hout,hpair,hleft⟩ := ih r rs
      have ga : g a = a := hout _ (by simp [r])
      have gb : g b = b := hout _ (by simp [r])
      let f := fun i => if i = a then b else if i = b then a else g i
      have fa : f a = b := by simp [f]
      have fb : f b = a := by simp [f,hab.symm]
      have rest (i) (u : i ≠ a) (v : i ≠ b) : f i = g i := by simp [f,u,v]
      have inside (i) (hin : i ∈ s) (fix : f i = i) : i ∈ r ∧ g i = i := by
        have u : i ≠ a := fun e => hab (by subst i; exact fix.symm.trans fa)
        have v : i ≠ b := fun e => hab (by subst i; exact fb.symm.trans fix)
        exact ⟨mem_erase.mpr ⟨v,mem_erase.mpr ⟨u,hin⟩⟩,(rest i u v).symm.trans fix⟩
      refine ⟨f,?_,?_,?_,?_⟩
      · intro i
        by_cases u : i = a
        · rw [u,fa,fb]
        by_cases v : i = b
        · rw [v,fb,fa]
        have c : g i ≠ a := fun e => u (hg.injective (e.trans ga.symm))
        have d : g i ≠ b := fun e => v (hg.injective (e.trans gb.symm))
        rw [rest i u v,rest (g i) c d,hg i]
      · intro i hn
        have u : i ≠ a := fun e => hn (e.symm ▸ ha)
        have v : i ≠ b := fun e => hn (e.symm ▸ hb)
        exact (rest i u v).trans (hout i fun hr => hn (rs.1 hr))
      · intro i hne
        by_cases u : i = a
        · rw [u,fa]
          exact hd
        by_cases v : i = b
        · rw [v,fb]
          exact hs _ _ hd
        rw [rest i u v] at hne ⊢
        exact hpair _ hne
      intro i hi' j hj' u v
      obtain ⟨ir,gi⟩ := inside i hi' u
      obtain ⟨jr,gj⟩ := inside j hj' v
      exact hleft i ir j jr gi gj
    exact ⟨id,fun _ => rfl,fun _ _ => rfl,fun _ u => (u rfl).elim,
      fun i hi' j hj' _ _ hd => h ⟨i,hi',j,hj',hd⟩⟩

theorem pair [Fintype L] (hs : ∀ i j, D i j → D j i) (hi : ∀ i, ¬ D i i) :
    ∃ f : L → L, Involutive f ∧ (∀ i, f i ≠ i → D i (f i)) ∧
      ∀ i j, f i = i → f j = j → ¬ D i j := by
  obtain ⟨f,hf,_,hp,hr⟩ := on_set hs hi univ
  exact ⟨f,hf,hp,fun i j => hr i (mem_univ _) j (mem_univ _)⟩

end SomeBounds.Decoupling.PairLabels
end
