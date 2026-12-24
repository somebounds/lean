import SomeBounds.Decoupling.Rectangular

/-!
# A rectangle with one long block

A label from the long block occupies slot zero. The other slots each
have a single available label. In the alternating sum, every selection
omitting the long block has fewer labels than the order.
-/
noncomputable section
open Function Finset
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.Singletons
open Rectangular

variable {s k : ℕ} {S : Type*}

def color : Fin k ⊕ Fin s → Option (Fin (s+1))
  | .inl _ => some 0
  | .inr j => some j.succ

def choose (i : Fin k) : Fin (s+1) ↪ (Fin k ⊕ Fin s) where
  toFun := Fin.cons (.inl i) (fun j => .inr j)
  inj' := by
    intro a b h
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp_all

lemma chosen (i : Fin k) (a : Fin (s+1)) : color (choose i a) = some a := by
  cases a using Fin.cases <;> rfl

lemma unique (p : Fin (s+1) ↪ Fin k ⊕ Fin s)
    (hp : ∀ j, color (p j) = some j) : ∃ i : Fin k, choose i = p := by
  have h := hp 0
  cases he : p 0 with
  | inr j => simp [he,color] at h
  | inl i =>
    refine ⟨i,Function.Embedding.ext fun j => ?_⟩
    cases j using Fin.cases with
    | zero => exact he.symm
    | succ j =>
      have hj := hp j.succ
      cases u : p j.succ with
      | inl _ => simp [u,color] at hj; exact (Fin.succ_ne_zero j hj.symm).elim
      | inr l =>
        have hl : l = j := Fin.succ_injective _ (Option.some.inj (by rw [← hj,u];rfl))
        subst l; rfl

lemma rectangle_eq (h : (Fin (s+1) → S) → ℝ) (x : Fin k ⊕ Fin s → S) :
    rectangle color (fun _ => true) (entries h x) =
      ∑ i : Fin k, h (Fin.cons (x (.inl i)) (fun j => x (.inr j))) := by
  unfold rectangle
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => choose i)
    (fun i _ => mem_filter.mpr ⟨mem_univ _,chosen i⟩) ?_ ?_ ?_
  · intro i _ j _ he
    have := congrArg (fun p : Fin (s+1) ↪ Fin k ⊕ Fin s => p 0) he
    exact Sum.inl.inj this
  · intro p hp
    obtain ⟨i,hi⟩ := unique p (mem_filter.mp hp).2
    exact ⟨i,mem_univ _,hi⟩
  intro i _
  have e : x ∘ (choose i : Fin (s+1) ↪ _) =
      Fin.cons (x (.inl i)) (fun j => x (.inr j)) := by
    funext a
    cases a using Fin.cases <;> rfl
  simp [entries,e,weight,sign]

def active (k : ℕ) (a : Fin s → Bool) : Finset (Fin k ⊕ Fin s) :=
  block color (fun _ => true) (Fin.cons true a)

lemma active_size (k : ℕ) (a : Fin s → Bool) :
    k ≤ (active k a).card ∧ (active k a).card ≤ k + s := by
  let f : Fin k ↪ Fin k ⊕ Fin s := ⟨Sum.inl,Sum.inl_injective⟩
  have hs : univ.map f ⊆ active k a := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    simp [active,block,f,color]
  exact ⟨by simpa using card_le_card hs,by simpa using card_le_univ (active k a)⟩

lemma vanish (a : Fin s → Bool) (f : (Fin (s+1) ↪ Fin k ⊕ Fin s) → ℝ) :
    ordinary (block color (fun _ => true) (Fin.cons false a)) f = 0 := by
  apply sum_eq_zero
  intro p _
  apply ite_eq_right
  intro hp
  obtain ⟨i,hi⟩ : ∃ i : Fin k, Sum.inl i ∈ Set.range p := by
    by_contra! hn
    have hs : univ.map p ⊆ univ.map (⟨Sum.inr,Sum.inr_injective⟩ : Fin s ↪ Fin k ⊕ Fin s) := by
      intro u hu
      obtain ⟨j,_,rfl⟩ := mem_map.mp hu
      cases he : p j with
      | inl i => exact (hn i ⟨j,he⟩).elim
      | inr l => exact mem_map.mpr ⟨l,mem_univ _,rfl⟩
    have hcard := card_le_card hs
    simp at hcard
  obtain ⟨j,hj⟩ := hi
  have hz := hp j
  rw [hj] at hz
  simp [block,color] at hz

lemma reduced (f : (Fin (s+1) ↪ Fin k ⊕ Fin s) → ℝ) (hs : Symmetric f) :
    (∑ a : Fin s → Bool, weight (Fin.cons true a) • ordinary (active k a) f) =
      ((s+1).factorial : ℝ) • rectangle color (fun _ => true) f := by
  rw [← expansion color (fun _ => true) hs,
    ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s+1) => Bool)),
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp [Fin.consEquiv_apply,vanish,active]

end SomeBounds.Decoupling.Singletons
end
