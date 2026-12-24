module

public import SomeBounds.Decoupling.OneCoordinate

/-!
# Iterating the single-row estimate

With A contained in B, first integrate the rows outside B, and
then maximize over the labels in A. Each step either deletes an
element of B or enlarges A inside B. Once A = B the corresponding
conditional maximum is one of the terms in the bound.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.Low
open Rows

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {F : Finset K → (J → I → E) → ℝ} {a : Finset K} {L q : ℝ}

def steps (m : ℕ) := m * (m+1) + m

def factor (m : ℕ) (q : ℝ) := (2 * Crossing.constant q) ^ steps m

lemma factor_one (m : ℕ) (hq : 0 ≤ q) : 1 ≤ factor m q :=
  one_le_pow₀ (by linarith [Crossing.constant_one hq])

def depth (A B : Finset J) :=
  B.card * (Fintype.card J + 1) + (Fintype.card J - A.card)

lemma smaller {A B : Finset J} {j : J} (hj : j ∈ B) (hja : j ∉ A) :
    depth ∅ (B.erase j) < depth A B ∧ depth (insert j A) B < depth A B := by
  have hb : B.card = (B.erase j).card + 1 := (card_erase_add_one hj).symm
  have ha := card_le_univ (insert j A)
  rw [card_insert_of_notMem hja] at ha
  unfold depth
  rw [card_insert_of_notMem hja,card_empty,hb,add_mul,one_mul]
  omega

lemma iterate (V : Finset J → Finset J → ℝ) (hq : 0 ≤ q)
    (step : ∀ A B j, j ∈ B → j ∉ A → V A B ≤ Crossing.constant q *
      (V ∅ (B.erase j) + V (insert j A) B))
    {M : ℝ} (hm : 0 ≤ M) (terminal : ∀ A, V A A ≤ M) (A B : Finset J) (hab : A ⊆ B) :
    V A B ≤ (2 * Crossing.constant q) ^ depth A B * M := by
  have hc := Crossing.constant_one hq
  have h2 : 1 ≤ 2 * Crossing.constant q := by linarith
  suffices hh : ∀ n : ℕ, ∀ C D : Finset J, C ⊆ D → depth C D = n →
      V C D ≤ (2 * Crossing.constant q)^n * M from hh _ _ _ hab rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C D hcd eq
    by_cases he : D ⊆ C
    · rw [Subset.antisymm hcd he]
      exact (terminal _).trans (le_mul_of_one_le_left hm (one_le_pow₀ h2))
    obtain ⟨j,hj,hjc⟩ := not_subset.mp he
    have hsub := smaller hj hjc
    rw [eq] at hsub
    have hp : 0 < n := Nat.zero_lt_of_lt hsub.1
    have bound (X Y : Finset J) (hxy : X ⊆ Y) (hl : depth X Y < n) :
        V X Y ≤ (2 * Crossing.constant q)^(n-1) * M :=
      (ih _ hl X Y hxy rfl).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2 (Nat.le_sub_one_of_lt hl)) hm)
    refine (step C D j hj hjc).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (bound _ _ (empty_subset _) hsub.1) (bound _ _ (insert_subset hj hcd) hsub.2))
      (zero_le_one.trans hc)).trans_eq ?_)
    conv_rhs => rw [← Nat.sub_add_cancel hp, pow_succ]
    ring

lemma Bounded.iterate (h : Bounded d L F) (ha : a.Nonempty) (hq : 0 < q)
    {M : ℝ} (hm : 0 ≤ M) (bound : ∀ A, value ν d q ha A Aᶜ F ≤ M) :
    (∫ x, F a x ^ q ∂law ν) ≤ factor (Fintype.card J) q * M := by
  let V := fun A B : Finset J => value ν d q ha A Bᶜ F
  have step (A B : Finset J) (j : J) (_hj : j ∈ B) (_ : j ∉ A) :
      V A B ≤ Crossing.constant q * (V ∅ (B.erase j) + V (insert j A) B) := by
    have eq : (B.erase j)ᶜ = insert j Bᶜ := by
      ext i
      by_cases hi : i = j <;> simp [hi]
    unfold V
    rw [eq]
    exact h.recur ha j _ _ hq
  have hi := Low.iterate V hq.le step hm bound ∅ univ (empty_subset _)
  have eq : marginal (rows ν) ∅ (F a) = F a := by
    funext x
    have he (y : J → I → E) : draw (∅ : Finset J) x y = x := by funext j; simp [draw]
    simp only [marginal,he,integral_const,probReal_univ,one_smul]
  simpa only [V,value,compl_univ,peak_empty,eq,cost,depth,card_univ,card_empty,
    Nat.sub_zero,factor,steps] using hi

end SomeBounds.Decoupling.LargeTerms.Low
end
