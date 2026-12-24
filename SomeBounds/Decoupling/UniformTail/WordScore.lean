import SomeBounds.Decoupling.UniformTail.SwitchWord
import Mathlib.Algebra.Group.Indicator

/-! A deterministic comparison under uniform sampling from a list. -/
noncomputable section
open Function Finset Set
open scoped Classical
namespace SomeBounds.Decoupling.PairLabels

variable {I S : Type*}

def gain (A B : Set (I → S)) (x : I → S) : ℝ :=
  A.indicator (fun _ => (1:ℝ)) x - 2 * B.indicator (fun _ => (1:ℝ)) x

lemma gain_bounds {X : Type*} (U : Set X) (x : X) :
    0 ≤ U.indicator (fun _ => (1:ℝ)) x ∧ U.indicator (fun _ => (1:ℝ)) x ≤ 1 := by
  by_cases h : x ∈ U <;> simp [h]

lemma gain_lower (A B : Set (I → S)) (x : I → S) : -2 ≤ gain A B x := by
  unfold gain
  linarith [(gain_bounds A x).1,(gain_bounds B x).2]

lemma gain_upper (A B : Set (I → S)) (x : I → S) : gain A B x ≤ 1 := by
  unfold gain
  linarith [(gain_bounds A x).2,(gain_bounds B x).1]

lemma gain_cross (A B : Set (I → S)) {x : I → S} (hx : x ∈ B) : gain A B x ≤ -1 := by
  rw [gain,indicator_of_mem hx]
  linarith [(gain_bounds A x).2]

lemma empirical [Fintype I] {L : Type*} [Fintype L] (D : S → S → Prop)
    (hs : ∀ i j, D i j → D j i) (hi : ∀ i, ¬ D i i)
    (A B : Set (I → S)) (left : ∀ x ∈ A, (∀ i j, ¬ D (x i) (x j)) → x ∈ B)
    (flip : ∀ (x : I → S) i y, D (x i) y → x ∈ B ∨ update x i y ∈ B)
    (z : L → S) :
    ∑ u : I → L, gain A B (z ∘ u) ≤ 0 := by
  refine average (D := fun i j => D (z i) (z j)) (fun _ _ => hs _ _) (fun _ => hi _)
    (fun u => gain A B (z ∘ u)) ?_ ?_
  · intro u hu
    by_cases ha : z ∘ u ∈ A
    · exact (gain_cross A B (left _ ha hu)).trans (by norm_num)
    rw [gain,indicator_of_notMem ha]
    linarith [(gain_bounds B (z ∘ u)).1]
  intro u i j h
  have eq : z ∘ update u i j = update (z ∘ u) i (z j) := by
    ext k
    by_cases e : k = i
    · subst k
      simp
    simp [update_of_ne e]
  rw [eq]
  rcases flip (z ∘ u) i (z j) h with g|g
  · linarith [gain_cross A B g,gain_upper A B (update (z ∘ u) i (z j))]
  linarith [gain_cross A B g,gain_upper A B (z ∘ u)]

end SomeBounds.Decoupling.PairLabels
end
