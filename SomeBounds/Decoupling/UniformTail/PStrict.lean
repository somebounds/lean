import SomeBounds.Decoupling.UniformTail.PFactor

/-!
# A strict cutoff test using only ordinary probabilities
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Packing
open Rectangular StrictWindow

variable {m b r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {S H E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → E) (t : ℝ)

variable [NormedSpace ℝ E] {t β u q : ℝ} {n₀ : ℕ}

omit [IsProbabilityMeasure ν] [NormedSpace ℝ E] in
lemma choice_le (ht : 0 < t) (hb : Admissible D n₀ b) (hq : 0 ≤ q)
    (htail : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t k ≤ q)
    (a : Fin m → Bool) (ha : a ∈ rest m) : prob ν h t (size D b a) ≤ q := by
  rcases hb.2 a ha with hlow|hhigh
  · unfold prob Measure.real hit
    rw [short_tail ν h hlow ht,ENNReal.toReal_zero]
    exact hq
  exact htail _ hhigh (Nat.add_le_add hb.1 (sum_le_sum_of_subset (filter_subset _ _)))

theorem with_upper (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β ≤ 1) (hc : Balls ν h b t β)
    (n : (Fin m → Bool) → ℕ) (hn : Copies D b n)
    (hu : rect ν h t D ≤ u) (hu' : u ≤ 1)
    (he : β * 2^m + ∑ a ∈ rest m, price (2^m) (n a) u ≤ 2^m)
    (hq : 0 ≤ q)
    (htail : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m * q :=
  strict_sum hm n (fun a ha => (hn a ha).1) _ (rect_nn _ _ _) hu hu'
    (choice_le ν h ht hb hq htail) (shared_tails ν h hm ht hs hβ hc n hn) he

theorem packed_cutoff (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β < 1) (hc : Balls ν h b t β)
    (n : (Fin m → Bool) → ℕ) (hn : Copies D b n)
    (hu : ((2:ℝ)^m - 1) * q ≤ (1 - β) * u) (hu' : u ≤ 1)
    (he : β * 2^m + ∑ a ∈ rest m, price (2^m) (n a) u ≤ 2^m)
    (hq : 0 ≤ q)
    (htail : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m * q := by
  have hp := (directional ν h hm ht hs hβ.le hc).trans (bound_sum ν h ht hb hq htail)
  exact with_upper ν h hm ht hb hs hβ.le hc n hn
    (le_of_mul_le_mul_left (hp.trans hu) (sub_pos.mpr hβ)) hu' he hq htail

end SomeBounds.Decoupling.Packing
end
