import SomeBounds.Decoupling.Complementary.CoupleParts

/-!
# A common bound from any combination of single choices and disjoint pairs
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Complementary
open Rectangular StrictWindow Packing BinomialTest

variable {m b r n₀ : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {S H : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (h : H → (Fin m → S) → ℝ) {t u x y q j k β : ℝ}

/-- Necessary inequalities for a failure at probability u.
The same function appears in the single and two-choice inequalities. -/
structure Charges (D : Fin m → Type*) [∀ i, Fintype (D i)] (b : ℕ) (u : ℝ)
    (T f : (Fin m → Bool) → ℝ) : Prop where
  single : ∀ a ∈ rest m, ∀ r : ℕ, 0 < r → r*(used D a).card ≤ b+(used D a).card →
    ∀ j : ℝ, 0 < j → f a < cost r u (T a) j
  paired : ∀ a ∈ rest m, ∀ z ∈ rest m, Disjoint (used D a) (used D z) →
    ∀ r : ℕ, 0 < r → r*(used D a).card ≤ b+(used D a).card →
    r*(used D z).card ≤ b+(used D z).card →
    ∀ j k : ℝ, 0 < j → 0 < k → f a + f z < together r u (T a) (T z) j k

theorem at_budget (hm : 0 < m) (ht : 0 < t) (hu : 0 < u)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β ≤ 1) (hc : Sides ν h b t β)
    (T : (Fin m → Bool) → ℝ) (hT : ∀ a ∈ rest m, 0 < T a ∧ T a ≤ 1)
    (htail : ∀ a ∈ rest m, prob ν h t (size D b a) ≤ T a)
    (he : ∀ f, Charges D b u T f → (∑ a ∈ rest m, f a) < (1-β)*u) :
    rect ν h t D ≤ u := by
  by_contra! hp
  have hl := mul_le_mul_of_nonneg_left
    (joint_sum (D := D) ν h hm ht hs hβ (sides_balls ν h hc)) (div_nonneg hu.le (hu.trans hp).le)
  rw [mul_left_comm,div_mul_cancel₀ _ (hu.trans hp).ne',mul_sum] at hl
  apply (not_lt_of_ge hl)
  apply he
  constructor
  · intro a ha r hr ha' j hj
    exact joint_cost ν h t a hr ha' hj hu hp (hT a ha).1 (htail a ha)
  intro a ha z hz hd r hr ha' hz' j k hj hk
  rw [← mul_add]
  exact disjoint_cost ν h a z hr hd ha' hz' hj hk hu hp
    (hT a ha).1 (hT z hz).1 (hT a ha).2 (hT z hz).2 (htail a ha) (htail z hz)

theorem at_pairs (hm : 0 < m) (ht : 0 < t) (hu : 0 < u)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β ≤ 1) (hc : Sides ν h b t β)
    (h₁ : 0 < q) (h₂ : q ≤ 1)
    (htail : ∀ a ∈ rest m, prob ν h t (size D b a) ≤ q)
    (hr : 0 < r)
    (ha : ∀ i, (r-1)*((∑ j, Fintype.card (D j)) - Fintype.card (D i)) ≤ b)
    {v : ℕ} (hv : 0 < v) (hfit : (v-1)*(∑ j, Fintype.card (D j)) ≤ b)
    {l : ℝ} (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (he : cost v u q l + (2^m-2)/2*together r u q q j k ≤ (1-β)*u) :
    rect ν h t D ≤ u := by
  refine at_budget ν h hm ht hu hs hβ hc (fun _ => q) (fun _ _ => ⟨h₁,h₂⟩) htail ?_
  intro f hf
  have hall := (fits_all D hv hfit (every m) (inside hm)).2
  refine lt_of_lt_of_le (paired_sum hm f (hf.single _ (inside hm) v hv hall l hl) ?_) he
  intro a hmem
  have hop := still_proper hmem
  exact (hf.paired a (mem_erase.mp hmem).2 _ (mem_erase.mp hop).2 (opposed_disjoint D a)
    r hr (rows_fit D ha a hmem) (rows_fit D ha _ hop) j k hj hk).le

end SomeBounds.Decoupling.Complementary
end
