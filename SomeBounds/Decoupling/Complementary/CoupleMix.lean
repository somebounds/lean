import SomeBounds.Decoupling.Complementary.CoupleTest

/-!
# Combine one disjoint pair with separately optimized counts on every other choice
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Complementary
open Rectangular StrictWindow Packing BinomialTest

variable {m b r n₀ : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {S H : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (h : H → (Fin m → S) → ℝ) {t u x y q j k β : ℝ}

/-- Count a and z together. The other choices can use different numbers of copies. -/
theorem one_pair (hm : 0 < m) (ht : 0 < t) (hu : 0 < u)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β ≤ 1) (hc : Sides ν h b t β)
    (T : (Fin m → Bool) → ℝ) (hT : ∀ a ∈ rest m, 0 < T a ∧ T a ≤ 1)
    (htail : ∀ a ∈ rest m, prob ν h t (size D b a) ≤ T a)
    (a z : Fin m → Bool) (ha : a ∈ rest m) (hz : z ∈ rest m) (hn : z ≠ a)
    (hd : Disjoint (used D a) (used D z))
    (hr : 0 < r) (ha' : r*(used D a).card ≤ b+(used D a).card)
    (hz' : r*(used D z).card ≤ b+(used D z).card) (hj : 0 < j) (hk : 0 < k)
    (n : (Fin m → Bool) → ℕ) (hfit : Copies D b n)
    (l : (Fin m → Bool) → ℝ) (hl : ∀ w ∈ rest m, 0 < l w)
    (he : together r u (T a) (T z) j k +
      (∑ w ∈ ((rest m).erase a).erase z, cost (n w) u (T w) (l w)) ≤ (1-β)*u) :
    rect ν h t D ≤ u := by
  refine at_budget ν h hm ht hu hs hβ hc T hT htail ?_
  intro f hf
  have hs' := hf.paired a ha z hz hd r hr ha' hz' j k hj hk
  rw [← add_sum_erase _ f ha,← add_sum_erase _ f (mem_erase.mpr ⟨hn,hz⟩),← add_assoc]
  refine lt_of_lt_of_le (add_lt_add_of_lt_of_le hs' ?_) he
  refine sum_le_sum fun w hw => ?_
  have hm' := (mem_erase.mp (mem_erase.mp hw).2).2
  exact (hf.single _ hm' _ (hfit w hm').1 (hfit w hm').2 _ (hl w hm')).le

end SomeBounds.Decoupling.Complementary
end
