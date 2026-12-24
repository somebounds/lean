import SomeBounds.Decoupling.Complementary.CoupleTest

/-!
# The printed constants and strict window from complementary choices
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Complementary
open Rectangular StrictWindow Packing BinomialTest

variable {m b r n₀ : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {S H : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (h : H → (Fin m → S) → ℝ) {t u x y q j k β : ℝ}

theorem strict_window (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β < 1) (hc : Sides ν h b t β)
    (hr : 0 < r)
    (ha : ∀ i, (r-1)*((∑ i', Fintype.card (D i')) - Fintype.card (D i)) ≤ b)
    {v : ℕ} (hv : 0 < v) (hfit : (v-1)*(∑ i, Fintype.card (D i)) ≤ b)
    {l : ℝ} (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (he : cost v (2^m*q) q l + (2^m-2)/2*together r (2^m*q) q q j k ≤ (1-β)*(2^m*q))
    (hq : 0 ≤ q)
    (htail : ∀ i, n₀ < i → i ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t i ≤ q) :
    rect ν h t D ≤ 2^m*q := by
  rcases hq.eq_or_lt with hz|hp
  · have hh := (directional ν h hm ht hs hβ.le (sides_balls ν h hc)).trans (bound_sum ν h ht hb hq htail)
    rw [← hz,mul_zero] at hh ⊢
    exact nonpos_of_mul_nonpos_right hh (sub_pos.mpr hβ)
  by_cases hsml : q ≤ 1
  · exact at_pairs ν h hm ht (by positivity) hs hβ.le hc hp hsml
      (choice_le ν h ht hb hq htail) hr ha hv hfit hj hk hl he
  exact (show rect ν h t D ≤ 1 from measureReal_le_one).trans
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_of_not_ge hsml))

lemma two_cost (K q : ℝ) :
    cost 2 (K*q) q 1 + (K-2)/2*together 2 (K*q) q q 1 2 =
      (K-1)*q/2 + (K^3+K-2)*q^2/4 := by
  have he : excess 2 (K*q) 2 = 0 := by
    norm_num [excess_next,excess_zero,max_def]
  unfold together cost
  rw [he,excess_two]
  push_cast
  ring

theorem two_copies (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hc : Sides ν h b t (1/2))
    (hfit : (∑ i, Fintype.card (D i)) ≤ b)
    (hq : 0 ≤ q) (he : ((2^m)^3+2^m-2)*q ≤ 2)
    (htail : ∀ i, n₀ < i → i ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t i ≤ q) :
    rect ν h t D ≤ 2^m*q := by
  have hh (i : Fin m) :
      (2-1)*((∑ j, Fintype.card (D j))-Fintype.card (D i)) ≤ b := by
    simpa using (Nat.sub_le (∑ j, Fintype.card (D j)) (Fintype.card (D i))).trans hfit
  refine strict_window ν h hm ht hb hs (by norm_num) hc (by decide : 0 < 2) hh
    (by decide : 0 < 2) (by simpa using hfit) zero_lt_one (by norm_num : (0:ℝ)<2) zero_lt_one ?_ hq htail
  rw [two_cost]
  linarith only [mul_le_mul_of_nonneg_right he hq]

theorem order_two {D : Fin 2 → Type*} [∀ j, Fintype (D j)]
    (g : H → (Fin 2 → S) → ℝ) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin 2)), g l (x ∘ p) = g l x)
    (hc : Sides ν g b t (1/2))
    (hfit : (∑ i, Fintype.card (D i)) ≤ b)
    (hq : 0 ≤ q) (he : q ≤ 1/33)
    (htail : ∀ i, n₀ < i → i ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν g t i ≤ q) :
    rect ν g t D ≤ 4*q := by
  have hh := two_copies ν g (by decide) ht hb hs hc hfit hq (by norm_num; linarith) htail
  norm_num at hh
  exact hh

end SomeBounds.Decoupling.Complementary
end
