import SomeBounds.Decoupling.UniformTail.PTests

/-!
# The numerical two-copy improvement and the small-tail regime
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Packing
open Rectangular StrictWindow

variable {m b r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {S H E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → E)

variable [NormedSpace ℝ E] {t β u q : ℝ} {n₀ : ℕ}

lemma share_two (p t : ℝ) : share 2 p t = (t+p^2)/2 := by
  norm_num [share,lost]
  ring

theorem exact_two (hm : 0 < m) (ht : 0 < t)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β ≤ 1) (hc : Balls ν h b t β)
    (hf : (∑ j, Fintype.card (D j)) ≤ b) :
    2 * ((1 - β) * rect ν h t D) ≤ (∑ a ∈ rest m, prob ν h t (size D b a)) +
      (2^m - 1) * rect ν h t D ^ 2 := by
  have hn := fits_all D (b := b) (by decide : 1 ≤ 2) (by simpa using hf)
  have hg := shared_tails ν h hm ht hs hβ hc _ hn
  simp only [share_two,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,rest_card] at hg
  linarith only [hg]

theorem improved_two (hm : 0 < m) (ht : 0 < t)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β ≤ 1) (hc : Balls ν h b t β)
    (hf : (∑ j, Fintype.card (D j)) ≤ b) (hu : rect ν h t D ≤ u)
    (hpos : 0 < 2 * (1-β) - (2^m - 1) * u) :
    rect ν h t D ≤ (∑ a ∈ rest m, prob ν h t (size D b a)) /
      (2 * (1-β) - (2^m - 1) * u) := by
  rw [le_div_iff₀ hpos]
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (rect_nn (D := D) ν h t)) (rest_pos hm).le
  linarith only [hh,exact_two ν h hm ht hs hβ hc hf]

lemma repeat_le (r : ℕ) (hr : 1 ≤ r) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    repeatCost r u ≤ (r : ℝ) * u := by
  have hs (i : ℕ) : 1 - i*u ≤ (1-u)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu'),
        mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) (sq_nonneg u)]
  have ht : (∑ _i ∈ range r, (1 - r*u)) ≤ ∑ i ∈ range r, (1-u)^i := by
    refine sum_le_sum fun i hi => le_trans (sub_le_sub_left ?_ _) (hs i)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) hu
  rw [sum_const,nsmul_eq_mul,card_range] at ht
  rw [repeatCost,div_le_iff₀ (by exact_mod_cast (show 0 < r from hr) : (0:ℝ) < r)]
  linarith only [ht]

end SomeBounds.Decoupling.Packing
end
