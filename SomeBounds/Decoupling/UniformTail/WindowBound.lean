import SomeBounds.Decoupling.UniformTail.WindowSum

/-!
# A strict range at large thresholds

The empty choice has been separated out. There are 2^m - 1 remaining
choices. This saves exactly enough when the initial tail is at most 2^(-m).
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.StrictWindow
open Rectangular

variable {m : ℕ} {S E H : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    {D : Fin m → Type*} [∀ j, Fintype (D j)] (ν : Measure S) [IsProbabilityMeasure ν]
    (h : H → (Fin m → S) → E) (t : ℝ)

def Admissible (D : Fin m → Type*) [∀ j, Fintype (D j)] (n₀ b : ℕ) : Prop :=
  b ≤ n₀ ∧ ∀ a ∈ rest m, size D b a < m ∨ n₀ < size D b a

lemma near {n₀ b : ℕ} (hb : b ≤ n₀) (hd : ∀ j, n₀ < b + Fintype.card (D j)) :
    Admissible D n₀ b := by
  refine ⟨hb,fun a ha => Or.inr ?_⟩
  have he : ∃ j, a j = true := by
    by_contra! he
    exact (mem_erase.mp ha).1 (funext fun j => Bool.eq_false_iff.mpr (he j))
  obtain ⟨j,hj⟩ := he
  exact (hd j).trans_le (Nat.add_le_add_left
    (single_le_sum (f := fun j => Fintype.card (D j)) (fun j _ => Nat.zero_le _)
      (mem_filter.mpr ⟨mem_univ _,hj⟩)) b)

lemma rest_card (m : ℕ) : ((rest m).card : ℝ) = 2^m - 1 := by
  have he : (univ : Finset (Fin m → Bool)).card = 2^m := by simp
  rw [rest,card_erase_of_mem (mem_univ _),he,Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))]
  norm_num

lemma rest_pos (hm : 0 < m) : 0 < (2:ℝ)^m - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) hm.ne')

variable {t} {n₀ b : ℕ} {B β : ℝ}

omit [IsProbabilityMeasure ν] in
lemma bound_sum (ht : 0 < t) (hb : Admissible D n₀ b) (hB : 0 ≤ B)
    (hq : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t k ≤ B) :
    ∑ a ∈ rest m, prob ν h t (size D b a) ≤ (2^m - 1) * B := by
  rw [← rest_card,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a ha => ?_
  rcases hb.2 a ha with hlow | hhigh
  · unfold prob Measure.real hit
    rw [short_tail ν h hlow ht,ENNReal.toReal_zero]
    exact hB
  exact hq _ hhigh (Nat.add_le_add hb.1 (sum_le_sum_of_subset (filter_subset _ _)))

lemma recover (hm : 0 < m) {p : ℝ} (hp : 0 ≤ p) (hβ : β * 2^m ≤ 1)
    (hu : (1 - β) * p ≤ (2^m - 1) * B) : p ≤ 2^m * B := by
  apply le_of_mul_le_mul_left _ (rest_pos hm)
  calc
    _ ≤ ((2:ℝ)^m * (1 - β)) * p :=
      mul_le_mul_of_nonneg_right (by linarith) hp
    _ ≤ 2^m * ((2^m - 1) * B) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

omit [IsProbabilityMeasure ν] in
theorem from_weighted (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hβ : β * 2^m ≤ 1)
    (hw : (1 - β) * rect ν h t D ≤ ∑ a ∈ rest m, prob ν h t (size D b a))
    (hB : 0 ≤ B)
    (hq : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t k ≤ B) :
    rect ν h t D ≤ 2^m * B :=
  recover hm (rect_nn _ _ _) hβ (hw.trans (bound_sum ν h ht hb hB hq))

variable [NormedSpace ℝ E]

theorem strict (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hp : prob ν h t b * 2^m ≤ 1) (hB : 0 ≤ B)
    (hq : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t k ≤ B) :
    rect ν h t D ≤ 2^m * B :=
  from_weighted ν h hm ht hb hp (weighted ν h t b hs) hB hq

theorem initial [∀ j, Nonempty (D j)] (n₀ : ℕ) (hm : 0 < m) (ht : 0 < t)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hp : prob ν h t n₀ * 2^m ≤ 1) (hB : 0 ≤ B)
    (hq : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t k ≤ B) :
    rect ν h t D ≤ 2^m * B :=
  strict ν h hm ht (near le_rfl fun j => Nat.lt_add_of_pos_right (Fintype.card_pos (α := D j))) hs hp hB hq

end SomeBounds.Decoupling.StrictWindow
end
