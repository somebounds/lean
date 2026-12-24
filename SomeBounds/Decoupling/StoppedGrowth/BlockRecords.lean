import SomeBounds.Decoupling.BelowTwo

/-!
# A finite maximal inequality on the sign cube

At each new record take the slope with the sign of that observation.
If its average product with the observation equals its average product
with the terminal value, summing gives the second moment bound.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {X : Type*}

def record (f : ℕ → X → ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | n+1, x => max (record f n x) |f n x|

lemma record_nonneg (f : ℕ → X → ℝ) (n : ℕ) (x : X) : 0 ≤ record f n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_of_le_right (abs_nonneg _)

lemma current (f : ℕ → X → ℝ) {i n : ℕ} (hi : i < n) (x : X) :
    |f i x| ≤ record f n x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [record]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|he
    · exact le_max_right _ _
    exact le_max_of_le_left (ih he)

def slope (a y : ℝ) := if 0 ≤ y then 2 * (max a |y| - a) else -2 * (max a |y| - a)

lemma record_step (a y z : ℝ) :
    (max a |y|)^2 - 2 * (max a |y| * |z|) + slope a y * z ≤
    a^2 - 2 * (a * |z|) + slope a y * y := by
  by_cases h : |y| ≤ a
  · simp [slope,max_eq_left h]
  have hd : 0 ≤ |y| - a := sub_nonneg.mpr (le_of_not_ge h)
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self z) hd
  have h2 := mul_le_mul_of_nonneg_left (neg_le_abs z) hd
  have h3 := sq_nonneg (|y| - a)
  rw [slope,max_eq_right (le_of_not_ge h)]
  split
  next hy =>
    rw [abs_of_nonneg hy] at h1 h3 ⊢
    linarith only [h1,h3]
  next hy =>
    rw [abs_of_neg (lt_of_not_ge hy)] at h2 h3 ⊢
    linarith only [h2,h3]

variable [Fintype X]

lemma record_bound (f : ℕ → X → ℝ) (z : X → ℝ)
    (hm : ∀ n, (𝔼 x, slope (record f n x) (f n x) * z x) =
      𝔼 x, slope (record f n x) (f n x) * f n x) (n : ℕ) :
    (𝔼 x, (record f n x)^2) ≤ 4 * 𝔼 x, (z x)^2 := by
  have h (m : ℕ) : (𝔼 x, record f m x ^ 2) ≤ 2 * 𝔼 x, record f m x * |z x| := by
    induction m with
    | zero => simp [record]
    | succ m ih =>
      have ht := expect_le_expect (s := univ) fun x _ =>
        record_step (record f m x) (f m x) (z x)
      simp only [expect_add_distrib,expect_sub_distrib,← mul_expect,hm m] at ht
      simp only [record]
      linarith only [ih,ht]
  have hu := expect_le_expect (s := univ) fun x _ =>
    show 4 * (record f n x * |z x|) ≤ record f n x ^ 2 + 4 * z x ^ 2 by
      have hs := sq_nonneg (record f n x - 2 * |z x|)
      nlinarith only [hs,sq_abs (z x)]
  rw [expect_add_distrib,← mul_expect,← mul_expect] at hu
  linarith only [h n,hu]

end SomeBounds.Decoupling.StoppedBlocks
end
