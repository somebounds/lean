import SomeBounds.Decoupling.UniformTail.WindowTail

/-!
# Strict one-sided probabilities for the initial sums

The initial condition uses > t for each sign and each kernel.
The conclusion retains ≥ t for the class and the printed constants.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.StrictWindow
open Rectangular

variable {m : ℕ} {S H : Type*} [MeasurableSpace S]
    {D : Fin m → Type*} [∀ j, Fintype (D j)] (ν : Measure S) [IsProbabilityMeasure ν]
    (h : H → (Fin m → S) → ℝ) {t β B : ℝ} {b n₀ : ℕ}

def Sides (b : ℕ) (t β : ℝ) : Prop :=
  ∀ l, (law (Fin b) ν).real {x | t < sumOn b (h l) x} ≤ β ∧
    (law (Fin b) ν).real {x | sumOn b (h l) x < -t} ≤ β

lemma direction (m : ℕ) (v : ℝ) :
    (∀ z, ‖v - originSign m • z‖ < ‖v‖ - t → t < z) ∨
    (∀ z, ‖v - originSign m • z‖ < ‖v‖ - t → z < -t) := by
  have hw : originSign m = 1 ∨ originSign m = -1 :=
    (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (abs_weight (fun _ : Fin m => false))
  simp only [Real.norm_eq_abs,smul_eq_mul]
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]
    rcases hw with hw | hw
    · left; intro z hz; rw [hw,one_mul] at hz; linarith [(abs_lt.mp hz).2]
    · right; intro z hz; rw [hw,neg_one_mul] at hz; linarith [(abs_lt.mp hz).2]
  rw [abs_of_nonpos hv]
  rcases hw with hw | hw
  · right; intro z hz; rw [hw,one_mul] at hz; linarith [(abs_lt.mp hz).1]
  · left; intro z hz; rw [hw,neg_one_mul] at hz; linarith [(abs_lt.mp hz).1]

lemma sides_balls (hc : Sides ν h b t β) : Balls ν h b t β := by
  intro l v
  rcases direction (t := t) m v with hu | hu
  · exact le_trans (measureReal_mono fun x hx => hu _ hx) (hc l).1
  exact le_trans (measureReal_mono fun x hx => hu _ hx) (hc l).2

theorem one_sided (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hc : Sides ν h b t β) (hp : β * 2^m ≤ 1) (hB : 0 ≤ B)
    (hq : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t k ≤ B) :
    rect ν h t D ≤ 2^m * B :=
  balls_strict ν h hm ht hb hs (sides_balls ν h hc) hp hB hq

theorem one_sided_initial [∀ j, Nonempty (D j)] (n₀ : ℕ) (hm : 0 < m) (ht : 0 < t)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hc : Sides ν h n₀ t (1 / 2^m)) (hB : 0 ≤ B)
    (hq : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t k ≤ B) :
    rect ν h t D ≤ 2^m * B :=
  one_sided ν h hm ht
    (near le_rfl fun j => Nat.lt_add_of_pos_right (Fintype.card_pos (α := D j))) hs
    hc (le_of_eq (div_mul_cancel₀ _ (by positivity))) hB hq

end SomeBounds.Decoupling.StrictWindow
end
