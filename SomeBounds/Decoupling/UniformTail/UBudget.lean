import SomeBounds.Decoupling.UniformTail.UPlan

/-!
# Absorbing the cost of repeated large rectangles
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {m b k d r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {q u β : ℝ}

def ceilingProb (m : ℕ) := gap m / (2^m * (cap m:ℝ))

lemma ceiling_pos (m : ℕ) : 0 < ceilingProb m := by
  have := cap_pos m
  have := gap_pos m
  unfold ceilingProb
  positivity

lemma ceiling_le (m : ℕ) : ceilingProb m ≤ 1 := by
  have h : (1:ℝ) ≤ cap m := by rw [cap_cast]; linarith [B_ge m]
  have h' := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ 2^m from one_le_pow₀ (by norm_num)) h
  exact (div_le_one (zero_lt_one.trans_le h')).mpr
    ((gap_small m).2.2.trans ((by norm_num : (1:ℝ)/100 ≤ 1).trans h'))

lemma ceiling_paid (hβ : β+gap m ≤ 1) (hn : 0 ≤ q) (hq : q ≤ eta m) :
    (2^m-1)*q ≤ (1-β)*ceilingProb m := by
  have hh : q ≤ (gap m)^2/((2:ℝ)^m)^2/(cap m) :=
    hq.trans ((min_le_right ..).trans (min_le_right ..))
  have ht := cap_pos m
  calc
    _ ≤ 2^m * q := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hn
    _ ≤ 2^m * ((gap m)^2/((2:ℝ)^m)^2/(cap m)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = gap m * ceilingProb m := by rw [ceilingProb]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (ceiling_pos m).le

lemma ceiling_price (hr : 1 ≤ r) (hl : r ≤ cap m) :
    price (2^m) r (ceilingProb m) ≤ (1:ℝ)/r + gap m := by
  rw [price]
  refine add_le_add le_rfl ?_
  have h := (repeat_le r hr (ceiling_pos m).le (ceiling_le m)).trans
    (mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ cap m by exact_mod_cast hl) (ceiling_pos m).le)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq ?_
  rw [← mul_assoc,ceilingProb,mul_div_cancel₀ _ (by have := cap_pos m; positivity)]

theorem total_price {n : (Fin m → Bool) → ℕ} (hr : ∀ a ∈ rest m, 1 ≤ n a)
    (hl : ∀ a ∈ rest m, n a ≤ cap m) (hh : room m β n) :
    β*2^m + (∑ a ∈ rest m, price (2^m) (n a) (ceilingProb m)) ≤ 2^m := by
  have h := sum_le_sum fun a ha => ceiling_price (hr a ha) (hl a ha)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,rest_card] at h
  unfold room at hh
  linarith only [h,hh,gap_pos m]

end SomeBounds.Decoupling.UniformTail
end
