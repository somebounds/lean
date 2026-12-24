import SomeBounds.Decoupling.UniformTail.PJoint

/-!
# What one ordinary tail costs at a given upper bound on the rectangle probability
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Packing
open Rectangular StrictWindow


variable {r : ℕ} {p u β K q : ℝ}

def repeatCost (r : ℕ) (u : ℝ) :=
  ((r : ℝ) - ∑ i ∈ range r, (1-u)^i) / r

lemma lost_eq (p : ℝ) (r : ℕ) :
    lost r p = ((r : ℝ) - ∑ i ∈ range r, (1-p)^i) * p := by
  have he := geom_sum_mul_neg (1-p) r
  rw [show 1 - (1 - p) = p by ring] at he
  rw [lost,← he,sub_mul]

lemma repeat_mono (hu : p ≤ u) (hu' : u ≤ 1) (r : ℕ) :
    repeatCost r p ≤ repeatCost r u := by
  have hh : ∑ i ∈ range r, (1-u)^i ≤ ∑ i ∈ range r, (1-p)^i :=
    sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith) (by linarith) i
  exact div_le_div_of_nonneg_right (sub_le_sub_left hh _) (by positivity)

lemma share_le (hp : 0 ≤ p) (hu : p ≤ u) (hu' : u ≤ 1) (r : ℕ) (t : ℝ) :
    share r p t ≤ t / r + repeatCost r u * p := by
  rw [share,lost_eq,add_div,mul_div_right_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (repeat_mono hu hu' r) hp)

def price (K : ℝ) (r : ℕ) (u : ℝ) := 1 / r + K * repeatCost r u

lemma price_one (K u : ℝ) : price K 1 u = 1 := by
  simp [price,repeatCost]

lemma price_two (K u : ℝ) : price K 2 u = (1 + K*u)/2 := by
  norm_num [price,repeatCost,Finset.sum_range_succ]
  ring

lemma priced {t : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hu : p ≤ u) (hu' : u ≤ 1)
    (hk : 0 < K) (hq : t ≤ q) (hfail : K*q < p) :
    K * share r p t < price K r u * p := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (share_le hp hu hu' r t) hk.le) ?_
  have ht := div_lt_div_of_pos_right
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hq hk.le) hfail)
    (show 0 < (r : ℝ) by positivity)
  rw [price,mul_add,add_mul,← mul_div_assoc,← mul_assoc K,one_div,inv_mul_eq_div]
  exact add_lt_add_left ht _

lemma strict_sum {m : ℕ} (hm : 0 < m) (n : (Fin m → Bool) → ℕ)
    (hn : ∀ a ∈ rest m, 0 < n a) (T : (Fin m → Bool) → ℝ)
    (hp : 0 ≤ p) (hu : p ≤ u) (hu' : u ≤ 1) (hq : ∀ a ∈ rest m, T a ≤ q)
    (ht : (1 - β) * p ≤ ∑ a ∈ rest m, share (n a) p (T a))
    (hc : β * 2^m + ∑ a ∈ rest m, price (2^m) (n a) u ≤ 2^m) :
    p ≤ 2^m * q := by
  by_contra! hfail
  have he : (rest m).Nonempty := by
    have hz := rest_pos hm
    rw [← rest_card] at hz
    exact card_pos.mp (by exact_mod_cast hz)
  have hlt : (2:ℝ)^m * (∑ a ∈ rest m, share (n a) p (T a)) <
      (∑ a ∈ rest m, price (2^m) (n a) u) * p := by
    rw [Finset.mul_sum,Finset.sum_mul]
    exact sum_lt_sum_of_nonempty he fun a ha =>
      priced (hn a ha) hp hu hu' (by positivity) (hq a ha) hfail
  have hb := mul_le_mul_of_nonneg_right hc hp
  linarith only [hb,hlt,mul_le_mul_of_nonneg_left ht (show 0 ≤ (2:ℝ)^m by positivity)]

end SomeBounds.Decoupling.Packing
end
