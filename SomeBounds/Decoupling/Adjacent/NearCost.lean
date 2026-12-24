import SomeBounds.Decoupling.Adjacent.NearResult

/-!
# How many independent rectangles will suffice
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.Adjacent
open Rectangular StrictWindow Packing OutsideWindow UniformTail

variable {m b k d r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {q u β : ℝ}

def limitRows (m : ℕ) : ℕ := 256*2304^m

def allowance (m : ℕ) := 1/(100 * (2:ℝ)^m * limitRows m)

def cutoff (m : ℕ) :=
  min ((allowance m)^2 / B m) (min (fraction m/2) ((allowance m)^2/((2:ℝ)^m)^2/(limitRows m)))

lemma limitRows_cast (m : ℕ) : (limitRows m:ℝ) = 16*factor m := by rw [factor_eval]; simp [limitRows]; ring
lemma limitRows_large (m : ℕ) : 2 ≤ limitRows m := by
  have hh : (2:ℝ) ≤ limitRows m := by rw [limitRows_cast]; linarith [factor_ge m]
  exact_mod_cast hh
lemma limitRows_pos (m : ℕ) : 0 < (limitRows m:ℝ) := by rw [limitRows_cast]; linarith [factor_ge m]
lemma allowance_pos (m : ℕ) : 0 < allowance m := by have := limitRows_pos m; unfold allowance; positivity
lemma cutoff_pos (m : ℕ) : 0 < cutoff m := by
  have := limitRows_pos m
  have := Bpos m
  have := fraction_pos m
  have := allowance_pos m
  unfold cutoff
  positivity

lemma limitRows_inverse (m : ℕ) : 1/(limitRows m:ℝ) = fraction m/4 := by
  rw [limitRows_cast,fraction]
  ring

lemma allowance_identity (m : ℕ) :
    allowance m * 2^m * (limitRows m:ℝ) = 1/100 := by
  have := limitRows_pos m
  rw [allowance]
  field_simp

lemma allowance_small (m : ℕ) :
    allowance m * 2^m ≤ 1/100 ∧ allowance m * (limitRows m:ℝ) ≤ 1/100 ∧ allowance m ≤ 1/100 := by
  have hp : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have hc : (1:ℝ) ≤ limitRows m := by rw [limitRows_cast]; linarith [factor_ge m]
  have hg := (allowance_pos m).le
  have ha : allowance m * 2^m ≤ 1/100 :=
    (le_mul_of_one_le_right (by positivity) hc).trans_eq (allowance_identity m)
  refine ⟨ha,?_,(le_mul_of_one_le_right hg hp).trans ha⟩
  rw [← allowance_identity m,mul_right_comm]
  exact le_mul_of_one_le_right (by positivity) hp

def spaceFor (m : ℕ) (β : ℝ) (n : (Fin m → Bool) → ℕ) : Prop :=
  (β+allowance m)*2^m + (∑ a ∈ rest m, 1/(n a:ℝ)) ≤ 2^m

lemma spaceFor_gap {n : (Fin m → Bool) → ℕ} (h : spaceFor m β n) : β+allowance m ≤ 1 := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^m)
  rw [one_mul]
  exact (le_add_of_nonneg_right (sum_nonneg (s := rest m)
    (f := fun a => 1/(n a:ℝ)) fun _ _ => by positivity)).trans h

lemma equal_rows (h : β+allowance m ≤ 1-1/r) :
    spaceFor m β (fun _ => r) := by
  rw [spaceFor,sum_const,nsmul_eq_mul,rest_card]
  have hu := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^m)
  linarith only [hu,show 0 ≤ 1/(r:ℝ) by positivity]

lemma single_row (h : (β+allowance m)*2^m ≤ 1) : spaceFor m β (fun _ => 1) := by
  rw [spaceFor,sum_const,nsmul_eq_mul,rest_card,Nat.cast_one,one_div,inv_one]
  linarith

lemma two_rows (hd : ∑ j, Fintype.card (D j) ≤ 2*b)
    (h : (β+allowance m)*2^m ≤ 2^m/4 + 1/2) : spaceFor m β (pairCount D b) := by
  unfold spaceFor
  linarith only [h,pair_total hd]

def maxProb (m : ℕ) := allowance m / (2^m * (limitRows m:ℝ))

lemma maxProb_pos (m : ℕ) : 0 < maxProb m := by
  have := limitRows_pos m
  have := allowance_pos m
  unfold maxProb
  positivity

lemma maxProb_le (m : ℕ) : maxProb m ≤ 1 := by
  have h : (1:ℝ) ≤ limitRows m := by rw [limitRows_cast]; linarith [factor_ge m]
  have h' := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ 2^m from one_le_pow₀ (by norm_num)) h
  exact (div_le_one (zero_lt_one.trans_le h')).mpr
    ((allowance_small m).2.2.trans ((by norm_num : (1:ℝ)/100 ≤ 1).trans h'))

lemma maxProb_paid (hβ : β+allowance m ≤ 1) (hn : 0 ≤ q) (hq : q ≤ (allowance m)^2/((2:ℝ)^m)^2/(limitRows m)) :
    (2^m-1)*q ≤ (1-β)*maxProb m := by
  have hh : q ≤ (allowance m)^2/((2:ℝ)^m)^2/(limitRows m) :=
    hq
  have ht := limitRows_pos m
  calc
    _ ≤ 2^m * q := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hn
    _ ≤ 2^m * ((allowance m)^2/((2:ℝ)^m)^2/(limitRows m)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = allowance m * maxProb m := by rw [maxProb]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (maxProb_pos m).le

lemma maxProb_price (hr : 1 ≤ r) (hl : r ≤ limitRows m) :
    price (2^m) r (maxProb m) ≤ (1:ℝ)/r + allowance m := by
  rw [price]
  refine add_le_add le_rfl ?_
  have h := (repeat_le r hr (maxProb_pos m).le (maxProb_le m)).trans
    (mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ limitRows m by exact_mod_cast hl) (maxProb_pos m).le)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq ?_
  rw [← mul_assoc,maxProb,mul_div_cancel₀ _ (by have := limitRows_pos m; positivity)]

theorem price_aggregate {n : (Fin m → Bool) → ℕ} (hr : ∀ a ∈ rest m, 1 ≤ n a)
    (hl : ∀ a ∈ rest m, n a ≤ limitRows m) (hh : spaceFor m β n) :
    β*2^m + (∑ a ∈ rest m, price (2^m) (n a) (maxProb m)) ≤ 2^m := by
  have h := sum_le_sum fun a ha => maxProb_price (hr a ha) (hl a ha)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,rest_card] at h
  unfold spaceFor at hh
  linarith only [h,hh,allowance_pos m]

end SomeBounds.Decoupling.Adjacent
end
