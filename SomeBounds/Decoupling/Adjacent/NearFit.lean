import SomeBounds.Decoupling.Adjacent.NearCost

/-!
# Use the smaller of the two one-sided bounds
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.Adjacent
open Rectangular StrictWindow Packing OutsideWindow UniformTail

variable {m b k d r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {q u β : ℝ}

lemma below_third (hm : 2 ≤ m) (hb : m ≤ b) (hd : 2*b < d) :
    (cost (16*(b+d)) m b (b+d)+2*allowance m)*2^m ≤ 1 := by
  have h : (2:ℝ)*b < d := by exact_mod_cast hd
  have hp : 0 < ((b+d:ℕ):ℝ) := by exact_mod_cast show 0 < b+d by omega
  have hr : rel b (b+d) ≤ 1/3 := by
    rw [rel,div_le_div_iff₀ hp (by norm_num),Nat.cast_add]
    linarith
  have hc := simple_cost (by omega) hb (Nat.le_add_right b d) hr
  have he := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2:ℝ)^m)
  rw [← mul_pow] at he
  have hq := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/3:ℝ)*(15/14)*2)
    (by norm_num) (by omega : 1 ≤ m)
  rw [pow_one] at hq
  linarith only [he,hq,(allowance_small m).1]

lemma below_half (hm : 2 ≤ m) (hb : m ≤ b) (hd : b < d) :
    (cost (16*(b+d)) m b (b+d)+2*allowance m)*2^m ≤ 2^m/4 + 1/2 := by
  have h : (b:ℝ) < d := by exact_mod_cast hd
  have hp : 0 < ((b+d:ℕ):ℝ) := by exact_mod_cast show 0 < b+d by omega
  have hr : rel b (b+d) ≤ 1/2 := by
    rw [rel,div_le_div_iff₀ hp (by norm_num),Nat.cast_add]
    linarith
  have hc := simple_cost (by omega) hb (Nat.le_add_right b d) hr
  rcases hm.eq_or_lt with rfl|hm
  · linarith only [hc,(allowance_small 2).2.2]
  have hq := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)*(15/14))
    (by norm_num) (show 3 ≤ m by omega)
  have hu : cost (16*(b+d)) m b (b+d)+2*allowance m ≤ 1/4 := by
    linarith only [hc,hq,(allowance_small m).2.2]
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (2:ℝ)^m)]

lemma several (hm : 2 ≤ m) (hb : m ≤ b) (hr : 2 ≤ r) (hf : b < d*r) (hs : r ≤ limitRows m) :
    cost (16*(b+d)) m b (b+d)+2*allowance m ≤ 1-1/r := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast show 0 < r by omega
  have he := (mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ limitRows m by exact_mod_cast hs)
    (allowance_pos m).le).trans (allowance_small m).2.1
  have hu : allowance m ≤ (1/100:ℝ)/r := (le_div_iff₀ hp).mpr he
  have hh := copy_cost hm hb hr hf
  rw [div_eq_mul_one_div _ (r:ℝ)] at hh hu
  linarith only [hh,hu]

lemma limit_margin (m : ℕ) : (1-fraction m/2) + allowance m ≤ 1-1/(limitRows m:ℝ) := by
  have hcap := limitRows_pos m
  have he : allowance m ≤ 1/(limitRows m:ℝ) :=
    (le_div_iff₀ hcap).mpr ((allowance_small m).2.1.trans (by norm_num))
  rw [limitRows_inverse] at he ⊢
  linarith

def canPay (D : Fin m → Type*) [∀ j, Fintype (D j)] (b : ℕ) (β : ℝ) : Prop :=
  ∃ n : (Fin m → Bool) → ℕ, Copies D b n ∧ (∀ a ∈ rest m, n a ≤ limitRows m) ∧ spaceFor m β n

lemma few (hm : 2 ≤ m) (hb : m ≤ b) (hd : ∑ j, Fintype.card (D j) = d)
    (hl : b < d) (h₁ : β ≤ cost (16*(b+d)) m b (b+d)+allowance m) : canPay D b β := by
  by_cases hs : 2*b < d
  · have hc : 1 ≤ limitRows m := (by decide : 1 ≤ 2).trans (limitRows_large m)
    refine ⟨fun _ => 1,fits_all D (by decide : 1 ≤ 1) (by simp),fun _ _ => hc,single_row ?_⟩
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add h₁ (le_refl _)) (by positivity)) ?_
    rw [add_assoc,← two_mul]
    exact below_third hm hb hs
  have hx : ∑ j, Fintype.card (D j) ≤ 2*b := by omega
  refine ⟨pairCount D b,pair_fit D b,?_,two_rows hx ?_⟩
  · intro a _
    exact le_trans (by unfold pairCount; split <;> omega : pairCount D b a ≤ 2) (limitRows_large m)
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add h₁ (le_refl _)) (by positivity)) ?_
  rw [add_assoc,← two_mul]
  exact below_half hm hb hl

lemma enough (hm : 2 ≤ m) (hb : m ≤ b) (hd : ∑ j, Fintype.card (D j) = d)
    (hp : 1 ≤ d) (hl : d ≤ b) (h₂ : β ≤ 1-fraction m/2)
    (h₁ : β ≤ cost (16*(b+d)) m b (b+d)+allowance m) : canPay D b β := by
  let r := b/d+1
  have hr : 2 ≤ r := Nat.succ_le_succ ((Nat.le_div_iff_mul_le hp).mpr (by simpa using hl))
  have hf : (r-1) * (∑ j, Fintype.card (D j)) ≤ b := by
    rw [hd]
    exact Nat.div_mul_le_self b d
  rcases le_total r (limitRows m) with hs|hs
  · refine ⟨fun _ => r,
      fits_all D (by omega : 1 ≤ r) hf,fun _ _ => hs,equal_rows ?_⟩
    refine le_trans (add_le_add h₁ (le_refl _)) ?_
    rw [add_assoc,← two_mul]
    exact several hm hb hr (Nat.lt_mul_div_succ b hp) hs
  have he := (Nat.mul_le_mul_right (∑ j, Fintype.card (D j))
    (Nat.sub_le_sub_right hs 1)).trans hf
  exact ⟨fun _ => limitRows m,fits_all D (le_trans (by decide : 1 ≤ 2)
    (limitRows_large m)) he,fun _ _ => le_rfl,equal_rows ((add_le_add h₂ (le_refl _)).trans (limit_margin m))⟩

end SomeBounds.Decoupling.Adjacent
end
