import SomeBounds.Decoupling.Adjacent.NearCoin

/-!
# How much of the binomial moment lies below a central level
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.Adjacent
open Rectangular StrictWindow Packing OutsideWindow UniformTail

variable {j k b m N : ℕ}

lemma draw_const (N : ℕ) (v : ℝ) : draw N (fun _ => v) = v := by
  rw [draw,← sum_mul,coin_sum,one_mul]

lemma draw_le {f g : ℕ → ℝ} (h : ∀ i ≤ N, f i ≤ g i) : draw N f ≤ draw N g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (coin_nn _ _)

lemma draw_nn {g : ℕ → ℝ} (h : ∀ i ≤ N, 0 ≤ g i) : 0 ≤ draw N g :=
  sum_nonneg fun i hi => mul_nonneg (coin_nn _ _) (h i (Nat.le_of_lt_succ (mem_range.mp hi)))

lemma draw_mul (N : ℕ) (g : ℕ → ℝ) (v : ℝ) :
    draw N (fun i => g i * v) = draw N g * v := by simp only [draw,Finset.sum_mul,mul_assoc]

lemma draw_add (N : ℕ) (g h : ℕ → ℝ) :
    draw N (fun i => g i + h i) = draw N g + draw N h := by simp only [draw,mul_add,sum_add_distrib]

lemma draw_square (N : ℕ) (f : ℕ → ℝ) :
    (draw N f)^2 ≤ draw N (fun i => f i^2) := by
  have ht : ∀ i ≤ N, f i * (2*draw N f) ≤ f i^2 + (draw N f)^2 := by
    intro i _
    linarith only [sq_nonneg (f i - draw N f)]
  have h := draw_le ht
  rw [draw_mul,draw_add,draw_const] at h
  linarith only [h]

lemma draw_fourth (N : ℕ) (f : ℕ → ℝ) :
    (draw N f)^4 ≤ draw N (fun i => f i^4) := by
  have h := (pow_le_pow_left₀ (sq_nonneg _) (draw_square N f) 2).trans
    (draw_square N (fun i => f i^2))
  simpa only [← pow_mul,show 2*2 = 4 from rfl] using h

lemma half_count (r : ℕ) :
    (∑ i ∈ range (r+1), C (2*r+1) i) = (2:ℝ)^(2*r) := by
  have hh := coin_sum (2*r+1)
  simp only [coin, ← Finset.sum_div] at hh
  rw [div_eq_iff (by positivity : (2:ℝ)^(2*r+1) ≠ 0), one_mul] at hh
  have he : (∑ i ∈ range (r+1), C (2*r+1) (r+1+i)) =
      ∑ i ∈ range (r+1), C (2*r+1) i := by
    conv_rhs => rw [← sum_range_reflect (fun i => C (2*r+1) i) (r+1)]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    unfold C
    rw [← Nat.choose_symm (show r+1+i ≤ 2*r+1 by omega)]
    congr 2
    omega
  rw [show 2*r+1+1 = r+1+(r+1) by omega, sum_range_add,he,pow_succ] at hh
  linarith only [hh]

lemma count_product (N m i : ℕ) :
    coin N (m+i)*C (m+i) m = C (N-m) i * (C N m / 2^N) := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ)
    (Nat.choose_mul (n := N) (Nat.le_add_right m i))
  rw [Nat.add_sub_cancel_left,Nat.cast_mul,Nat.cast_mul] at h
  rw [coin]
  unfold C
  field_simp
  linarith only [h]

/-- The lower half of the subsets on 2(k-m)+1 of the free labels suffice. -/
theorem retained (hm : 2 ≤ m) (hk : m ≤ k) (hn : 2*k ≤ N+1) (hx : N ≤ 2*k+1) :
    C N m / 2^(2*m+1) ≤ draw N (saved m k) := by
  have hN : k ≤ N := by omega
  let r := k-m
  have hr : r+m=k := by unfold r;omega
  have ht : 2*r+1 ≤ N-m := by omega
  have hp : 0 ≤ C N m / 2^N := div_nonneg (Cnonneg ..) (by positivity)
  have hlo : C N m / 2^(2*m+1) ≤ (2:ℝ)^(2*r)*(C N m/2^N) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_comm _ (C N m),mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (show N ≤ 2*r+(2*m+1) by omega)) (Cnonneg ..)
  rw [← half_count, sum_mul] at hlo
  refine hlo.trans ?_
  unfold draw
  have hpos (i : ℕ) : 0 ≤ coin N i * saved m k i := by
    apply mul_nonneg (coin_nn N i)
    unfold saved
    split
    · exact Cnonneg ..
    exact le_rfl
  conv_rhs => rw [show N+1=m+(N-m+1) by omega, sum_range_add]
  refine le_add_of_nonneg_of_le (sum_nonneg fun i _ => hpos i) ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun i => coin N (m+i) * saved m k (m+i))
    (range_mono (show r+1 ≤ N-m+1 by omega))
    (fun i _ _ => hpos _))
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [saved,ite_eq_left (show m+i ≤ k by omega),count_product]
  apply mul_le_mul_of_nonneg_right _ hp
  unfold C
  exact_mod_cast Nat.choose_le_choose i ht

end SomeBounds.Decoupling.Adjacent
end
