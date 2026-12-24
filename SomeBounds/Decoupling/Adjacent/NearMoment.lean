import SomeBounds.Decoupling.Adjacent.NearCount

/-!
# Fourth moments on the two middle levels of an odd list
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.Adjacent
open Rectangular StrictWindow Packing OutsideWindow UniformTail

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

lemma rise_middle {f : Finset I → ℝ} (hf : Consistent m f) (hm : 1 ≤ m)
    (hj : m ≤ j) (hn : 2*(j+1) ≤ Fintype.card I + 1) :
    moment j 2 f ≤ moment (j+1) 2 f := by
  have he := energy_step hf hm hj (by omega)
  have hh : (j:ℝ)+1 ≤ (Fintype.card I:ℝ)-j := by
    have : (j:ℝ)+1+j ≤ Fintype.card I := by exact_mod_cast show j+1+j ≤ Fintype.card I by omega
    linarith
  have h : 0 < (j:ℝ)+1-m := by
    have : (m:ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hw : ((Fintype.card I:ℝ)-j)*energy j f ≤ ((j:ℝ)+1)*energy (j+1) f := by
    apply le_of_mul_le_mul_left _ h
    have hr := mul_nonneg (sub_nonneg.mpr hh)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (energy_nonneg j f))
    linarith only [hr,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (j:ℝ)+1)]
  have h1 : j+1 ≤ Fintype.card I := by omega
  have h0 : j ≤ Fintype.card I := by omega
  rw [second_eq,second_eq,div_le_div_iff₀ (Cpos h0) (Cpos h1)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (j:ℝ)+1)
  rw [mul_assoc _ (C _ (j+1)),Cstep h0]
  linarith only [mul_le_mul_of_nonneg_left hw (Cnonneg (Fintype.card I) j)]

lemma rise_middle_many {f : Finset I → ℝ} (hf : Consistent m f) (hm : 1 ≤ m)
    (hj : m ≤ j) (hjk : j ≤ k) (hn : 2*k ≤ Fintype.card I + 1) :
    moment j 2 f ≤ moment k 2 f := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (rise_middle hf hm (hj.trans hk) hn)

theorem all_second {f : Finset I → ℝ} (hf : Consistent m f) (hm : 1 ≤ m)
    (hk : m ≤ k) (hn : 2*k ≤ Fintype.card I + 1) (j : ℕ) (hj : j ≤ Fintype.card I) :
    moment j 2 f ≤ C (Fintype.card I) m^2 * moment k 2 (scaled m f) := by
  have hc : ∀ l ≤ Fintype.card I, C l m ^ 2 ≤ C (Fintype.card I) m ^ 2 := by
    intro l hl
    apply pow_le_pow_left₀ (Cnonneg ..)
    unfold C
    exact_mod_cast Nat.choose_le_choose m hl
  have hp := moment_nn (show Even 2 by decide) k (scaled m f)
  by_cases h : j < m
  · rw [to_scale hf,lowC h]
    simpa using mul_nonneg (sq_nonneg (C (Fintype.card I) m)) hp
  rcases le_total k j with le|le
  · rw [to_scale hf]
    exact mul_le_mul (hc j hj) (scaled_mono hf (Or.inl rfl) hk le hj)
      (moment_nn (by decide) _ _) (sq_nonneg _)
  refine (rise_middle_many hf hm (by omega) le hn).trans ?_
  rw [to_scale hf]
  exact mul_le_mul_of_nonneg_right (hc k (by omega)) hp

def factor (m : ℕ) := ((2:ℝ)^(2*m+1))^4 * ((3:ℝ)^m)^2

lemma factor_pos (m : ℕ) : 0 < factor m := by unfold factor; positivity

lemma lower_fourth {f : Finset I → ℝ} (hf : Consistent m f) (hm : 2 ≤ m) (hk : m ≤ k)
    (hn : 2*k ≤ Fintype.card I + 1) (hx : Fintype.card I ≤ 2*k+1) :
    (C (Fintype.card I) m / 2^(2*m+1))^4 * moment k 4 (scaled m f) ≤
      draw (Fintype.card I) (fun j => moment j 4 f) := by
  have hh := draw_le (N := Fintype.card I) (fun i _ => every_fourth hf (show k ≤ Fintype.card I by omega) i)
  rw [draw_mul] at hh
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (moment_nn (by decide) _ _)) hh
  have hz := Cnonneg (Fintype.card I) m
  exact (pow_le_pow_left₀ (by positivity) (retained hm hk hn hx) 4).trans (draw_fourth ..)

lemma upper_second {f : Finset I → ℝ} (hf : Consistent m f) (hm : 1 ≤ m)
    (hk : m ≤ k) (hn : 2*k ≤ Fintype.card I + 1) :
    draw (Fintype.card I) (fun j => moment j 2 f) ≤
      C (Fintype.card I) m^2 * moment k 2 (scaled m f) :=
  (draw_le (g := fun _ => _) (all_second hf hm hk hn)).trans_eq (draw_const ..)

lemma cancel_factor {a x y : ℝ} (ha : 0 < a)
    (h : (a/2^(2*m+1))^4 * y ≤ (3^m*(a^2*x))^2) : y ≤ factor m * x^2 := by
  have he : (a/2^(2*m+1))^4 * (2^(2*m+1))^4 = a^4 := by
    rw [← mul_pow,div_mul_cancel₀ _ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (a/2^(2*m+1))^4 by positivity)
  refine h.trans_eq ?_
  unfold factor
  conv_rhs => rw [← mul_assoc,← mul_assoc,he]
  ring

theorem middle_fourth (w : (Fin m ↪ I) → ℝ) (hm : 2 ≤ m) (hk : m ≤ k)
    (hn : 2*k ≤ Fintype.card I + 1) (hx : Fintype.card I ≤ 2*k+1) :
    moment k 4 (fun A => ordinary A w) ≤ factor m * (moment k 2 (fun A => ordinary A w))^2 := by
  have hf := ordinary_consistent w
  have ho := lower_fourth hf hm hk hn hx
  have hp := upper_second hf (by omega) hk hn
  have hh := (ho.trans (cube_bound w)).trans
    (pow_le_pow_left₀ (mul_nonneg (by positivity)
      (draw_nn fun _ _ => moment_nn (by decide) _ _))
      (mul_le_mul_of_nonneg_left hp (by positivity)) 2)
  have hy := cancel_factor (Cpos (show m ≤ Fintype.card I by omega)) hh
  rw [to_scale hf,to_scale hf]
  refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_
  ring

end SomeBounds.Decoupling.Adjacent
end
