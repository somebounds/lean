import SomeBounds.Decoupling.Adjacent.NearNext

/-!
# The probability comparison at the original threshold
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.Adjacent
open Rectangular StrictWindow Packing OutsideWindow UniformTail

universe u v w
variable {m b r d N : ℕ} {D : Fin m → Type u} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    {S : Type v} {H : Type w} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → ℝ)
    {t q : ℝ}

lemma factor_eval (m : ℕ) : factor m = 16 * (2304:ℝ)^m := by
  rw [factor,pow_add,pow_one,mul_pow,← pow_mul,← pow_mul,
    show 2*m*4 = 8*m by omega,show m*2 = 2*m by omega,pow_mul,pow_mul (3:ℝ)]
  rw [show (2304:ℝ) = 2^8*3^2 by norm_num,mul_pow]
  ring

lemma constant (m : ℕ) : 2^m / fraction m = 64 * (4608:ℝ)^m := by
  rw [fraction,factor_eval,one_div,div_inv_eq_mul,show (4608:ℝ) = 2*2304 by norm_num,mul_pow]
  ring

theorem every_threshold (hm : 2 ≤ m) (ht : 0 < t) (hg : ∀ l, Measurable (h l))
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (htail : ∀ k, b < k → k ≤ b+∑ i, Fintype.card (D i) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 64 * 4608^m * q := by
  let k := b+1
  have hd : 0 < ∑ i, Fintype.card (D i) := by
    let i : Fin m := ⟨0,by omega⟩
    exact lt_of_lt_of_le (Fintype.card_pos (α := D i))
      (single_le_sum (f := fun i => Fintype.card (D i)) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hq : prob ν h t k ≤ q := htail _ (Nat.lt_succ_self b) (Nat.add_le_add_left hd b)
  have hl := prob_nn ν h t k
  have h₁ := (next_and_choices (D := D) (b := b) ν h hm ht hg hs).trans
    (bound_sum ν h ht (near le_rfl fun i =>
      Nat.lt_add_of_pos_right (Fintype.card_pos (α := D i))) (hl.trans hq) htail)
  have hp : rect ν h t D ≤ 1 := measureReal_le_one
  have h₂ : prob ν h t k * rect ν h t D ≤ q :=
    (mul_le_of_le_one_right hl hp).trans hq
  rw [← constant,div_mul_eq_mul_div,le_div_iff₀ (fraction_pos m)]
  unfold k at h₂
  linarith only [h₁,h₂]

end SomeBounds.Decoupling.Adjacent
end
