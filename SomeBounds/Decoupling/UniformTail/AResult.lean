import SomeBounds.Decoupling.UniformTail.APoint

/-!
# An unrestricted comparison with the original threshold
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.WholeRange
open Rectangular StrictWindow Packing OutsideWindow UniformTail

universe u v w
variable {m b r d N : ℕ} {D : Fin m → Type u} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    {S : Type v} {H : Type w} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → ℝ)
    {t q : ℝ}

lemma constant (m : ℕ) : 2^m / c m = (2:ℝ)^(65*m+2) := by
  rw [c,B,one_div,div_inv_eq_mul,pow_add,show 65*m = m+64*m by omega,pow_add]
  ring

theorem every_threshold (hm : 2 ≤ m) (ht : 0 < t) (hg : ∀ l, Measurable (h l))
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (htail : ∀ k, b < k → k ≤ b+∑ i, Fintype.card (D i) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^(65*m+2) * q := by
  let k := b+∑ i, Fintype.card (D i)
  have hd : 0 < ∑ i, Fintype.card (D i) := by
    let i : Fin m := ⟨0,by omega⟩
    exact lt_of_lt_of_le (Fintype.card_pos (α := D i))
      (single_le_sum (f := fun i => Fintype.card (D i)) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hq : prob ν h t k ≤ q := htail _ (Nat.lt_add_of_pos_right hd) le_rfl
  have hl := prob_nn ν h t k
  have h₁ := (individual_sizes (D := D) (b := b) ν h hm ht hg hs).trans
    (bound_sum ν h ht (near le_rfl fun i =>
      Nat.lt_add_of_pos_right (Fintype.card_pos (α := D i))) (hl.trans hq) htail)
  have hp : rect ν h t D ≤ 1 := measureReal_le_one
  have h₂ : prob ν h t k * rect ν h t D ≤ q :=
    (mul_le_of_le_one_right hl hp).trans hq
  rw [← constant,div_mul_eq_mul_div,le_div_iff₀ (c_pos m)]
  unfold k at h₂
  linarith only [h₁,h₂]

end SomeBounds.Decoupling.WholeRange
end
