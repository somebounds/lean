import SomeBounds.Decoupling.UniformTail.PUniform

/-!
# Explicit printed-constant criteria for real-valued kernel classes
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Packing
open Rectangular StrictWindow


variable {m b r n₀ : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {S H : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (h : H → (Fin m → S) → ℝ) {t β q : ℝ}

theorem two (hm : 2 ≤ m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hl : 0 ≤ β) (hβ : β < 1) (hc : Sides ν h b t β)
    (hf : (∑ j, Fintype.card (D j)) ≤ b)
    (he : 2^m * (2^m-1)^2 * q ≤ (1-β)*(2^m+1-2*2^m*β))
    (hq : 0 ≤ q)
    (htail : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m * q := by
  have hk : (3:ℝ) ≤ 2^m :=
    le_trans (show (3:ℝ) ≤ 2^2 by norm_num) (pow_le_pow_right₀ (by norm_num) hm)
  obtain ⟨u,hu,hu',hw⟩ := two_cost hk hl hβ he
  exact uniform_cutoff ν h (by omega) ht hb hs hβ (sides_balls ν h hc) (by decide : 1 ≤ 2)
    (by simpa using hf) hu hu' hw hq htail

theorem half (hm : 2 ≤ m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hc : Sides ν h b t (1/2))
    (hf : (∑ j, Fintype.card (D j)) ≤ b)
    (he : 2*2^m * (2^m-1)^2 * q ≤ 1) (hq : 0 ≤ q)
    (htail : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m * q :=
  two ν h hm ht hb hs (by norm_num) (by norm_num) hc hf (by linarith only [he]) hq htail

end SomeBounds.Decoupling.Packing
end
