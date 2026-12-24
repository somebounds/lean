import SomeBounds.Decoupling.UniformTail.ASides

/-!
# Keeping the individual tail probabilities at all nonempty choices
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

omit [IsProbabilityMeasure ν] in
lemma empty_sides (hb : b < m) (ht : 0 < t) {β : ℝ} (hβ : 0 ≤ β) :
    Sides ν h b t β := by
  let : IsEmpty (Fin m ↪ Fin b) := ⟨fun i => hb.not_ge (by
    simpa using Fintype.card_le_of_injective i i.injective)⟩
  intro l
  simp [sumOn,show ¬ t < 0 by linarith,show ¬ (0:ℝ) < -t by linarith,hβ]

omit [∀ j, Nonempty (D j)] in
theorem individual_sizes (hm : 2 ≤ m) (ht : 0 < t)
    (hg : ∀ l, Measurable (h l)) (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x) :
    (c m - prob ν h t (b+∑ i, Fintype.card (D i))) * rect ν h t D ≤
      ∑ a ∈ rest m, prob ν h t (size D b a) := by
  let k := b+∑ i, Fintype.card (D i)
  have hk : b ≤ k := Nat.le_add_right ..
  have hh := prob_nn ν h t k
  rcases le_total (prob ν h t k) (c m) with he|he
  · have hβ : 1-c m+prob ν h t k ≤ 1 := by linarith
    have hc : Sides ν h b t (1-c m+prob ν h t k) := by
      rcases le_or_gt m b with hb|hb
      · exact both ν hg ht (by omega : b ≤ 16*k) (by omega)
          (at_top hm hb hk hh he) le_rfl
      exact empty_sides ν h hb ht (by linarith [c_le m])
    have hd := directional (D := D) ν h (by omega) ht hs hβ (sides_balls ν h hc)
    rw [show 1-(1-c m+prob ν h t k) = c m-prob ν h t k by ring] at hd
    exact hd
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (rect_nn ν h t)).trans
    (sum_nonneg fun _ _ => prob_nn ν h t _)

end SomeBounds.Decoupling.WholeRange
end
