import SomeBounds.Decoupling.UniformTail.UArrange
import SomeBounds.Decoupling.UniformTail.UBudget

/-!
# A single cutoff for every choice of sample sizes
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

universe u v w
variable {m b r d N : ℕ} {D : Fin m → Type u} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    {S : Type v} {H : Type w} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → ℝ)
    {t q : ℝ}

lemma covered (hm : 2 ≤ m) (hb : m ≤ b) (ht : 0 < t)
    (hg : ∀ l, Measurable (h l)) (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hd : (∑ i, Fintype.card (D i)) = d) (hp : 1 ≤ d) (hq : q ≤ eta m)
    (htail : ∀ k, b < k → k ≤ b+d → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m * q := by
  have hf : fits D b q := by
    rcases lt_or_ge b d with hl|hl
    · exact short_fit hm hb hd hl hq
    exact long_fit hm hb hd hp hl hq
  obtain ⟨β,n,hβ,hn,hl,hr⟩ := hf
  rw [hd] at hβ
  have h₁ := htail _ (Nat.lt_add_of_pos_right hp) le_rfl
  have h₂ := both ν hg ht (by omega : b ≤ 16*(b+d)) (by omega) hβ h₁
  have h₃ := (prob_nn ν h t _).trans h₁
  have h₄ := room_gap hr
  refine packed_cutoff ν h (by omega) ht (near le_rfl fun i =>
    Nat.lt_add_of_pos_right (Fintype.card_pos (α := D i))) hs
    (by linarith [gap_pos m] : β < 1) (sides_balls ν h h₂) n hn
    (ceiling_paid h₄ h₃ hq) (ceiling_le m)
    (total_price (fun a ha => (hn a ha).1) hl hr) h₃ ?_
  rw [hd]
  exact htail

/-- The cutoff eta, positive by eta_pos, depends only on the order. -/
theorem uniform_tail (hm : 2 ≤ m) (ht : 0 < t)
    (hg : ∀ l, Measurable (h l)) (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hq : q ≤ eta m)
    (htail : ∀ k, b < k → k ≤ b+∑ i, Fintype.card (D i) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m * q := by
  have hd : 0 < ∑ i, Fintype.card (D i) := by
    let i : Fin m := ⟨0,by omega⟩
    exact lt_of_lt_of_le (Fintype.card_pos (α := D i))
      (single_le_sum (f := fun i => Fintype.card (D i)) (fun _ _ => Nat.zero_le _) (mem_univ _))
  rcases le_or_gt m b with hb|hb
  · exact covered ν h hm hb ht hg hs rfl hd hq htail
  have hp := (prob_nn ν h t _).trans (htail _ (Nat.lt_add_of_pos_right hd) le_rfl)
  refine one_sided_initial ν h b (by omega) ht hs ?_ hp htail
  let : IsEmpty (Fin m ↪ Fin b) := ⟨fun i => hb.not_ge (by
    simpa using Fintype.card_le_of_injective i i.injective)⟩
  intro l
  simp [sumOn,show ¬ t < 0 by linarith,show ¬ (0:ℝ) < -t by linarith]

end SomeBounds.Decoupling.UniformTail
end
