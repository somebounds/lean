import SomeBounds.Decoupling.Adjacent.NearFit

/-!
# The printed factor for an enlarged range of ordinary probabilities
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

theorem both_sizes (hm : 2 ≤ m) (hb : m ≤ b) (ht : 0 < t)
    (hg : ∀ l, Measurable (h l))
    (hk : prob ν h t (b+d) ≤ (allowance m)^2 / B m)
    (hu : prob ν h t (b+1) ≤ fraction m/2) :
    Sides ν h b t (min (cost (16*(b+d)) m b (b+d) + allowance m) (1-fraction m/2)) := by
  have hh := strong_test (by omega : 1 ≤ m) hb (Nat.le_add_right b d)
    (by omega : 2*(b+d) ≤ 16*(b+d)) (by omega) (allowance_pos m)
    (by rw [mul_comm]; exact (le_div_iff₀ (Bpos m)).mp hk)
  have htop := both ν hg ht (by omega : b ≤ 16*(b+d)) (by omega) hh le_rfl
  have hfirst := sides_next ν h hm ht hg hu
  rw [show 1-fraction m+fraction m/2 = 1-fraction m/2 by ring] at hfirst
  intro l
  exact ⟨le_min (htop l).1 (hfirst l).1,le_min (htop l).2 (hfirst l).2⟩

theorem at_endpoints (hm : 2 ≤ m) (hb : m ≤ b) (ht : 0 < t)
    (hg : ∀ l, Measurable (h l)) (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hd : (∑ i, Fintype.card (D i)) = d) (hp : 1 ≤ d)
    (hk : prob ν h t (b+d) ≤ (allowance m)^2 / B m)
    (hu : prob ν h t (b+1) ≤ fraction m/2)
    (hq : q ≤ (allowance m)^2/((2:ℝ)^m)^2/(limitRows m))
    (htail : ∀ k, b < k → k ≤ b+d → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m * q := by
  let β := min (cost (16*(b+d)) m b (b+d) + allowance m) (1-fraction m/2)
  have hf : canPay D b β := by
    rcases lt_or_ge b d with hl|hl
    · exact few hm hb hd hl (min_le_left ..)
    exact enough hm hb hd hp hl (min_le_right ..) (min_le_left ..)
  obtain ⟨n,hn,hl,hr⟩ := hf
  have hsides := both_sizes ν h hm hb ht hg hk hu
  have hnq := (prob_nn ν h t _).trans (htail _ (Nat.lt_add_of_pos_right hp) le_rfl)
  have hroom := spaceFor_gap hr
  refine packed_cutoff ν h (by omega) ht (near le_rfl fun i =>
    Nat.lt_add_of_pos_right (Fintype.card_pos (α := D i))) hs
    (by linarith [allowance_pos m] : β < 1) (sides_balls ν h hsides) n hn
    (maxProb_paid hroom hnq hq) (maxProb_le m)
    (price_aggregate (fun a ha => (hn a ha).1) hl hr) hnq ?_
  rw [hd]
  exact htail

/-- The positive bound in cutoff_pos depends only on the order. -/
theorem sharp_tail (hm : 2 ≤ m) (ht : 0 < t)
    (hg : ∀ l, Measurable (h l)) (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hq : q ≤ cutoff m)
    (htail : ∀ k, b < k → k ≤ b+∑ i, Fintype.card (D i) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m * q := by
  have hd : 0 < ∑ i, Fintype.card (D i) := by
    let i : Fin m := ⟨0,by omega⟩
    exact lt_of_lt_of_le (Fintype.card_pos (α := D i))
      (single_le_sum (f := fun i => Fintype.card (D i)) (fun _ _ => Nat.zero_le _) (mem_univ _))
  rcases le_or_gt m b with hb|hb
  · refine at_endpoints ν h hm hb ht hg hs rfl hd ?_ ?_
      (hq.trans ((min_le_right ..).trans (min_le_right ..))) htail
    · exact (htail _ (Nat.lt_add_of_pos_right hd) le_rfl).trans (hq.trans (min_le_left ..))
    exact (htail _ (Nat.lt_succ_self b) (Nat.add_le_add_left hd b)).trans
      (hq.trans ((min_le_right ..).trans (min_le_left ..)))
  have hp := (prob_nn ν h t _).trans (htail _ (Nat.lt_add_of_pos_right hd) le_rfl)
  refine one_sided_initial ν h b (by omega) ht hs ?_ hp htail
  let : IsEmpty (Fin m ↪ Fin b) := ⟨fun i => hb.not_ge (by
    simpa using Fintype.card_le_of_injective i i.injective)⟩
  intro l
  simp [sumOn,show ¬ t < 0 by linarith,show ¬ (0:ℝ) < -t by linarith]

end SomeBounds.Decoupling.Adjacent
end
