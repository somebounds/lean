import SomeBounds.Concentration.Psi2Links
import SomeBounds.Discrepancy.SupportCosts

/-!
# One event for the costs of all links on adaptive supports

Outside the event of `GenericChaining.psi2_links_tail`, every link `h` at
every level `j` and every support `I` with `r = |I| ≥ 1` satisfy
`∑_{i ∈ I} X_{jhi}^2 ≤ L_{jh}^2 T`, where `T` is the slack of that theorem.
Taking square roots, using `L_{jh} ≥ 0`, gives `√(∑ X^2) ≤ L_{jh} √T`, and
`SupportCosts.level_cost_le` bounds `min(√(2^j), √r) √T`. So the event where
some cost exceeds `3 (1 + √s) L_{jh} √(2^j) √(r (1 + log (k / r)))` lies inside
the event of `psi2_links_tail`. No independence between links enters.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real

namespace GenericChaining

/-- Except on an event of probability at most `e^{-s}`, every link `h` at every
level `j` and every support `I` with `r = |I| ≥ 1` satisfy
`min(√(2^j), √r) √(∑_{i ∈ I} X_{jhi}^2) ≤ 3 (1 + √s) L_{jh} √(2^j) √(r (1 + log (k / r)))`. -/
theorem link_costs_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (H : ℕ → Type*) [∀ j, Fintype (H j)]
    (X : ∀ j, H j → Fin k → Ω → ℝ) (L : ∀ j, H j → ℝ) {s : ℝ}
    (hH : ∀ j, Fintype.card (H j) ≤ 2 ^ (2 ^ (j + 1) : ℕ))
    (hind : ∀ j h, iIndepFun (X j h) P) (hX : ∀ j h i, Measurable (X j h i))
    (hpsi : ∀ j h i, HasPsi2Bound P (X j h i) (L j h)) (hs : 0 ≤ s) :
    P.real {ω | ∃ (j : ℕ) (h : H j) (I : Finset (Fin k)), 1 ≤ I.card ∧
      3 * (1 + √s) * L j h * √((2 : ℝ) ^ j) *
          √((I.card : ℝ) * (1 + log ((k : ℝ) / I.card))) <
        min (√((2 : ℝ) ^ j)) (√(I.card : ℝ)) * √(∑ i ∈ I, X j h i ω ^ 2)} ≤
      exp (-s) := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (psi2_links_tail H X L hH hind hX hpsi hs)
  rintro ω ⟨j, h, I, hI, hlt⟩
  refine ⟨j, h, I, not_le.mp fun hle => hlt.not_ge ?_⟩
  -- The admissible scale is nonnegative, since `I` contains some coordinate.
  obtain ⟨i, -⟩ := card_pos.mp (show 0 < I.card by omega)
  have hL : 0 ≤ L j h := (hpsi j h i).1
  have hrk : I.card ≤ k := by
    simpa only [Fintype.card_fin] using card_le_univ I
  have hmin : 0 ≤ min (√((2 : ℝ) ^ j)) (√(I.card : ℝ)) :=
    le_min (sqrt_nonneg _) (sqrt_nonneg _)
  -- Undo the square on the norm, then apply the level cost bound.
  have hsq : √(∑ i ∈ I, X j h i ω ^ 2) ≤ L j h *
      √((I.card : ℝ) * log 2 + log (Nat.choose k I.card : ℝ) + s +
        ((I.card : ℝ) + j + 2 + (2 : ℝ) ^ (j + 1)) * log 2) := by
    refine (sqrt_le_sqrt hle).trans_eq ?_
    rw [sqrt_mul (sq_nonneg _), sqrt_sq hL]
  calc min (√((2 : ℝ) ^ j)) (√(I.card : ℝ)) * √(∑ i ∈ I, X j h i ω ^ 2)
      ≤ min (√((2 : ℝ) ^ j)) (√(I.card : ℝ)) * (L j h *
          √((I.card : ℝ) * log 2 + log (Nat.choose k I.card : ℝ) + s +
            ((I.card : ℝ) + j + 2 + (2 : ℝ) ^ (j + 1)) * log 2)) :=
        mul_le_mul_of_nonneg_left hsq hmin
    _ = L j h * (min (√((2 : ℝ) ^ j)) (√(I.card : ℝ)) *
          √((I.card : ℝ) * log 2 + log (Nat.choose k I.card : ℝ) + s +
            ((I.card : ℝ) + j + 2 + (2 : ℝ) ^ (j + 1)) * log 2)) := by ring
    _ ≤ L j h * (3 * (1 + √s) * √((2 : ℝ) ^ j) *
          √((I.card : ℝ) * (1 + log ((k : ℝ) / I.card)))) :=
        mul_le_mul_of_nonneg_left (SupportCosts.level_cost_le hI hrk hs) hL
    _ = 3 * (1 + √s) * L j h * √((2 : ℝ) ^ j) *
          √((I.card : ℝ) * (1 + log ((k : ℝ) / I.card))) := by ring

end GenericChaining
