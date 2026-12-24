import SomeBounds.Discrepancy.LinkCosts

/-!
# Adaptive costs over a sequence of supports

The exceptional set of `GenericChaining.link_costs_tail` does not depend on
any later choice. Outside it, every link on every support of size at least one
has cost at most `3 (1 + √s) √(2^j) L_{jh} A_r`, where
`A_r = √(r (1 + log (k / r)))`. So the supports, the number of rounds and the
links used in each round may all depend on the outcome. Within a round the
weights `√(2^j) L_{jh}` sum to at most `B`, which bounds the round by
`3 (1 + √s) B A_{r_i}`. Across rounds the supports shrink by the factor `3/4`,
and `SupportCosts.sum_rate_le_nat` bounds `∑ A_{r_i}` by `24 A_{r_0}`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real

namespace GenericChaining

/-- One exceptional set of probability at most `e^{-s}` serves every
outcome-dependent choice of rounds `n`, supports `I_i` that shrink by the factor
`3/4`, and finite sets `A_i` of links whose weights `√(2^j) L_{jh}` sum to at
most `B` in each round. -/
theorem adaptive_costs_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (H : ℕ → Type*) [∀ j, Fintype (H j)]
    (X : ∀ j, H j → Fin k → Ω → ℝ) (L : ∀ j, H j → ℝ) {s : ℝ}
    (hH : ∀ j, Fintype.card (H j) ≤ 2 ^ (2 ^ (j + 1) : ℕ))
    (hind : ∀ j h, iIndepFun (X j h) P) (hX : ∀ j h i, Measurable (X j h i))
    (hpsi : ∀ j h i, HasPsi2Bound P (X j h i) (L j h)) (hs : 0 ≤ s) :
    ∃ E : Set Ω, P.real E ≤ exp (-s) ∧ ∀ ω ∉ E,
      ∀ (n : ℕ) (I : ℕ → Finset (Fin k)) (A : ℕ → Finset (Σ j, H j)) (B : ℝ),
        (∀ i < n, 1 ≤ (I i).card) →
        (∀ i, i + 1 < n → 4 * (I (i + 1)).card ≤ 3 * (I i).card) → 0 ≤ B →
        (∀ i < n, ∑ p ∈ A i, √((2 : ℝ) ^ p.1) * L p.1 p.2 ≤ B) →
        ∑ i ∈ range n, ∑ p ∈ A i,
            min (√((2 : ℝ) ^ p.1)) (√((I i).card : ℝ)) * √(∑ l ∈ I i, X p.1 p.2 l ω ^ 2) ≤
          72 * (1 + √s) * B * √(((I 0).card : ℝ) * (1 + log ((k : ℝ) / (I 0).card))) := by
  refine ⟨_, link_costs_tail H X L hH hind hX hpsi hs, fun ω hω n I A B hpos hdec hB hA => ?_⟩
  -- Outside the exceptional set every link on every nonempty support obeys its cost bound.
  have hcost (j : ℕ) (h : H j) (J : Finset (Fin k)) (hJ : 1 ≤ J.card) :
      min (√((2 : ℝ) ^ j)) (√(J.card : ℝ)) * √(∑ l ∈ J, X j h l ω ^ 2) ≤
        3 * (1 + √s) * L j h * √((2 : ℝ) ^ j) *
          √((J.card : ℝ) * (1 + log ((k : ℝ) / J.card))) :=
    not_lt.mp fun hlt => hω ⟨j, h, J, hJ, hlt⟩
  -- One round costs at most `3 (1 + √s) B A_{r_i}`.
  have hround (i : ℕ) (hi : i < n) :
      ∑ p ∈ A i, min (√((2 : ℝ) ^ p.1)) (√((I i).card : ℝ)) *
          √(∑ l ∈ I i, X p.1 p.2 l ω ^ 2) ≤
        3 * (1 + √s) * B * √(((I i).card : ℝ) * (1 + log ((k : ℝ) / (I i).card))) := by
    calc ∑ p ∈ A i, min (√((2 : ℝ) ^ p.1)) (√((I i).card : ℝ)) *
            √(∑ l ∈ I i, X p.1 p.2 l ω ^ 2)
        ≤ ∑ p ∈ A i, 3 * (1 + √s) * L p.1 p.2 * √((2 : ℝ) ^ p.1) *
            √(((I i).card : ℝ) * (1 + log ((k : ℝ) / (I i).card))) :=
          sum_le_sum fun p _ => hcost p.1 p.2 (I i) (hpos i hi)
      _ = 3 * (1 + √s) * √(((I i).card : ℝ) * (1 + log ((k : ℝ) / (I i).card))) *
            ∑ p ∈ A i, √((2 : ℝ) ^ p.1) * L p.1 p.2 := by
          rw [mul_sum]
          exact sum_congr rfl fun p _ => by ring
      _ ≤ 3 * (1 + √s) * √(((I i).card : ℝ) * (1 + log ((k : ℝ) / (I i).card))) * B :=
          mul_le_mul_of_nonneg_left (hA i hi) (by positivity)
      _ = 3 * (1 + √s) * B * √(((I i).card : ℝ) * (1 + log ((k : ℝ) / (I i).card))) := by
          ring
  -- Across rounds the factor `24` is paid once.
  have hk : (I 0).card ≤ k := by
    simpa only [Fintype.card_fin] using card_le_univ (I 0)
  have hc : 0 ≤ 3 * (1 + √s) * B := mul_nonneg (by positivity) hB
  calc ∑ i ∈ range n, ∑ p ∈ A i,
          min (√((2 : ℝ) ^ p.1)) (√((I i).card : ℝ)) * √(∑ l ∈ I i, X p.1 p.2 l ω ^ 2)
      ≤ ∑ i ∈ range n,
          3 * (1 + √s) * B * √(((I i).card : ℝ) * (1 + log ((k : ℝ) / (I i).card))) :=
        sum_le_sum fun i hi => hround i (mem_range.mp hi)
    _ = 3 * (1 + √s) * B *
          ∑ i ∈ range n, √(((I i).card : ℝ) * (1 + log ((k : ℝ) / (I i).card))) := by
        rw [mul_sum]
    _ ≤ 3 * (1 + √s) * B *
          (24 * √(((I 0).card : ℝ) * (1 + log ((k : ℝ) / (I 0).card)))) :=
        mul_le_mul_of_nonneg_left
          (SupportCosts.sum_rate_le_nat (r := fun i => (I i).card) hpos hk hdec) hc
    _ = 72 * (1 + √s) * B * √(((I 0).card : ℝ) * (1 + log ((k : ℝ) / (I 0).card))) := by
        ring

end GenericChaining
