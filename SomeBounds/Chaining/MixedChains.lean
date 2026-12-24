import SomeBounds.Chaining.GenericChaining.CommonChain
import SomeBounds.Chaining.MixedTail

/-!
# Mixed tails with separate admissible chains

Minimizing the combined error on each joint fiber costs a factor two.
Shifting the level multiplies either weight by at most two. Repeating
the root adds at most twice the original cost. Thus each of the two
new costs is at most six times the sum of the old costs.
-/

open MeasureTheory Finset Real
namespace GenericChaining

private lemma shifted_cost {c d : ℕ → ℝ} {B : ℝ}
    (hc : ∀ N, ∑ n ∈ range N, c n ≤ B)
    (hd : d 0 ≤ 2 * c 0)
    (hs : ∀ n, d (n+1) ≤ 4 * c n) (N : ℕ) :
    ∑ n ∈ range N, d n ≤ 6 * B := by
  cases N with
  | zero => simpa using hc 0
  | succ N =>
    rw [sum_range_succ']
    have h0 : c 0 ≤ B := by simpa using hc 1
    have ht : ∑ i ∈ range N, d (i+1) ≤ 4 * ∑ i ∈ range N, c i := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => hs i
    linarith only [ht, hd, h0, hc N]

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Finset E}

/-- The two metrics may use different representatives at every level.
Only the chaining term changes from `mixed_chaining_tail_dist`. -/
theorem mixed_chaining_tail_of_chains [IsProbabilityMeasure P] {M₂ M₁ : Type*}
    [PseudoMetricSpace M₂] [PseudoMetricSpace M₁] (ρ₂ : E → M₂) (ρ₁ : E → M₁)
    {π₂ π₁ : ℕ → E → E} (hp : Admissible T π₂) (hq : Admissible T π₁)
    {B₂ B₁ D₂ D₁ v : ℝ}
    (hc₂ : ∀ x ∈ T, ∀ N, ∑ n ∈ range N, weight n * dist (ρ₂ x) (ρ₂ (π₂ n x)) ≤ B₂)
    (hc₁ : ∀ x ∈ T, ∀ N, ∑ n ∈ range N, (2 : ℝ)^n * dist (ρ₁ x) (ρ₁ (π₁ n x)) ≤ B₁)
    {a : E} (ha : a ∈ T) (hD₂ : ∀ y ∈ T, dist (ρ₂ y) (ρ₂ a) ≤ D₂)
    (hD₁ : ∀ y ∈ T, dist (ρ₁ y) (ρ₁ a) ≤ D₁) (Z : E → Ω → ℝ)
    (hZ : ∀ x ∈ T, ∀ y ∈ T, ∀ s : ℝ, 0 ≤ s →
      P.real {ω | √s * dist (ρ₂ x) (ρ₂ y) + s * dist (ρ₁ x) (ρ₁ y) <
        |Z x ω - Z y ω|} ≤ 2 * exp (-s))
    (hv : 1 ≤ v) :
    P.real {ω | ∃ x ∈ T, 10 * (12 * (B₂ + B₁) + √v * D₂ + v * D₁) < |Z x ω - Z a ω|} ≤
      2 * exp (-v) := by
  obtain ⟨r, hr, root, h⟩ := hp.common hq ρ₂ ρ₁ weight (fun n => (2 : ℝ)^n)
    (fun n => (weight_pos n).le) (fun n => by positivity)
  let c (x : E) (n : ℕ) := weight n * dist (ρ₂ x) (ρ₂ (π₂ n x)) +
    (2 : ℝ)^n * dist (ρ₁ x) (ρ₁ (π₁ n x))
  have hc (x : E) (hx : x ∈ T) (N : ℕ) : ∑ n ∈ range N, c x n ≤ B₂ + B₁ := by
    unfold c
    rw [sum_add_distrib]
    exact add_le_add (hc₂ x hx N) (hc₁ x hx N)
  rw [show 12 * (B₂ + B₁) = 6 * (B₂ + B₁) + 6 * (B₂ + B₁) by ring]
  refine mixed_chaining_tail_dist ρ₂ ρ₁ hr ?_ ?_ ha hD₂ hD₁ Z hZ hv
  · intro x hx N
    have h₂ (n : ℕ) : weight n * dist (ρ₂ x) (ρ₂ (r (n+1) x)) ≤ 2 * c x n :=
      (le_add_of_nonneg_right (mul_nonneg (by positivity) dist_nonneg)).trans (h n x hx).2.2
    refine shifted_cost (hc x hx) ?_ ?_ N
    · rw [root]
      exact h₂ 0
    · intro n
      linarith only [h₂ n, mul_le_mul_of_nonneg_right (weight_step n).2
        (dist_nonneg (x := ρ₂ x) (y := ρ₂ (r (n+1) x)))]
  · intro x hx N
    have h₁ (n : ℕ) : (2 : ℝ)^n * dist (ρ₁ x) (ρ₁ (r (n+1) x)) ≤ 2 * c x n :=
      (le_add_of_nonneg_left (mul_nonneg (weight_pos n).le dist_nonneg)).trans (h n x hx).2.2
    refine shifted_cost (hc x hx) ?_ ?_ N
    · rw [root]
      exact h₁ 0
    · intro n
      rw [pow_succ]
      linarith only [h₁ n]

end GenericChaining
