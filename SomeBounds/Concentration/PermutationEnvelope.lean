import SomeBounds.Concentration.PermutationMixture

/-!
# Variance for maxima indexed by independent rows and a uniform permutation

The same square envelope pays both conditional variances. Neither the shifts
in the process nor the reference centers in the envelope depend on the ranks.
-/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace SomeBounds.PermutationSymmetrization
open IndependentProcesses
variable {T : Type*} [Fintype T] [Nonempty T] {n : ℕ}
local notation "G" => Equiv.Perm (Fin n)

lemma variance_rank_average (hn : 0 < n) (A : T → Fin n → Fin n → ℝ) (c : T → Fin n → ℝ) :
    let f := fun σ : G => ⨆ t, Pn fun i => A t i (σ i)
    let q := fun σ : G => ⨆ t, Pn fun i => (A t i (σ i) - c t i) ^ 2
    finiteMean (fun σ => (f σ - finiteMean f)^2) ≤ 8 / n * finiteMean q := by
  intro f q
  let B (t : T) (i j : Fin n) := (A t i j - c t i) / (n : ℝ)
  have hd t σ : diagonal (B t) σ = Pn (fun i => A t i (σ i)) - Pn (c t) := by
    unfold diagonal B Pn
    rw [← sum_div, sum_sub_distrib, sub_div]
  have h : ∀ σ, ∃ t, ∀ τ, f σ - f τ ≤ diagonal (B t) σ - diagonal (B t) τ := by
    intro σ
    obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := fun t => Pn fun i => A t i (σ i))
    refine ⟨t, fun τ => ?_⟩
    rw [hd, hd, sub_sub_sub_cancel_right, ht]
    exact sub_le_sub_left (le_ciSup (f := fun t => Pn fun i => A t i (τ i))
      (Set.finite_range _).bddAbove t) _
  refine (variance_max_sum hn f B h).trans ?_
  have e (σ : G) : (⨆ t, ∑ i, (B t i (σ i))^2) ≤ q σ / n := by
    refine ciSup_le fun t => ?_
    have v : (∑ i, B t i (σ i) ^ 2) = Pn (fun i => (A t i (σ i) - c t i)^2) / n := by
      simp only [B, Pn, div_pow, ← sum_div]
      ring
    rw [v]
    exact div_le_div_of_nonneg_right
      (le_ciSup (f := fun t => Pn fun i => (A t i (σ i) - c t i)^2)
        (Set.finite_range _).bddAbove t) (by positivity)
  refine (mul_le_mul_of_nonneg_left (finiteMean_mono e) (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  unfold finiteMean
  rw [← sum_div]
  ring

theorem variance_random_rows {R : Type*} [MeasurableSpace R] (hn : 0 < n)
    (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (A : T → Fin n → Fin n → R → ℝ) (c : T → Fin n → ℝ)
    (hm : ∀ t i j, Measurable (A t i j))
    (hQ : ∀ σ : G, Integrable (squareMax (fun t i => A t i (σ i)) c) (Measure.pi P)) :
    let f := fun σ : G => processMax (fun t i => A t i (σ i))
    let q := fun σ : G => squareMax (fun t i => A t i (σ i)) c
    finiteMean (fun σ => ∫ x, f σ x ^ 2 ∂Measure.pi P) -
        (finiteMean fun σ => ∫ x, f σ x ∂Measure.pi P)^2 ≤
      12 / n * finiteMean (fun σ => ∫ x, q σ x ∂Measure.pi P) := by
  intro f q
  have cst : 12 / (n : ℝ) = 4 / n + 8 / n := by ring
  rw [cst]
  exact variance_mixture f q _ _ (fun σ => processMax_memLp _ c (fun t i => hm t i _) (hQ σ))
    hQ (fun σ => independent_max_variance P _ c (fun t i => hm t i _) (hQ σ))
    (fun x => variance_rank_average hn (fun t i j => A t i j (x i)) c)

end SomeBounds.PermutationSymmetrization
