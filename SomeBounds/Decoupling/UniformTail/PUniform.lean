import SomeBounds.Decoupling.UniformTail.PStrict

/-!
# A common number of disjoint copies and the two-copy test
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Packing
open Rectangular StrictWindow

variable {m b r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {S H E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → E)

variable {β u t q : ℝ} {n₀ : ℕ}

lemma fits_all (D : Fin m → Type*) [∀ j, Fintype (D j)] (hr : 1 ≤ r)
    (hfit : (r - 1) * (∑ j, Fintype.card (D j)) ≤ b) : Copies D b (fun _ => r) := by
  intro a _
  have ht : (used D a).card ≤ ∑ j, Fintype.card (D j) := by
    have h := size_eq (b := 0) (D := D) a
    simp only [size,Nat.zero_add] at h
    rw [← h]
    exact sum_le_sum_of_subset (filter_subset _ _)
  have hl := (Nat.mul_le_mul_left (r - 1) ht).trans hfit
  rw [Nat.sub_mul,one_mul] at hl
  exact ⟨hr,Nat.sub_le_iff_le_add.mp hl⟩

lemma same_price (m : ℕ) (r : ℕ) (u : ℝ) :
    (∑ _a ∈ rest m, price (2^m) r u) = (2^m-1) * price (2^m) r u := by
  rw [sum_const,nsmul_eq_mul,rest_card]

variable [NormedSpace ℝ E]

theorem uniform_cutoff (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β < 1) (hc : Balls ν h b t β) (hr : 1 ≤ r)
    (hfit : (r - 1) * (∑ j, Fintype.card (D j)) ≤ b)
    (hu : ((2:ℝ)^m - 1) * q ≤ (1 - β) * u) (hu' : u ≤ 1)
    (he : β * 2^m + (2^m-1) * price (2^m) r u ≤ 2^m)
    (hq : 0 ≤ q)
    (htail : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m * q :=
  packed_cutoff ν h hm ht hb hs hβ hc _ (fits_all D hr hfit) hu hu'
    (by rw [same_price]; exact he) hq htail

lemma two_cost {K : ℝ} (hk : 3 ≤ K) (hl : 0 ≤ β) (hb : β < 1)
    (hc : K * (K-1)^2 * q ≤ (1-β) * (K+1-2*K*β)) :
    ∃ u : ℝ, (K-1) * q ≤ (1-β) * u ∧ u ≤ 1 ∧
      β*K + (K-1) * price K 2 u ≤ K := by
  let u := (K-1) * q / (1-β)
  have hn := sub_pos.mpr hb
  have he : (K-1)*q = (1-β)*u := (mul_div_cancel₀ _ hn.ne').symm
  have hu : K*(K-1)*u ≤ K+1-2*K*β := by
    apply le_of_mul_le_mul_left _ hn
    calc
      _ = K*(K-1)*((1-β)*u) := by ring
      _ ≤ _ := by rw [← he]; linarith only [hc]
  have hu' : u ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < K*(K-1) by nlinarith)
    nlinarith [mul_nonneg (show 0 ≤ K by linarith) hl]
  exact ⟨u,he.le,hu',by rw [price_two]; linarith only [hu]⟩

end SomeBounds.Decoupling.Packing
end
