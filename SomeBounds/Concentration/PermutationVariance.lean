import SomeBounds.Concentration.RandomTransposition
import SomeBounds.Concentration.PermutationComparison

/-!
# A variance estimate for the maximum of permutation sums

Apply the one-sided transposition inequality at the old maximizing test.
The diagonal terms cost four times the expected maximum square sum and
the crossed terms cost another four by averaging the ranks.
-/

open Finset Equiv
noncomputable section
namespace SomeBounds.PermutationSymmetrization
variable {n : ℕ}
local notation "G" => Equiv.Perm (Fin n)

def diagonal (A : Fin n → Fin n → ℝ) (σ : G) : ℝ := ∑ i, A i (σ i)

private lemma swap_diagonal (A : Fin n → Fin n → ℝ) (σ : G) (i j : Fin n) :
    diagonal A σ - diagonal A (σ * swap i j) =
      (A i (σ i) - A i (σ j)) + (A j (σ j) - A j (σ i)) := by
  by_cases hij : i = j
  · subst j; simp [show Equiv.refl (Fin n) = (1:G) from rfl]
  unfold diagonal
  rw [← sum_sub_distrib]
  have e (k : Fin n) : A k (σ k) - A k ((σ * swap i j) k) =
      (if k = i then A i (σ i) - A i (σ j) else 0) +
      (if k = j then A j (σ j) - A j (σ i) else 0) := by
    by_cases hi : k = i
    · subst k; simp [hij]
    by_cases hj : k = j
    · subst k; simp [hi]
    simp [hi, hj, swap_apply_of_ne_of_ne hi hj]
  simp only [e, sum_add_distrib]
  simp

private lemma four_sq (x a b c d : ℝ) (h : x ≤ (a - b) + (c - d)) :
    (max x 0)^2 ≤ 4 * ((a^2 + b^2) + (c^2 + d^2)) := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, sq, zero_mul]; positivity
  rw [max_eq_left hx]
  refine (pow_le_pow_left₀ hx h 2).trans ?_
  nlinarith [sq_nonneg (a+b), sq_nonneg (c+d), sq_nonneg ((a-b)-(c-d))]

private lemma old_test (f : G → ℝ) (σ : G) (A : Fin n → Fin n → ℝ)
    (h : ∀ τ, f σ - f τ ≤ diagonal A σ - diagonal A τ) :
    (∑ i, ∑ j, (max (f σ - f (σ * swap i j)) 0)^2) ≤
      8 * ((n:ℝ) * (∑ i, (A i (σ i))^2) + ∑ i, ∑ j, (A i j)^2) := by
  let B (i j : Fin n) := (A i (σ i))^2 + (A i (σ j))^2
  have e : ∑ i, ∑ j, B i j =
      (n:ℝ) * (∑ i, (A i (σ i))^2) + ∑ i, ∑ j, (A i j)^2 := by
    have hσ i : ∑ j, (A i (σ j))^2 = ∑ j, (A i j)^2 := Equiv.sum_comp σ fun j => (A i j)^2
    simp only [B, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      hσ, ← mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, 4 * (B i j + B j i) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      exact four_sq _ _ _ _ _ ((h (σ * swap i j)).trans_eq (swap_diagonal A σ i j))
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib]
      rw [sum_comm (f := fun i j => B j i), e]
      ring

variable {T : Type*} [Fintype T]

set_option maxHeartbeats 600000 in
/-- For each permutation, it suffices to have one maximizing test against
all competitors. No independence between the rows of the array is required. -/
theorem variance_max_sum (hn : 0 < n) (f : G → ℝ) (A : T → Fin n → Fin n → ℝ)
    (h : ∀ σ, ∃ t, ∀ τ, f σ - f τ ≤ diagonal (A t) σ - diagonal (A t) τ) :
    finiteMean (fun σ : G => (f σ - finiteMean f)^2) ≤
      8 * finiteMean (fun σ : G => ⨆ t, ∑ i, (A t i (σ i))^2) := by
  let E (σ : G) := ⨆ t, ∑ i, (A t i (σ i))^2
  have hE (t : T) (σ : G) : (∑ i, (A t i (σ i))^2) ≤ E σ :=
    le_ciSup (f := fun t => ∑ i, (A t i (σ i))^2) (Set.finite_range _).bddAbove t
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have cpos : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have cross (t : T) :
      (∑ i, ∑ j, (A t i j)^2) ≤ (n:ℝ) / Fintype.card G * ∑ σ, E σ := by
    have s := sum_le_sum (s := univ) fun σ _ => hE t σ
    rw [sum_comm] at s
    have e (i) := Coupling.perm_apply_sum hn i (fun j => (A t i j)^2)
    simp only [e, ← mul_sum] at s
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left s
      (show (0:ℝ) ≤ n / Fintype.card G by positivity))
    field_simp
  have b (σ : G) :
      (∑ i, ∑ j, (max (f σ - f (σ * swap i j)) 0)^2) ≤
        8 * ((n:ℝ) * E σ + (n:ℝ) / Fintype.card G * ∑ τ, E τ) := by
    obtain ⟨t, ht⟩ := h σ
    exact (old_test f σ _ ht).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hE t σ) npos.le) (cross t)) (by norm_num))
  have r := (RandomTransposition.poincare_positive f).trans (sum_le_sum fun σ _ => b σ)
  rw [Fintype.card_fin, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, ← mul_assoc (Fintype.card G : ℝ), mul_div_cancel₀ _ cpos.ne'] at r
  change (∑ σ, (f σ - finiteMean f)^2) / (Fintype.card G : ℝ) ≤
    8 * ((∑ σ, E σ) / (Fintype.card G : ℝ))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ cpos.le
  apply le_of_mul_le_mul_left _ npos
  unfold finiteMean
  linarith

end SomeBounds.PermutationSymmetrization
