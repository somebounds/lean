import SomeBounds.Decoupling.TableTransfer.GLength

/-!
# One term in the multilinear expansion of a Gaussian perturbation
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen


structure Part (I : Type*) where
  j : ℕ
  rows : ℕ
  cols : ℕ
  picks : Fin cols → Finset I
  inj : Function.Injective picks
  degree : ∀ i, (picks i).card = j
  coeff : Fin rows → Fin cols → ℝ

variable {I : Type*} [Fintype I] (B : Part I) {s H q U : ℝ}

/-- A proper subset leaves a small slice fixed. Only the term using all
axes need use U, and that term has degree at least two. -/
def Price (q U s : ℝ) : Prop :=
  (1 ≤ B.j ∧ q * frobenius B.coeff ≤ q^B.j * (s*U)) ∨
  (2 ≤ B.j ∧ q * frobenius B.coeff ≤ q^B.j * U)

def value (s H q : ℝ) (z : I → ℝ) :=
  (s/(H*q))^B.j * lengthG B.picks B.coeff z

lemma value_int : Integrable (value B s H q) (cloud I) :=
  (length_int _ _).const_mul _

lemma value_even (z : I → ℝ) : value B s H q (-z) = value B s H q z := by
  rw [value,value,length_even _ _ B.degree]

lemma value_meas : Measurable (value B s H q) :=
  measurable_const.mul (length_meas _ _)

lemma value_nn (hs : 0 < s) (hH : 1 ≤ H) (hq : 0 < q) (z : I → ℝ) :
    0 ≤ value B s H q z := by
  unfold value lengthG
  positivity

lemma value_mean (hs : 0 < s) (hs' : s ≤ 1) (hH : 1 ≤ H) (hq : 0 < q)
    (hu : 0 < U) (hp : Price B q U s) :
    (∫ z, value B s H q z ∂cloud I) ≤ s^2*U/(H*q) := by
  have h : 0 < H := zero_lt_one.trans_le hH
  have h1 : s/H ≤ 1 := (div_le_one h).mpr (hs'.trans hH)
  have h2 : s/H ≤ s := div_le_self hs.le hH
  have h3 : 0 ≤ s/H := by positivity
  unfold value
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (length_mean B.picks B.coeff B.inj)
    (show 0 ≤ (s/(H*q))^B.j by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ hq
  rw [mul_left_comm]
  have hx : (s/(H*q))^B.j * q^B.j = (s/H)^B.j := by
    rw [← mul_pow,← div_div,div_mul_cancel₀ _ hq.ne']
  rcases hp with ⟨hj,hb⟩ | ⟨hj,hb⟩
  · refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (s/(H*q))^B.j)).trans ?_
    rw [← mul_assoc,hx]
    refine (mul_le_mul_of_nonneg_right (pow_le_of_le_one h3 h1 (by omega : B.j ≠ 0))
      (by positivity : 0 ≤ s*U)).trans_eq ?_
    field_simp
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (s/(H*q))^B.j)).trans ?_
  rw [← mul_assoc,hx]
  have hh := pow_le_pow_of_le_one h3 h1 hj
  rw [pow_two] at hh
  refine (mul_le_mul_of_nonneg_right
    (hh.trans (mul_le_mul_of_nonneg_left h2 h3)) hu.le).trans_eq ?_
  field_simp

end SomeBounds.Decoupling.Contraction
end
