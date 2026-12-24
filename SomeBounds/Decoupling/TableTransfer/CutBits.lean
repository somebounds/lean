import SomeBounds.Decoupling.TableTransfer.ProjMax

/-!
# A Hilbert space estimate for a matrix of independent signs
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth


variable {L A U : Type*} [Fintype L] [Fintype A] [Fintype U]

lemma bit_mul (c : ℝ) (G : (L → A → Bool) → ℝ) :
    bitMean (fun ζ => c * G ζ) = c * bitMean G := by
  simp only [bitMean,mul_expect]

lemma bit_sum {Z : Type*} (s : Finset Z) (G : Z → (L → A → Bool) → ℝ) :
    bitMean (fun ζ => ∑ k ∈ s, G k ζ) = ∑ k ∈ s, bitMean (G k) := by
  simp only [bitMean,expect_sum_comm]

lemma bit_instances {X : Type*} (f : X → ℝ) {s t : Fintype X} :
    (𝔼 x ∈ @univ X s, f x) = 𝔼 x ∈ @univ X t, f x := by
  rw [Subsingleton.elim s t]

lemma bit_square (v : L → A → ℝ) :
    bitMean (fun ζ => (∑ i, dot (v i) (ζ i))^2) = ∑ i, energy (v i) := by
  let e : (L × A → Bool) ≃ (L → A → Bool) := Equiv.curry L A Bool
  let g := fun ζ : L → A → Bool => (∑ i, dot (v i) (ζ i))^2
  have h : (𝔼 ζ, g (e ζ)) = 𝔼 ζ, g ζ := Fintype.expect_equiv e _ _ (fun _ => rfl)
  have he := (moments univ (fun a : L × A => v a.1 a.2)).1
  simp only [partialSum,Fintype.sum_prod_type] at he
  refine h.symm.trans ((bit_instances (fun ζ => g (e ζ)) (t :=
    @Pi.instFintype (L × A) (fun _ => Bool) (fun a b => Classical.propDecidable (a = b))
      inferInstance (fun _ => inferInstance))).trans ?_)
  exact he

lemma bit_root (G : (L → A → Bool) → ℝ) (hn : ∀ ζ, 0 ≤ G ζ) :
    bitMean (fun ζ => √(G ζ)) ≤ √(bitMean G) := by
  let b := bitMean (fun ζ => √(G ζ))
  have h : bitMean (fun ζ => 2*b*√(G ζ)) ≤ bitMean (fun ζ => G ζ + b^2) :=
    expect_le_expect fun ζ _ => by nlinarith [sq_nonneg (√(G ζ) - b),Real.sq_sqrt (hn ζ)]
  rw [bit_mul,show bitMean (fun ζ => G ζ + b^2) = bitMean G + b^2 by
    simp only [bitMean,expect_add_distrib,Fintype.expect_const]] at h
  apply Real.le_sqrt_of_sq_le
  change 2*b*b ≤ _ at h
  change b^2 ≤ _
  linarith

lemma bit_hilbert (w : U → ℝ) (hw : ∀ y, 0 ≤ w y) (v : U → L → A → ℝ) :
    bitMean (fun ζ => √(∑ y, w y * (∑ i, dot (v y i) (ζ i))^2)) ≤
      √(∑ y, w y * ∑ i, energy (v y i)) := by
  refine (bit_root _ (fun ζ => sum_nonneg fun y _ =>
    mul_nonneg (hw y) (sq_nonneg _))).trans_eq ?_
  rw [bit_sum univ (fun y ζ => w y * (∑ i, dot (v y i) (ζ i))^2)]
  simp only [bit_mul,bit_square]

end SomeBounds.Decoupling.FixedRow
end
