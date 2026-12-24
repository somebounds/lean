import SomeBounds.Decoupling.TableTransfer.WidthResult

/-!
# Second and fourth moments of a finite Rademacher sum
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

open SignContraction
variable {A : Type*} [Fintype A]

lemma avg_eq {X : Type*} [Fintype X] (σ : X ≃ X) (f : X → ℝ) :
    (𝔼 x, f (σ x)) = 𝔼 x, f x :=
  Fintype.expect_equiv σ _ _ fun _ => rfl

def toggle (i : A) : (A → Bool) ≃ (A → Bool) :=
  let f := fun e : A → Bool => Function.update e i (!e i)
  have hf : Function.Involutive f := by intro e; simp [f,Function.update_idem]
  ⟨f,f,hf,hf⟩

def partialSum (s : Finset A) (v : A → ℝ) (e : A → Bool) :=
  ∑ i ∈ s, sign (e i) * v i

def dot (v : A → ℝ) (e : A → Bool) := partialSum univ v e

def energy (v : A → ℝ) := ∑ i, (v i)^2

omit [Fintype A] in
lemma step (s : Finset A) (v : A → ℝ) (i : A) (hi : i ∉ s) (e : A → Bool) :
    partialSum (insert i s) v e = partialSum s v e + sign (e i) * v i ∧
    partialSum (insert i s) v (toggle i e) = partialSum s v e - sign (e i) * v i := by
  have hs : partialSum s v (toggle i e) = partialSum s v e := by
    refine sum_congr rfl fun j hj => ?_
    have hn : j ≠ i := fun h => hi (h ▸ hj)
    simp [toggle,Function.update_of_ne hn]
  have he : sign (toggle i e i) = -sign (e i) := by
    change sign (Function.update e i (!e i) i) = _
    rw [Function.update_self]
    cases e i <;> norm_num [sign]
  unfold partialSum at hs ⊢
  rw [sum_insert hi,sum_insert hi,he,hs]
  constructor <;> ring

lemma moments (s : Finset A) (v : A → ℝ) :
    (𝔼 e, (partialSum s v e)^2) = ∑ i ∈ s, (v i)^2 ∧
    (𝔼 e, (partialSum s v e)^4) ≤ 3 * (∑ i ∈ s, (v i)^2)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [partialSum]
  | @insert i s hi ih =>
    have double (k : ℕ) :
        2 * (𝔼 e, (partialSum (insert i s) v e)^k) =
        𝔼 e, ((partialSum (insert i s) v e)^k +
          (partialSum (insert i s) v (toggle i e))^k) := by
      rw [two_mul,Finset.expect_add_distrib]
      exact congrArg (_ + ·) (avg_eq (toggle i) (fun e => (partialSum (insert i s) v e)^k)).symm
    have h₂ (e : A → Bool) :
        (partialSum (insert i s) v e)^2 + (partialSum (insert i s) v (toggle i e))^2 =
          2 * (partialSum s v e)^2 + 2 * (v i)^2 := by
      rw [(step s v i hi e).1,(step s v i hi e).2]
      unfold sign
      split <;> ring
    have h₄ (e : A → Bool) :
        (partialSum (insert i s) v e)^4 + (partialSum (insert i s) v (toggle i e))^4 =
        2 * (partialSum s v e)^4 + (12 * (v i)^2) * (partialSum s v e)^2 + 2 * (v i)^4 := by
      rw [(step s v i hi e).1,(step s v i hi e).2]
      unfold sign
      split <;> ring
    rw [sum_insert hi]
    constructor
    · have h := double 2
      simp only [h₂,Finset.expect_add_distrib,← Finset.mul_expect,Fintype.expect_const,ih.1] at h
      linarith
    have h := double 4
    simp only [h₄,Finset.expect_add_distrib,← Finset.mul_expect,Fintype.expect_const,ih.1] at h
    linarith [ih.2,show 0 ≤ v i ^ 4 by positivity]

end SomeBounds.Decoupling.FixedRow
end
