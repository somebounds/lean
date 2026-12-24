import SomeBounds.Decoupling.ProductDraws

/-! The exponential comparison with the factor two in the argument. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval Finset
open scoped ENNReal

namespace SomeBounds.Decoupling.Products
open Tangent

variable {Ω E : Type*} {m : MeasurableSpace Ω} [mE : MeasurableSpace E]
  {P : Measure Ω} {ℱ : Filtration ℕ m} {d : ℕ → Ω → E} {F : ℕ → Ω → I → E}

def laplace (t : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (t * ∑ i ∈ range n, X i ω))

lemma laplace_eq (t : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (∏ i ∈ range n, ENNReal.ofReal (Real.exp (t * X i ω))) = laplace t X n ω := by
  unfold laplace
  rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

lemma laplace_half (t : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    laplace (2*t) X n ω ^ (1/2 : ℝ) = laplace t X n ω := by
  unfold laplace
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),← Real.exp_mul]
  congr 2
  ring

variable [IsProbabilityMeasure P]

theorem exponential (h : ∀ i, Draw P (ℱ i) (d i) (F i))
    (hd : ∀ i, Measurable[ℱ (i+1)] (d i))
    {f : ℕ → E → ℝ} (hf : ∀ i, Measurable (f i)) (t : ℝ) (n : ℕ) :
    (∫⁻ ω, laplace t (fun i => f i ∘ d i) n ω ∂P) ≤
      (∫⁻ z, laplace (2*t) (fun i => f i ∘ copy F i) n z ∂P.prod uniforms) ^ (1/2 : ℝ) := by
  let g := fun i x => ENNReal.ofReal (Real.exp (2*t*f i x))
  have hg (i) : Measurable (g i) := ((hf i).const_mul (2*t)).exp.ennreal_ofReal
  have hx (ω) : prefixProduct (fun i => g i ∘ d i) n ω ^ (1/2 : ℝ) =
      laplace t (fun i => f i ∘ d i) n ω := by
    rw [← laplace_half t (fun i => f i ∘ d i) n ω,
      ← laplace_eq (2*t) (fun i => f i ∘ d i) n ω]
    rfl
  have hy (z) : prefixProduct (fun i => g i ∘ copy F i) n z =
      laplace (2*t) (fun i => f i ∘ copy F i) n z :=
    laplace_eq (2*t) (fun i => f i ∘ copy F i) n z
  simpa only [hx,hy] using split_product h hd hg n

theorem exists_exponential [StandardBorelSpace E] [Nonempty E]
    (hd : ∀ i, Measurable[ℱ (i+1)] (d i)) :
    ∃ F : ℕ → Ω → I → E, (∀ i, Draw P (ℱ i) (d i) (F i)) ∧
      ∀ f : ℕ → E → ℝ, (∀ i, Measurable (f i)) → ∀ t : ℝ, ∀ n : ℕ,
        (∫⁻ ω, laplace t (fun i => f i ∘ d i) n ω ∂P) ≤
          (∫⁻ z, laplace (2*t) (fun i => f i ∘ copy F i) n z ∂P.prod uniforms) ^ (1/2 : ℝ) := by
  obtain ⟨F,hF,_⟩ := construct (P := P) hd
  exact ⟨F,hF,fun _ hf => exponential hF hd hf⟩

end SomeBounds.Decoupling.Products
end
