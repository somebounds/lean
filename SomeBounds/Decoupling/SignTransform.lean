import SomeBounds.Decoupling.Subordination

/-! Predictable scalar contractions of Hilbert martingale differences. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal

namespace SomeBounds.Decoupling.Burkholder
variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {M D : ℕ → Ω → E}

def partialSums (D : ℕ → Ω → E) (n : ℕ) := ∑ i ∈ range n, D i

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma step_eq (D : ℕ → Ω → E) (i : ℕ) :
    partialSums D (i+1) - partialSums D i = D i := by
  simp [partialSums,sum_range_succ]

lemma partial_martingale (ha : ∀ i, StronglyMeasurable[ℱ (i+1)] (D i))
    (hi : ∀ i, Integrable (D i) μ) (hc : ∀ i, μ[D i | ℱ i] =ᵐ[μ] 0) :
    Martingale (partialSums D) ℱ μ := by
  refine martingale_of_condExp_sub_eq_zero_nat ?_ ?_ ?_
  · intro n
    induction n with
    | zero =>
      simp [partialSums]
      exact stronglyMeasurable_const
    | succ n ih =>
      rw [show partialSums D (n+1) = partialSums D n + D n from sum_range_succ D n]
      exact (ih.mono (ℱ.mono n.le_succ)).add (ha n)
  · exact fun n ↦ integrable_finsetSum' _ fun i _ ↦ hi i
  · intro i
    rw [step_eq]
    exact hc i

def contracted (ξ : ℕ → Ω → ℝ) (M : ℕ → Ω → E) (i : ℕ) :=
  ξ i • (M (i+1) - M i)

variable {ξ : ℕ → Ω → ℝ}

omit [CompleteSpace E] [IsFiniteMeasure μ] in
lemma contraction (hb : ∀ i, ∀ᵐ ω ∂μ, |ξ i ω| ≤ 1) (M : ℕ → Ω → E) (i : ℕ) :
    ∀ᵐ ω ∂μ, ‖contracted ξ M i ω‖ ≤ ‖M (i+1) ω - M i ω‖ := by
  filter_upwards [hb i] with ω h
  rw [contracted,Pi.smul_apply',norm_smul,Real.norm_eq_abs,Pi.sub_apply]
  exact mul_le_of_le_one_left (norm_nonneg _) h

lemma transform (hM : Martingale M ℱ μ) (ha : ∀ i, StronglyMeasurable[ℱ i] (ξ i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, |ξ i ω| ≤ 1) :
    Martingale (partialSums (contracted ξ M)) ℱ μ := by
  have hm (i : ℕ) : StronglyMeasurable[ℱ (i+1)] (contracted ξ M i) :=
    ((ha i).mono (ℱ.mono i.le_succ)).smul ((hM.stronglyMeasurable _).sub
      ((hM.stronglyMeasurable i).mono (ℱ.mono i.le_succ)))
  have hi (i) := (hM.integrable (i+1)).sub (hM.integrable i)
  have hj (i) : Integrable (contracted ξ M i) μ :=
    (hi i).mono ((hm i).mono (ℱ.le _)).aestronglyMeasurable (contraction hb M i)
  refine partial_martingale hm hj fun i ↦ ?_
  have he := condExp_smul_of_aestronglyMeasurable_left (ha i).aestronglyMeasurable
    (hj i) (hi i)
  refine he.trans ?_
  filter_upwards [cond_diff hM i] with ω hω
  simp [hω]

/-- The multiplier may be any predictable scalar in the closed unit interval
around zero, in particular a sign chosen from the past. -/
theorem predictable {p : ℝ} {n : ℕ} (hp : 1 < p) (hM : Martingale M ℱ μ)
    (hm : M 0 =ᵐ[μ] 0) (ha : ∀ i, StronglyMeasurable[ℱ i] (ξ i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, |ξ i ω| ≤ 1) (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    lpNorm (partialSums (contracted ξ M) n) (ENNReal.ofReal p) μ ≤
      max (p-1) (p-1)⁻¹ * lpNorm (M n) (ENNReal.ofReal p) μ := by
  have hN := transform hM ha hb
  have hz : partialSums (contracted ξ M) 0 =ᵐ[μ] 0 := by simp [partialSums]
  have hs : Subordinate μ M (partialSums (contracted ξ M)) n := by
    intro i _
    simpa only [← Pi.sub_apply,step_eq] using contraction hb M i
  exact (differential hp hM hN hm hz hs hL).2

end SomeBounds.Decoupling.Burkholder
end
