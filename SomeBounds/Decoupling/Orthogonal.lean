import SomeBounds.Decoupling.SignTransform

/-! The square function is the norm of a martingale whose increments have
exactly the lengths of the original increments. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal

namespace SomeBounds.Decoupling.Burkholder

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m} {M : ℕ → Ω → ℝ} {p : ℝ} {n : ℕ}

abbrev SeqSpace := lp (fun _ : ℕ ↦ ℝ) 2

def basisVec (i : ℕ) : SeqSpace := lp.single 2 i 1

def orthogonalDiff (M : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :=
  (M (i+1) ω - M i ω) • basisVec i

def orthogonalPath (M : ℕ → Ω → ℝ) := partialSums (orthogonalDiff M)

def variation (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ range n, (M (i+1) ω - M i ω)^2

def squareFn (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := √(variation M n ω)

lemma orthogonal_single (M : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    orthogonalDiff M i ω = lp.single 2 i (M (i+1) ω - M i ω) := by
  unfold orthogonalDiff basisVec
  rw [← lp.single_smul,smul_eq_mul,mul_one]

lemma lengths (M : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    ‖orthogonalDiff M i ω‖ = ‖M (i+1) ω - M i ω‖ := by
  rw [orthogonal_single,lp.norm_single (by norm_num : (0:ℝ≥0∞) < 2)]

lemma equal_steps (M : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    ‖orthogonalPath M (i+1) ω - orthogonalPath M i ω‖ = ‖M (i+1) ω - M i ω‖ := by
  unfold orthogonalPath
  rw [← Pi.sub_apply,step_eq,lengths]

lemma norm_orthogonal (M : ℕ → Ω → ℝ) (n : ℕ) :
    (fun ω ↦ ‖orthogonalPath M n ω‖) = squareFn M n := by
  funext ω
  have h := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 2)
    (by norm_num) (fun i ↦ M (i+1) ω - M i ω) (range n)
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] at h
  rw [orthogonalPath,partialSums,Finset.sum_apply,squareFn,variation,← h,Real.sqrt_sq (norm_nonneg _)]
  exact congrArg (fun x : SeqSpace ↦ ‖x‖) (Finset.sum_congr rfl fun i _ ↦ orthogonal_single M i ω)

lemma orthogonal_martingale (hM : Martingale M ℱ μ) :
    Martingale (orthogonalPath M) ℱ μ := by
  have hd (i : ℕ) := (hM.integrable (i+1)).sub (hM.integrable i)
  have hm (i : ℕ) : StronglyMeasurable[ℱ (i+1)] (orthogonalDiff M i) :=
    ((hM.stronglyMeasurable _).sub ((hM.stronglyMeasurable i).mono
      (ℱ.mono i.le_succ))).smul stronglyMeasurable_const
  have hi (i : ℕ) : Integrable (orthogonalDiff M i) μ :=
    (hd i).mono ((hm i).mono (ℱ.le _)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (lengths M i ω).le)
  refine partial_martingale hm hi fun i ↦ ?_
  have e := condExp_smul_of_aestronglyMeasurable_right (m := ℱ i)
    (g := fun _ ↦ basisVec i) (hd i) (hi i) aestronglyMeasurable_const
  refine e.trans ?_
  filter_upwards [cond_diff hM i] with ω h
  simp [h]

theorem square_terminal (hp : 1 < p) (hM : Martingale M ℱ μ)
    (hm : M 0 =ᵐ[μ] 0) (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    MemLp (squareFn M n) (ENNReal.ofReal p) μ ∧
    lpNorm (squareFn M n) (ENNReal.ofReal p) μ ≤ ratio p * lpNorm (M n) (ENNReal.ofReal p) μ ∧
    lpNorm (M n) (ENNReal.ofReal p) μ ≤ ratio p * lpNorm (squareFn M n) (ENNReal.ofReal p) μ := by
  have hY := orthogonal_martingale hM
  have hz : orthogonalPath M 0 =ᵐ[μ] 0 := by simp [orthogonalPath, partialSums]
  have a := differential hp hM hY hm hz (fun i _ ↦
    ae_of_all _ fun ω ↦ (equal_steps M i ω).le) hL
  have b := differential hp hY hM hz hm (fun i _ ↦
    ae_of_all _ fun ω ↦ (equal_steps M i ω).ge) a.1
  rw [← norm_orthogonal,lpNorm_norm a.1.aestronglyMeasurable]
  exact ⟨a.1.norm,a.2,b.2⟩

end SomeBounds.Decoupling.Burkholder
end
