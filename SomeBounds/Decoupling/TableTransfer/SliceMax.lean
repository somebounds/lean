import SomeBounds.Decoupling.TableTransfer.SliceLaws

/-!
# Coefficients for bounded real kernels

Take the supremum of the finite operator norms over all measurable
grids. Boundedness ensures these suprema are finite. The crude
envelope used to show finiteness does not enter the final estimate.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails

open FiniteCells
variable {D C S : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  {ds : List D} {n : ℕ} {p R : ℝ} {ν : D → Fin n → Measure S}
  [∀ j i, IsProbabilityMeasure (ν j i)] {g : (D → Fin n) → (D → S) → ℝ}
  {u : D → Fin n → S → C} {a : Index D → ℝ}

variable {M : ℝ}

omit [Fintype C] in
lemma cell_bound (P : D → Measure S) [∀ j, IsProbabilityMeasure (P j)] (q : D → S → C)
    (v : (D → S) → ℝ) (z : D → C) (hm : 0 ≤ M) (hv : ∀ᵐ x ∂Measure.pi P, ‖v x‖ ≤ M) :
    ‖FiniteCells.average P q v z‖ ≤ M := by
  unfold FiniteCells.average
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  have he := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top (Measure.pi P) (cell q z))
    (ae_restrict_of_ae hv)
  refine (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr measureReal_nonneg)).trans ?_
  rcases (measureReal_nonneg (μ := Measure.pi P) (s := cell q z)).eq_or_lt with h | h
  · rw [← h,inv_zero,zero_mul]; exact hm
  rw [mul_left_comm,inv_mul_cancel₀ h.ne',mul_one]

omit [Fintype D] in
lemma weight_total (P : Marginals D (Fin n) C) (I : Finset D) :
    ∑ x, weight P I x = (n : ℝ)^I.card := by
  have he (d : I) : (∑ a : Fin n × C, P.mass d a.1 a.2) = (n : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [P.total]
  unfold BlockTests.weight
  rw [← Fintype.prod_sum (fun (d : I) (a : Fin n × C) => P.mass d a.1 a.2)]
  simp only [he,prod_const,card_univ,Fintype.card_coe]

omit [Fintype D] in
lemma section_envelope (P : Marginals D (Fin n) C) (I : Finset D)
    (v : Choices I (Fin n) C → ℝ) (hv : ∀ x, ‖v x‖ ≤ M) :
    energy P I v ≤ (n : ℝ)^I.card * M^2 := by
  rw [← weight_total P I,Finset.sum_mul]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (weight_nn P I x)
  have h := pow_le_pow_left₀ (norm_nonneg _) (hv x) 2
  rwa [Real.norm_eq_abs,sq_abs] at h

def Uniform (ν : D → Fin n → Measure S) (g : (D → Fin n) → (D → S) → ℝ) (M : ℝ) :=
  ∀ l, ∀ᵐ x ∂Measure.pi (laws ν l), ‖g l x‖ ≤ M

lemma grid_envelope (H : Kernels ν g 2) (hm : 0 ≤ M) (hv : Uniform ν g M)
    (Q : Questions S) (i : Index D) :
    gridA H Q i ≤ √((n : ℝ)^i.1.card * M^2) := by
  have ht (z : D → Fin n × Answers Q) : ‖table ν (questions D Q) g z‖ ≤ M := by
    have hl : ∀ j, IsProbabilityMeasure (laws ν (Prod.fst ∘ z) j) :=
      fun j => inferInstanceAs (IsProbabilityMeasure (ν j (z j).1))
    exact cell_bound _ _ _ _ hm (hv _)
  refine Real.iSup_le (fun x => ?_) (Real.sqrt_nonneg _)
  exact (operator_le _ i.2 _).trans (Real.sqrt_le_sqrt (section_envelope _ _ _ fun _ => ht _))

def envelope (H : Kernels ν g 2) (i : Index D) := ⨆ Q, gridA H Q i

theorem grid_le (H : Kernels ν g 2) (hm : 0 ≤ M) (hv : Uniform ν g M) (Q : Questions S)
    (i : Index D) : gridA H Q i ≤ envelope H i := by
  refine le_ciSup (f := fun Q => gridA H Q i) ⟨√((n : ℝ)^i.1.card * M^2),?_⟩ Q
  rintro _ ⟨q,rfl⟩
  exact grid_envelope H hm hv q i

theorem bounded_kernels (H : Kernels ν g 2) (hv : Uniform ν g M) (p : ℝ) (_ : 2 ≤ p) :
    Kernels ν g p := by
  refine ⟨H.measurable,?_,H.zero⟩
  intro l
  have hl : ∀ j, IsProbabilityMeasure (laws ν l j) :=
    fun j => inferInstanceAs (IsProbabilityMeasure (ν j (l j)))
  exact MemLp.of_bound (H.measurable l).aestronglyMeasurable M (hv l)

variable [Nonempty D] (H : Kernels ν g 2)

theorem bounded_two (hd : Fintype.card D ≤ 2) (hm : 0 ≤ M) (hv : Uniform ν g M) :
    Bound (rows ν) (original g) (multiplier D (constant D 1)) (terms (univ : Finset D))
      (envelope H) (exponent univ) :=
  two_bound (bounded_kernels H hv) hd (grid_le H hm hv)

theorem bounded_two_tail (hd : Fintype.card D ≤ 2) (hm : 0 ≤ M) (hv : Uniform ν g M)
    {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (hmin : ∀ i ∈ terms (univ : Finset D), envelope H i = 0 ∨
      r ≤ (t / envelope H i) ^ (2 / ((i.2.parts.card : ℝ) + 2 * (univ \ i.1).card))) :
    (rows ν).real {X | t ≤ ‖original g X‖} ≤
      Real.exp (2 - r / (cost (multiplier D (constant D 1)) (terms (univ : Finset D)))^2) :=
  two_tail (bounded_kernels H hv) hd (grid_le H hm hv) ht hr hmin


end SomeBounds.Decoupling.ScalarSections
end
