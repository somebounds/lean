import SomeBounds.Vendor.SLT.EfronStein
import SomeBounds.Concentration.ReplacementPair

open MeasureTheory ProbabilityTheory
namespace PositiveReplacement

variable {Z : Type*} [MeasurableSpace Z] {n : ℕ}

/-- Replacing one coordinate of the sample by a fresh independent draw
preserves its law. Remove the original coordinate, then insert the fresh one. -/
theorem replacement_preserves_rows (Q : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (Q i)] (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → Z) × Z => Function.update p.1 i p.2)
      ((Measure.pi Q).prod (Q i)) (Measure.pi Q) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    let split := measurePreserving_piFinSuccAbove Q i
    have drop : MeasurePreserving (fun w : Fin (k+1) → Z => i.removeNth w) (Measure.pi Q) (Measure.pi (fun j => Q (i.succAbove j))) :=
      measurePreserving_snd.comp split
    have fresh := split.symm.comp (((MeasurePreserving.id (Q i)).prod drop).comp Measure.measurePreserving_swap)
    convert fresh using 1
    ext p j
    change Function.update p.1 i p.2 j = i.insertNth p.2 (i.removeNth p.1) j
    rw [Fin.insertNth_removeNth]



/-- With all other coordinates fixed, compare two independent draws from Q i.
Averaging over the product law gives the paper's positive-part replacement cost. -/
private theorem conditional_residual_eq_replacement {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (Q : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (Q i)] (X : (Fin n → Z) → ℝ)
    (hX : MemLp X 2 (Measure.pi Q)) (i : Fin n) :
    (∫ x, (X x - condExpExceptCoord (μs := Q) i X x)^2 ∂Measure.pi Q) =
      ∫ p : (Fin n → Z) × Z, (max (X p.1 - X (Function.update p.1 i p.2)) 0)^2
        ∂((Measure.pi Q).prod (Q i)) := by
  let μ := Measure.pi Q
  let ν := Q i
  let f := fun (x : Fin n → Z) (y : Z) => X (Function.update x i y)
  let K := fun p : (Fin n → Z) × Z => (max (X p.1 - f p.1 p.2) 0)^2
  let G := fun x => ∫ y, K (x,y) ∂ν
  have fresh : MemLp (fun p : (Fin n → Z) × Z => f p.1 p.2) 2 (μ.prod ν) :=
    hX.comp_measurePreserving (replacement_preserves_rows Q i)
  have old : MemLp (fun p : (Fin n → Z) × Z => X p.1) 2 (μ.prod ν) := hX.comp_fst ν
  have hK : Integrable K (μ.prod ν) :=
    ((old.sub fresh).sup (memLp_const (0 : ℝ))).integrable_sq
  have slices : ∀ᵐ x ∂μ, MemLp (f x) 2 ν := by
    filter_upwards [fresh.aestronglyMeasurable.prodMk_left, fresh.integrable_sq.prod_right_ae]
      with x hm hs
    exact (memLp_two_iff_integrable_sq hm).2 hs
  rw [expectation_sq_diff_eq_expectation_condVar X i (hX.integrable one_le_two)
    ((hX.sub (memLp_condExpExceptCoord i X hX)).integrable_sq)]
  calc
    _ = ∫ x, condExpExceptCoord (μs := Q) i G x ∂μ := by
      apply integral_congr_ae
      filter_upwards [slices] with x hx
      change (∫ y, (f x y - ∫ z, f x z ∂ν)^2 ∂ν) =
        ∫ y, G (Function.update x i y) ∂ν
      rw [← variance_eq_integral hx.aemeasurable, variance_eq_positive_pair ν _ hx]
      have hpair : Integrable (fun p : Z × Z => (max (f x p.1 - f x p.2) 0)^2) (ν.prod ν) :=
        (((hx.comp_fst ν).sub (hx.comp_snd ν)).sup (memLp_const (0 : ℝ))).integrable_sq
      rw [integral_prod _ hpair]
      simp only [G, K, f, Function.update_idem]
    _ = ∫ x, G x ∂μ := condExpExceptCoord_expectation i G hK.integral_prod_left
    _ = _ := (integral_prod K hK).symm

/-- Boucheron–Lugosi–Massart, Theorem 3.1, for independent coordinates with different laws. -/
theorem variance_le (Q : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (Q i)]
    (X : (Fin n → Z) → ℝ) (hX : MemLp X 2 (Measure.pi Q)) :
    variance X (Measure.pi Q) ≤ ∑ i,
      ∫ p : (Fin n → Z) × Z, (max (X p.1 - X (Function.update p.1 i p.2)) 0)^2
        ∂((Measure.pi Q).prod (Q i)) := by
  exact (efronStein (μs := Q) X hX).trans_eq
    (Finset.sum_congr rfl fun i _ => conditional_residual_eq_replacement Q X hX i)

/-- The same replacement bound on a product of independent coordinate pairs. -/
theorem variance_le_paired (Q : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (Q i)]
    (X : (Fin n → Z) → ℝ) (hX : MemLp X 2 (Measure.pi Q)) :
    variance X (Measure.pi Q) ≤ ∑ i, ∫ q : Fin n → Z × Z,
      (max (X (fun j ↦ (q j).1) - X (Function.update (fun j ↦ (q j).1) i (q i).2)) 0)^2
      ∂Measure.pi (fun j ↦ (Q j).prod (Q j)) := by
  apply (variance_le Q X hX).trans_eq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let μ := Measure.pi Q
  let K := fun p : (Fin n → Z) × Z ↦
    (max (X p.1 - X (Function.update p.1 i p.2)) 0)^2
  have hK : Integrable K (μ.prod (Q i)) :=
    (((hX.comp_fst (Q i)).sub (hX.comp_measurePreserving
      (replacement_preserves_rows Q i))).sup (memLp_const (0 : ℝ))).integrable_sq
  have mp := (((MeasurePreserving.id μ).prod (measurePreserving_eval Q i)).comp
    (measurePreserving_arrowProdEquivProdArrow Z Z (Fin n) Q Q))
  have hm := hK.aestronglyMeasurable
  rw [← mp.map_eq] at hm
  calc
    ∫ p, K p ∂(μ.prod (Q i)) = ∫ p, K p ∂_ := congrArg (fun ν ↦ ∫ p, K p ∂ν) mp.map_eq.symm
    _ = _ := integral_map mp.measurable.aemeasurable hm

end PositiveReplacement
