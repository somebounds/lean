import SomeBounds.Decoupling.TableTransfer.TInduct
import SomeBounds.Decoupling.TableTransfer.GaussResult

/-!
# Weighted unit vectors on the support and their Euclidean coordinates
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTransfer
open GaussianMeasure GaussianLipConcen
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth FixedRow


variable {Y : Type*} [Fintype Y] {n : ℕ} {k : Y → Fin n}
  {m : Y → ℝ} (hm : ∀ y, 0 ≤ m y)

def extend (k : Y → Fin n) (m f : Y → ℝ) : Contraction.Point n :=
  WithLp.toLp 2 (Function.extend k (fun y => √(m y) * f y) (fun _ => 0))

def pull (k : Y → Fin n) (m : Y → ℝ) (v : Contraction.Point n) (y : Y) :=
  v (k y) / √(m y)

include hm

omit [Fintype Y] in
lemma pull_mul (v : Contraction.Point n) (y : Y) :
    m y * pull k m v y = √(m y) * v (k y) := by
  rcases (hm y).eq_or_lt with h|h
  · simp [← h,pull]
  have hp := Real.sqrt_pos.mpr h
  rw [pull,← mul_div_assoc,div_eq_iff hp.ne']
  nlinarith only [congrArg (fun t => t * v (k y)) (Real.sq_sqrt (hm y))]

omit [Fintype Y] in
lemma extend_mul (hi : Function.Injective k) (f : Y → ℝ) (y : Y) :
    m y * f y = √(m y) * extend k m f (k y) := by
  simp [extend,hi.extend_apply,← mul_assoc,Real.mul_self_sqrt (hm y)]

omit hm [Fintype Y] in
lemma norm_sum (v : Contraction.Point n) : ‖v‖ ^ 2 = ∑ j, (v j)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]

lemma extend_unit (hi : Function.Injective k) {f : Y → ℝ} (hu : ∑ y, m y * f y ^ 2 ≤ 1) :
    ‖extend k m f‖ ≤ 1 := by
  suffices ‖extend k m f‖ ^ 2 ≤ 1 by nlinarith
  rw [norm_sum,← sum_subset (subset_univ (univ.image k)) (f := fun j => (extend k m f j)^2)
    (fun j _ hj => ?_),sum_image hi.injOn]
  · refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) hu
    simp [extend,hi.extend_apply,mul_pow,Real.sq_sqrt (hm y)]
  have hh : ¬∃ y, k y = j := by simpa using hj
  simp [extend,hh]

lemma pull_unit (hi : Function.Injective k) {v : Contraction.Point n} (hu : ‖v‖ ≤ 1) :
    ∑ y, m y * pull k m v y ^ 2 ≤ 1 := by
  have he := pow_le_one₀ (norm_nonneg _) hu (n := 2)
  rw [norm_sum] at he
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image k))
    (fun j _ _ => sq_nonneg (v j))).trans he)
  rw [sum_image hi.injOn]
  refine sum_le_sum fun y _ => ?_
  rcases (hm y).eq_or_lt with h|h
  · simpa [← h] using sq_nonneg (v (k y))
  rw [pull,div_pow,Real.sq_sqrt (hm y),mul_div_cancel₀ _ h.ne']

end SomeBounds.Decoupling.TableTransfer
end
