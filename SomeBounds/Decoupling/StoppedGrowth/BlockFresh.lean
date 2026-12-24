import SomeBounds.Decoupling.StoppedGrowth.BlockIncreasing
import SomeBounds.Decoupling.StoppedGrowth.BlockTransfer

/-!
# One fresh block

Apply forward decoupling to all cutoffs together. The bound for the
maximum on independent rows includes the endpoint p = 1. It lets us
restore every tuple, including equal indices from different rows.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {m b : ℕ} {E : Type*} [MeasurableSpace E] {μ : Measure E}
  [IsProbabilityMeasure μ] {g : (Fin m → E) → ℝ} {p : ℝ}

def copiesMax (b : ℕ) (g : (Fin m → E) → ℝ) :=
  running choices (increasing m b) (term (Fin b) g) deadline (b+1)

lemma measurable_copies (b : ℕ) (hg : Kernel μ p g) : Measurable (copiesMax b g) := by
  have h := hg.terms (Fin b)
  let f := fun i => row (arrived choices (increasing m b) deadline i) (term (Fin b) g)
  have hm (i) : Measurable (f i) := Finset.measurable_fun_sum _ (fun k _ => h.meas k)
  suffices ∀ n, Measurable (record f n) from this (b+1)
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun x => max (record f n x) |f n x|)
    exact ih.max (continuous_abs.measurable.comp (hm n))

def freshConstant (m : ℕ) (p : ℝ) :=
  tailConstant m * (tailConstant m ^ p * maximumFactor m p)

lemma row_cost {J I : Type*} [Fintype J] [Fintype I] {v : (J → E) → ℝ}
    (hv : Kernel μ p v) (hp : 1 ≤ p) (hu : p ≤ 2)
    (s : Finset (J → I)) (time : J × I → ℕ) (n : ℕ) :
    peak (fun (_ : J) (_ : I) => μ) p choices s (term I v) time n ≤
      maximumFactor (Fintype.card J) p * moment (iid I μ) p (box I v) :=
  row_maximum (hv.terms I) hp hu (subset_univ s) (different J I) time n

lemma copies_cost (b : ℕ) (hg : Kernel μ p g) (hp : 1 ≤ p) (hu : p ≤ 2) :
    (∫⁻ x, ENNReal.ofReal (copiesMax b g x ^ p) ∂iid (Fin m) (iid (Fin b) μ)) ≤
    ENNReal.ofReal (maximumFactor m p * moment (iid (Fin b) μ) p (box (Fin b) g)) := by
  have h := hg.terms (Fin b)
  have hi : Integrable (fun x => copiesMax b g x ^ p) (iid (Fin m) (iid (Fin b) μ)) :=
    running_int h hp (increasing m b) deadline (b+1)
  have hn (x) : 0 ≤ copiesMax b g x ^ p := Real.rpow_nonneg (record_nonneg _ _ _) _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  apply ENNReal.ofReal_le_ofReal
  have ht := row_cost hg hp hu (increasing m b) deadline (b+1)
  rw [Fintype.card_fin] at ht
  exact ht

lemma copies_moment (b : ℕ) (hg : Kernel μ p g) (hp : 1 ≤ p) (hu : p ≤ 2)
    {C : ℝ} (hc : 0 ≤ C) :
    (∫⁻ y, ⨆ q : Fin (b+1), ENNReal.ofReal ((C * ‖decoupled (freshKernel g q) y‖)^p)
      ∂iid (Fin b) (iid (Fin m) μ)) ≤
      ENNReal.ofReal (C^p * (maximumFactor m p * moment (iid (Fin b) μ) p (box (Fin b) g))) := by
  let f := fun x => ENNReal.ofReal (copiesMax b g x ^ p)
  have hf : Measurable f := ((measurable_copies b hg).pow_const p).ennreal_ofReal
  have ht := transpose_law (I := Fin b) (J := Fin m) μ
  have hf' : Measurable (fun y => f (transposeRows y)) := hf.comp ht.measurable
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc p)]
  refine le_trans ?_ (mul_le_mul_right (copies_cost b hg hp hu) _)
  change _ ≤ ENNReal.ofReal (C^p) * ∫⁻ x, f x ∂iid (Fin m) (iid (Fin b) μ)
  rw [← ht.lintegral_comp hf,← lintegral_const_mul _ hf']
  refine lintegral_mono fun y => iSup_le fun q => ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc p),
    ← Real.mul_rpow hc (show 0 ≤ copiesMax b g (transposeRows y) from record_nonneg _ _ _)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (copies_bound g q y) hc) (zero_le_one.trans hp))

/-- Maximal inequality on one deterministic block. The left side uses
increasing indices in one sample. The right side uses the full product
of independent rows. No symmetry assumption on the kernel is needed. -/
theorem fresh_block (b : ℕ) (hm : 0 < m) (hg : Kernel μ p g) (hp : 1 ≤ p) (hu : p ≤ 2) :
    (∫⁻ x, ⨆ q : Fin (b+1), ENNReal.ofReal (|fresh g q x|^p) ∂iid (Fin b) μ) ≤
      ENNReal.ofReal (freshConstant m p * moment (iid (Fin b) μ) p (box (Fin b) g)) := by
  have ht := Maxima.forward_moment (fun _ : Fin b => μ) (freshKernel (b := b) g)
    (measurable_fresh hg.meas) hm (zero_lt_one.trans_le hp)
  simp only [fresh_eq,Real.norm_eq_abs] at ht
  have hc := (tailConstant_pos hm).le
  have hh := copies_moment b hg hp hu hc
  simp only [Real.norm_eq_abs] at hh
  refine ht.trans ?_
  rw [freshConstant,mul_assoc,mul_assoc,ENNReal.ofReal_mul hc]
  exact mul_le_mul_right hh _

end SomeBounds.Decoupling.StoppedBlocks
end
