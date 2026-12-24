import SomeBounds.Decoupling.TableTransfer.WidthMoment
import SomeBounds.Decoupling.TableTransfer.SliceSup

/-!
# Passing the one-row reduction to arbitrary product laws
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

open FiniteCells
variable {D C S : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  {n : ℕ} {p R : ℝ} {ν : D → Fin n → Measure S}
  [∀ j i, IsProbabilityMeasure (ν j i)] {g : (D → Fin n) → (D → S) → ℝ}
  {u : D → Fin n → S → C}

lemma coded_sum (H : Input ν u g) (z : D → Fin n × C) (hp : 2 ≤ p) (hr : 1 ≤ R)
    (hw : Width (weights H) p R) :
    (∫ x, ‖observed ν u g x‖ ^ p ∂rows ν) ≤
      factor D R ^ p * budget (weights H) (table ν u g) p := by
  have hn := (univ : Finset D).nodup_toList
  have hs : ∀ j, j ∈ (univ : Finset D).toList := by simp
  rw [← expected_loss H z hn hs (fun y => ‖y‖ ^ p)]
  exact finite _ _ z hp hr (table_centered H) hw hn hs

theorem transfer (H : Kernels ν g p) (hp : 2 ≤ p) (hr : 1 ≤ R)
    (hw : ∀ Q : Questions S, Width (weights (H.input hp Q)) p R)
    {b : ℝ} (hb : 0 ≤ b) (hu : ∀ Q : Questions S,
      budget (weights (H.input hp Q)) (table ν (questions D Q) g) p ≤ b) :
    (∫ x, ‖original g x‖ ^ p ∂rows ν) ≤ factor D R ^ p * b := by
  have hp₀ : 0 < p := by linarith
  have hk : 0 ≤ factor D R := zero_le_one.trans (factor_ge D hr)
  refine power_integral hp₀ (by positivity) (original_lp H) ?_
  cases isEmpty_or_nonempty (D → Fin n) with
  | inl h => simp [original]
  | inr h =>
    obtain ⟨l⟩ := h
    have hl : ∀ i j, IsProbabilityMeasure (laws ν i j) :=
      fun i j => inferInstanceAs (IsProbabilityMeasure (ν j (i j)))
    refine pass_bound (selection_law ν) H.finite (order_one hp) ENNReal.ofReal_ne_top ?_
    intro Q
    let z : D → Fin n × Answers Q := fun j => (l j,fun _ => false)
    rw [← at_questions,MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp₀).ne'
      ENNReal.ofReal_ne_top (observed_lp (H.input hp Q) _),ENNReal.toReal_ofReal hp₀.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      ((coded_sum _ z hp hr (hw Q)).trans (mul_le_mul_of_nonneg_left (hu Q) (by positivity)))
      (inv_nonneg.mpr hp₀.le))

variable [Nonempty D] (H : Kernels ν g 2) {M : ℝ}

theorem scalar (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) (hr : 1 ≤ R)
    (hw : ∀ Q : Questions S, Width (weights (H.input le_rfl Q)) p R) :
    (∫ X, ‖original g X‖ ^ p ∂rows ν) ≤ factor D R ^ p * summedPowers H p :=
  transfer (bounded_kernels H hv p hp) hp hr hw
    (Real.iSup_nonneg fun _ => budget_nn _ _ hp)
    (fun Q => le_ciSup (amounts_bdd H hm hv hp) Q)

lemma at_grid (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) (hr : 1 ≤ R)
    (Q : Questions S) :
    factor D R ^ p * amounts H p Q ≤
      (multiplier D (factor D R) * level (envelope H) p)^p := by
  have hk : 0 ≤ factor D R := zero_le_one.trans (factor_ge D hr)
  have hn := zero_le_one.trans (multiplier_ge D (factor_ge D hr))
  have hl := level_le (H.input le_rfl Q) hp (grid_le H hm hv Q)
  have hl₀ := scale_nn (weights (H.input le_rfl Q)) (table ν (questions D Q) g) hp
  have hb : 0 ≤ amounts H p Q := budget_nn _ _ hp
  apply (Real.rpow_inv_le_iff_of_pos (by positivity) (mul_nonneg hn (hl₀.trans hl))
    (by linarith : 0 < p)).mp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hn)
  exact sum_bound (terms_nonempty (univ : Finset D)) hp hk hl₀ (by positivity) le_rfl
    (fun i _ => summedTerm_le (weights (H.input le_rfl Q)) (table ν (questions D Q) g) hp i)

theorem full_bound (hm : 0 ≤ M) (hv : Uniform ν g M) (hr : 1 ≤ R)
    (hw : ∀ p, 2 ≤ p → ∀ Q : Questions S, Width (weights (H.input le_rfl Q)) p R) :
    Bound (rows ν) (original g) (multiplier D (factor D R)) (terms (univ : Finset D))
      (envelope H) (exponent univ) := by
  intro p hp
  have hp₀ : 0 < p := by linarith
  have hk : 0 ≤ factor D R := zero_le_one.trans (factor_ge D hr)
  have hl := level_nn hp (fun i => (A_nn _ _ i).trans (grid_le H hm hv ∅ i))
  have hn := zero_le_one.trans (multiplier_ge D (factor_ge D hr))
  have hi := (original_lp (bounded_kernels H hv p hp)).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp₀.le] at hi
  refine ⟨hi,(Real.rpow_inv_le_iff_of_pos
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hn hl) hp₀).mpr ?_⟩
  refine (scalar H hm hv hp hr (hw p hp)).trans ?_
  rw [summedPowers,Real.mul_iSup_of_nonneg (by positivity)]
  exact Real.iSup_le (fun Q => at_grid H hm hv hp hr Q) (by positivity)

theorem grid_order (hm : 0 ≤ M) (hv : Uniform ν g M) (hr : 1 ≤ R)
    (hw : ∀ p, 2 ≤ p → ∀ Q : Questions S, Width (weights (H.input le_rfl Q)) p R)
    (hp : 2 ≤ p) :
    (rows ν).real {X | Real.exp 1 * (multiplier D (factor D R) * level (envelope H) p) <
      ‖original g X‖} ≤ Real.exp (-p) :=
  HigherTails.at_order (full_bound H hm hv hr hw) hp

theorem grid_tail {t r : ℝ} (hm : 0 ≤ M) (hv : Uniform ν g M) (hr : 1 ≤ R)
    (hw : ∀ p, 2 ≤ p → ∀ Q : Questions S, Width (weights (H.input le_rfl Q)) p R)
    (ht : 0 < t) (hr₀ : 0 ≤ r)
    (hmin : ∀ i ∈ terms (univ : Finset D), envelope H i = 0 ∨
      r ≤ (t / envelope H i) ^ (2 / ((i.2.parts.card : ℝ) + 2 * (univ \ i.1).card))) :
    (rows ν).real {X | t ≤ ‖original g X‖} ≤
      Real.exp (2 - r / (cost (multiplier D (factor D R)) (terms (univ : Finset D)))^2) :=
  partition_tail univ_nonempty (multiplier_ge D (factor_ge D hr)) (full_bound H hm hv hr hw)
    (fun i _ => (A_nn _ _ i).trans (grid_le H hm hv ∅ i)) ht hr₀ hmin

end SomeBounds.Decoupling.RowWidth
end
