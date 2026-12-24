import SomeBounds.Decoupling.TableTransfer.SliceCriteria

/-!
# Passing from finite averages to real kernels on arbitrary spaces

The coefficients are tested on every finite grid of measurable sets.
The hypotheses on the original kernels require centering almost everywhere.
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

theorem formula_bound (H : Input ν u g) (hp : 2 ≤ p) (hr : 1 ≤ R)
    (ht : Thin (weights H) (table ν u g) R) (hn : ds.Nodup) (hs : ∀ j, j ∈ ds)
    (z : D → Fin n × C) :
    formula H ds p z ≤ constant D R ^ p * budget (weights H) (table ν u g) p := by
  have hc : Canonical (weights H) (table ν u g) := table_centered H
  rw [table_formula p H hn z,length_full hn hs]
  exact (mul_le_mul_of_nonneg_left (reduction (weights H) (table ν u g) z hp hr hc
    (fits_mixed _ _ _ hp hr hc (thin_fits _ _ hp ht)) hn hs)
    (by positivity : 0 ≤ ((1024:ℝ)^p)^Fintype.card D)).trans (absorb hp hr (budget_nn _ _ hp) _)

theorem grid_sum (H : Kernels ν g p) (hp : 2 ≤ p) (hr : 1 ≤ R)
    (ht : ∀ Q : Questions S, Thin (weights (H.input hp Q)) (table ν (questions D Q) g) R)
    {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ Q : Questions S, budget (weights (H.input hp Q)) (table ν (questions D Q) g) p ≤ b) :
    (∫ X, ‖original g X‖ ^ p ∂rows ν) ≤ constant D R ^ p * b ∧
    (rows ν).real {X | Real.exp 1 * (constant D R ^ p * b) ^ p⁻¹ < ‖original g X‖} ≤
      Real.exp (-p) := by
  have hk : 0 ≤ constant D R := zero_le_one.trans (constant_ge (D := D) hr)
  refine mixed_moment_tail H (univ : Finset D).nodup_toList (by simp) hp (by positivity) ?_
  intro Q z
  exact (formula_bound _ hp hr (ht Q) (univ : Finset D).nodup_toList (by simp) z).trans
    (mul_le_mul_of_nonneg_left (hu Q) (by positivity))

def level (a : Index D → ℝ) (p : ℝ) :=
  ∑ i ∈ terms (univ : Finset D), p ^ exponent univ i * a i

lemma level_le (H : Input ν u g) (hp : 2 ≤ p)
    (ha : ∀ i, A (weights H) (table ν u g) i ≤ a i) :
    scale (weights H) (table ν u g) p ≤ level a p :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (Real.rpow_nonneg (by linarith) _)

lemma level_nn (hp : 2 ≤ p) (ha : ∀ i, 0 ≤ a i) : 0 ≤ level a p :=
  sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (by linarith) _) (ha i)

variable [Nonempty D]

theorem formula_scale (H : Input ν u g) (hp : 2 ≤ p) (hr : 1 ≤ R)
    (ht : Thin (weights H) (table ν u g) R)
    (ha : ∀ i, A (weights H) (table ν u g) i ≤ a i)
    (hn : ds.Nodup) (hs : ∀ j, j ∈ ds) (z : D → Fin n × C) :
    formula H ds p z ≤ (multiplier D (constant D R) * level a p)^p := by
  have hk : 0 ≤ constant D R := zero_le_one.trans (constant_ge (D := D) hr)
  have hm := zero_le_one.trans (multiplier_ge D (constant_ge (D := D) hr))
  have hl := level_le H hp ha
  have hl₀ := scale_nn (weights H) (table ν u g) hp
  have hb := budget_nn (weights H) (table ν u g) hp
  refine (formula_bound H hp hr ht hn hs z).trans ?_
  apply (Real.rpow_inv_le_iff_of_pos (by positivity) (mul_nonneg hm (hl₀.trans hl))
    (by linarith : 0 < p)).mp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hm)
  exact sum_bound (terms_nonempty (univ : Finset D)) hp hk hl₀ (by positivity) le_rfl
    (fun i _ => summedTerm_le (weights H) (table ν u g) hp i)

theorem grid_at_p (H : Kernels ν g p) (hp : 2 ≤ p) (hr : 1 ≤ R)
    (ht : ∀ Q : Questions S, Thin (weights (H.input hp Q)) (table ν (questions D Q) g) R)
    (ha : ∀ (Q : Questions S) i, A (weights (H.input hp Q)) (table ν (questions D Q) g) i ≤ a i) :
    Integrable (fun X => ‖original g X‖ ^ p) (rows ν) ∧
    (∫ X, ‖original g X‖ ^ p ∂rows ν) ^ p⁻¹ ≤ multiplier D (constant D R) * level a p := by
  have hp₀ : 0 < p := by linarith
  have hl := level_nn hp (fun i => (A_nn _ _ i).trans (ha ∅ i))
  have hm := zero_le_one.trans (multiplier_ge D (constant_ge (D := D) hr))
  have hi := (original_lp H).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp₀.le] at hi
  refine ⟨hi,(Real.rpow_inv_le_iff_of_pos
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hm hl) hp₀).mpr ?_⟩
  exact (mixed_moment_tail H (univ : Finset D).nodup_toList (by simp) hp
    (Real.rpow_nonneg (mul_nonneg hm hl) p) fun Q z =>
      formula_scale _ hp hr (ht Q) (ha Q) (univ : Finset D).nodup_toList (by simp) z).1


end SomeBounds.Decoupling.ScalarSections
end
