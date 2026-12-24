import SomeBounds.Decoupling.StoppedGrowth.BlockMaximum

/-!
# Transfer the maximum through the sign comparison

The same resampled array works at every cutoff. Bound the power of each
partial sum by the average of the resampled maxima, then take the maximum.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

-- Use the equality on sign indices in Canonical.square_poly.
attribute [local instance 1100] SomeBounds.Decoupling.LargeTerms.Rows.Canonical.pairEquality

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)] {d : J → K → I}
  {H : K → (J → I → E) → ℝ} {p : ℝ} {a : Finset K}

lemma record_power_le {X : Type*} {f : ℕ → X → ℝ} {x : X} {n : ℕ} {A : ℝ}
    (hp : 0 < p) (ha : 0 ≤ A) (h : ∀ i < n, |f i x| ^ p ≤ A) :
    record f n x ^ p ≤ A := by
  induction n with
  | zero => simpa only [record,Real.zero_rpow hp.ne'] using ha
  | succ n ih =>
    rw [record]
    rcases le_total (record f n x) |f n x| with he|he
    · rw [max_eq_right he]
      exact h n (Nat.lt_succ_self _)
    rw [max_eq_left he]
    exact ih fun i hi => h i (Nat.lt_succ_of_lt hi)

lemma transfer_step (h : Centered ν d p H) (hp : 1 ≤ p) (e : J × I → Bool)
    (a : Finset K) (time : J × I → ℕ) {m n : ℕ} (hm : m < n) :
    ∀ᵐ x ∂law ν, |row (arrived d a time m) (signed d e H) x|^p ≤
      ((2:ℝ)^Fintype.card J)^p *
      𝔼 b, ∫ y, (running d a H time n (paint e b x y))^p ∂law ν := by
  let s := arrived d a time m
  have hi := (h.row_lp s).integrable (ENNReal.one_le_ofReal.mpr hp)
  have h1 (b) := (paint_law e b).integrable_comp_of_integrable hi
  have h2 (b) := (paint_law e b).integrable_comp_of_integrable (h.power_int hp s)
  have h3 (b) := (paint_law e b).integrable_comp_of_integrable (running_int h hp a time n)
  filter_upwards [h.rebuild hp s e,ae_all_iff.mpr (fun b => (h1 b).prod_right_ae),
    ae_all_iff.mpr (fun b => (h2 b).prod_right_ae),
    ae_all_iff.mpr (fun b => (h3 b).prod_right_ae)] with x hx hmx hpx hnx
  change |row s (signed d e H) x|^p ≤ _
  rw [hx]
  refine (sum_power hp (fun b => resample ν e b (row s H) x)).trans ?_
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun b _ =>
    (abs_power hp (hmx b) (hpx b)).trans ?_) (by positivity)
  refine integral_mono (hpx b) (hnx b) fun y => ?_
  exact Real.rpow_le_rpow (abs_nonneg _) (current (fun i => row (arrived d a time i) H) hm
    (paint e b x y)) (zero_le_one.trans hp)

lemma transfer (h : Centered ν d p H) (hp : 1 ≤ p) (e : J × I → Bool)
    (a : Finset K) (time : J × I → ℕ) (n : ℕ) :
    peak ν p d a (signed d e H) time n ≤
      ((2:ℝ)^Fintype.card J)^p * peak ν p d a H time n := by
  let A := fun b x => ∫ y, running d a H time n (paint e b x y)^p ∂law ν
  have hi (b) := (paint_law e b).integrable_comp_of_integrable (running_int h hp a time n)
  have ha (b) : Integrable (A b) (law ν) := (hi b).integral_prod_left
  have he (b) : (∫ x, A b x ∂law ν) = peak ν p d a H time n := by
    have hm := paint_law (ν := ν) e b
    refine (integral_prod _ (hi b)).symm.trans ?_
    have heq := integral_map (μ := (law ν).prod (law ν)) (f := fun x => running d a H time n x^p)
      hm.measurable.aemeasurable (hm.map_eq.symm ▸ (running_int h hp a time n).1)
    rw [hm.map_eq] at heq
    exact heq.symm
  have ht : peak ν p d a (signed d e H) time n ≤
      ∫ x, ((2:ℝ)^Fintype.card J)^p * 𝔼 b, A b x ∂law ν := by
    refine integral_mono_ae (running_int (h.signs e) hp a time n)
      ((expectation_int ha).const_mul _) ?_
    filter_upwards [ae_all_iff.mpr (fun i : Fin n => transfer_step h hp e a time i.isLt)]
      with x hx
    refine record_power_le (zero_lt_one.trans_le hp) ?_ (fun i hi => hx ⟨i,hi⟩)
    exact mul_nonneg (by positivity) (expect_nonneg fun b _ =>
      integral_nonneg fun _ => Real.rpow_nonneg (record_nonneg _ _ _) _)
  rw [integral_const_mul,expectation ha] at ht
  simpa only [he,Fintype.expect_const] using ht

def maximumFactor (m : ℕ) (p : ℝ) :=
  ((2:ℝ)^m)^p * ((4:ℝ)^(p/2) * (loss m p * ((2:ℝ)^m)^p))

/-- The right side may use every tuple, even if only a fixed subset
enters the maximum on the left. -/
theorem row_maximum (h : Centered ν d p H) (hp : 1 ≤ p) (hu : p ≤ 2)
    {s : Finset K} (hs : s ⊆ a) (hd : distinct a d) (time : J × I → ℕ) (n : ℕ) :
    peak ν p d s H time n ≤ maximumFactor (Fintype.card J) p * energy ν p (row a H) := by
  have hd' : distinct s d := fun k hk l hl => hd k (hs hk) l (hs hl)
  have he (e : J × I → Bool) : peak ν p d s H time n ≤
      ((2:ℝ)^Fintype.card J)^p * peak ν p d s (signed d e H) time n := by
    have ht := transfer (h.signs e) hp e s time n
    rw [sign_twice] at ht
    exact ht
  have ht := expect_le_expect (s := univ) fun e _ => he e
  rw [Fintype.expect_const,← mul_expect] at ht
  have hsq : squareCost ν p s H ≤ squareCost ν p a H := by
    have hp0 := zero_lt_one.trans_le hp
    have hS := squared hp0 h.meas h.lp h.uses
    have hi (u) := int_power (row_nn hS.nn u) (show 0 ≤ p/2 by positivity) (hS.row_lp u)
    refine integral_mono (hi s) (hi a) fun x => Real.rpow_le_rpow
      (row_nn hS.nn s x) ?_ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg hs fun k _ _ => hS.nn k x
  have hc := hsq.trans (square_lower h hp hd)
  have hh := (signs_max h hp hu hd' time n).trans (mul_le_mul_of_nonneg_left hc (by positivity))
  unfold maximumFactor
  simp only [mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left hh (by positivity))

end SomeBounds.Decoupling.StoppedBlocks
end
