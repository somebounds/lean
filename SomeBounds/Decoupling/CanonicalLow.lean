module

public import SomeBounds.Decoupling.PairSlices
public import SomeBounds.Decoupling.DeltaEnergy
public import SomeBounds.Decoupling.OriginalQuantile

/-!
# Low moments for canonical kernels

All the nonempty terms are conditional maxima of Euclidean slice norms.
For the remaining term use the small moment of the original sum. This
distinction allows us to use its quantile also at p = 1.
-/
open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.LowSigns
open Rows Rows.Canonical SomeBounds.Decoupling.FiniteOrder

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {H : K → (J → I → E) → ℝ} {a : Finset K} {p r L : ℝ}

def conversion (m : ℕ) (p r : ℝ) :=
  max ((loss m r * scale m r)^(p/r)) ((scale m r)^(p/r))

def constant (m : ℕ) (p r : ℝ) :=
  ((2:ℝ)^m)^p * (Low.factor m (p/r) * conversion m p r)

lemma constant_pos (m : ℕ) (hr : 0 < r) (hp : r < p) : 0 < constant m p r := by
  have hc := zero_lt_one.trans_le (Low.factor_one m (zero_le_one.trans (Low.high hr hp).le))
  have hb : 0 < conversion m p r :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (scale_pos m r) _) (le_max_right _ _)
  unfold constant
  positivity

theorem lower (h : Centered ν d p H) (hp : 1 ≤ p) (hr : 0 < r) (hrp : r < p)
    (ha : a.Nonempty) (hd : distinct a d) (A : Finset J) :
    maximum ν d p r ha H A ≤ loss (Fintype.card J) p *
      (((2:ℝ)^(Fintype.card J))^p * energy ν p (row a H)) :=
  (Low.lower (squared (hr.trans hrp) h.meas h.lp h.uses) (by positivity : 0 < r/2)
    (by linarith : r/2 < p/2) ha A).trans (square_lower h hp hd)

lemma all_terms (h : Centered ν d p H) (hr : 0 < r) (hrp : r < p)
    (ha : a.Nonempty) (hd : distinct a d)
    (hl : ∀ A : Finset J, A.Nonempty → maximum ν d p r ha H A ≤ L) (A : Finset J) :
    maximum (paired ν) d p r ha (delta H) A ≤ conversion (Fintype.card J) p r *
      max ((energy ν r (row a H))^(p/r)) L := by
  let m := Fintype.card J
  have hn : 0 ≤ energy ν r (row a H) := integral_nonneg fun _ => by positivity
  have hm : 0 ≤ max ((energy ν r (row a H))^(p/r)) L :=
    (Real.rpow_nonneg hn _).trans (le_max_left _ _)
  rcases A.eq_empty_or_nonempty with he|hne
  · subst A
    unfold maximum
    rw [Low.empty_term,div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
    have ht := small_square h hr hrp.le hd
    rw [← mul_assoc] at ht
    have h0 : 0 ≤ squareCost (paired ν) r a (delta H) :=
      integral_nonneg fun x => Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _
    have hu := Real.rpow_le_rpow h0 ht (zero_le_one.trans (Low.high hr hrp).le)
    have hh := mul_nonneg (loss_pos m r).le (scale_pos m r).le
    rw [Real.mul_rpow hh hn] at hu
    exact hu.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) (Real.rpow_nonneg hn _)
      ((Real.rpow_nonneg hh _).trans (le_max_left _ _)))
  have hs := Real.rpow_nonneg (scale_pos m r).le (p/r)
  exact (maximum_pairs h hr hrp ha A).trans
    ((mul_le_mul_of_nonneg_left (le_max_of_le_right (hl A hne)) hs).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hm))

theorem rosenthal (h : Centered ν d p H) (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hr : 0 < r) (hrp : r < p) (ha : a.Nonempty) (hd : distinct a d)
    (hl : ∀ A : Finset J, A.Nonempty → maximum ν d p r ha H A ≤ L) :
    energy ν p (row a H) ≤ constant (Fintype.card J) p r *
      max ((energy ν r (row a H))^(p/r)) L := by
  have hi := Low.rosenthal (delta_array h (hr.trans hrp)) (by positivity : 0 < r/2)
    (by linarith) (by linarith : r/2 < p/2) ha (all_terms h hr hrp ha hd hl)
  rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)] at hi
  refine (paired_upper h hp hp2 hd).trans ((mul_le_mul_of_nonneg_left hi
    (by positivity)).trans_eq ?_)
  rw [constant,mul_assoc,mul_assoc]

theorem hoffmann_jorgensen (h : Centered ν d p H) (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hr : 0 < r) (hrp : r < p) (ha : a.Nonempty) (hd : distinct a d)
    {α : ℝ} (hα : 0 < α)
    (hsmall : (constant (Fintype.card J) p r)^((p/r)⁻¹) * α^(1-(p/r)⁻¹) ≤ 1/2)
    (hl : ∀ A : Finset J, A.Nonempty → maximum ν d p r ha H A ≤ L) :
    let t := quantile (law ν) (fun x => |row a H x|) α
    α * t^p ≤ energy ν p (row a H) ∧
    energy ν p (row a H) ≤ constant (Fintype.card J) p r * max (2^(p/r)*t^p) L := by
  have hm : Measurable (row a H) := Finset.measurable_fun_sum a fun i _ => h.meas i
  have hi : MemLp (fun x => |row a H x|) (ENNReal.ofReal p) (law ν) := by
    simpa only [Real.norm_eq_abs] using (h.row_lp a).norm
  exact Low.threshold hr hrp (fun x => abs_nonneg (row a H x)) (by simpa only [Real.norm_eq_abs] using hm.norm) hi
    (constant_pos _ hr hrp).le hα hsmall (rosenthal h hp hp2 hr hrp ha hd hl)

end SomeBounds.Decoupling.LargeTerms.LowSigns
end
