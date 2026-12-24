module

public import SomeBounds.Decoupling.CanonicalLow
public import Mathlib.Probability.IdentDistrib

/-!
# Sign invariance below the first moment

When fixed changes of signs preserve the law of the sum, the
square function comparison at each exponent needs no centering.
This permits both exponents to be below one.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical BigOperators
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.LowSigns.Invariant
open Rows Rows.Canonical SomeBounds.Decoupling.FiniteOrder

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {H : K → (J → I → E) → ℝ} {a : Finset K} {p r L : ℝ}

local instance (priority := high) signProdDecidableEq (A B : Type*) : DecidableEq (A × B) :=
  Classical.decEq _

structure Array (ν : J → I → Measure E) (d : J → K → I) (p : ℝ) (a : Finset K)
    (H : K → (J → I → E) → ℝ) : Prop where
  meas : ∀ k, Measurable (H k)
  lp : ∀ k, MemLp (H k) (ENNReal.ofReal p) (law ν)
  uses : ∀ k x y, (∀ j, x j (d j k) = y j (d j k)) → H k x = H k y
  signs : ∀ e, IdentDistrib (row a (signed d e H)) (row a H) (law ν) (law ν)

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma sum_lp (h : Array ν d p a H) : MemLp (row a H) (ENNReal.ofReal p) (law ν) :=
  memLp_finsetSum a fun i _ => h.lp i

lemma compare (h : Array ν d p a H) (hr : 0 < r) (hrp : r ≤ p) (hr2 : r ≤ 2)
    (hd : distinct a d) :
    energy ν r (row a H) ≤ squareCost ν r a H ∧
    squareCost ν r a H ≤ loss (Fintype.card J) r * energy ν r (row a H) := by
  let V := fun e => row a (signed d e H)
  have hi (e) : Integrable (fun x => |V e x|^r) (law ν) :=
    power_int ((h.signs e).symm.memLp_snd (sum_lp h)) hr hrp
  have hs := squared (hr.trans_le hrp) h.meas h.lp h.uses
  have ht := (hs.row_lp a).mono_exponent (ENNReal.ofReal_le_ofReal
    (show r/2 ≤ p/2 by linarith))
  have hS := int_power (row_nn hs.nn a) (show 0 ≤ r/2 by positivity) ht
  have he (e) : (∫ x, |V e x|^r ∂law ν) = energy ν r (row a H) := by
    have hm : Measurable (fun t : ℝ => |t|^r) := continuous_abs.measurable.pow_const _
    exact ((h.signs e).comp hm).integral_eq
  have eq : (∫ x, 𝔼 e, |V e x|^r ∂law ν) = energy ν r (row a H) := by
    rw [expectation hi]
    simp only [he,Fintype.expect_const]
  rw [← eq]
  constructor
  · exact integral_mono (expectation_int hi) hS fun x =>
      sign_upper hr hr2 (fun k => H k x) hd
  rw [← integral_const_mul]
  exact integral_mono hS ((expectation_int hi).const_mul _) fun x =>
    sign_lower hr (fun k => H k x) hd

theorem lower (h : Array ν d p a H) (hp : p ≤ 2) (hr : 0 < r) (hrp : r < p)
    (ha : a.Nonempty) (hd : distinct a d) (A : Finset J) :
    maximum ν d p r ha H A ≤ loss (Fintype.card J) p * energy ν p (row a H) :=
  (Low.lower (squared (hr.trans hrp) h.meas h.lp h.uses) (by positivity : 0 < r/2)
    (by linarith : r/2 < p/2) ha A).trans (compare h (hr.trans hrp) le_rfl hp hd).2

def constant (m : ℕ) (p r : ℝ) :=
  Low.factor m (p/r) * max ((loss m r)^(p/r)) 1

lemma constant_nonneg (m : ℕ) (hr : 0 < r) (hrp : r < p) : 0 ≤ constant m p r :=
  mul_nonneg (zero_le_one.trans (Low.factor_one m (zero_le_one.trans (Low.high hr hrp).le)))
    (zero_le_one.trans (le_max_right _ _))

theorem rosenthal (h : Array ν d p a H) (hp : p ≤ 2) (hr : 0 < r) (hrp : r < p)
    (ha : a.Nonempty) (hd : distinct a d)
    (hl : ∀ A : Finset J, A.Nonempty → maximum ν d p r ha H A ≤ L) :
    energy ν p (row a H) ≤ constant (Fintype.card J) p r *
      max ((energy ν r (row a H))^(p/r)) L := by
  have hn : 0 ≤ energy ν r (row a H) := integral_nonneg fun _ => by positivity
  have hm : 0 ≤ max ((energy ν r (row a H))^(p/r)) L :=
    (Real.rpow_nonneg hn _).trans (le_max_left _ _)
  refine (compare h (hr.trans hrp) le_rfl hp hd).1.trans ?_
  rw [constant,mul_assoc]
  have he : p/r = (p/2)/(r/2) := by rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [he]
  refine Low.rosenthal (squared (hr.trans hrp) h.meas h.lp h.uses)
    (by positivity : 0 < r/2) (by linarith) (by linarith : r/2 < p/2) ha ?_
  intro A
  rcases A.eq_empty_or_nonempty with hA|hA
  · subst A
    rw [Low.empty_term,← he]
    have h0 : 0 ≤ squareCost ν r a H :=
      integral_nonneg fun x => Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _
    have hu := Real.rpow_le_rpow h0 (compare h hr hrp.le (hrp.le.trans hp) hd).2
      (zero_le_one.trans (Low.high hr hrp).le)
    rw [Real.mul_rpow (loss_pos _ _).le hn] at hu
    exact hu.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
      (Real.rpow_nonneg hn _) (zero_le_one.trans (le_max_right _ _)))
  rw [← he]
  exact (le_max_of_le_right (hl A hA)).trans (le_mul_of_one_le_left hm (le_max_right _ _))

theorem hoffmann_jorgensen (h : Array ν d p a H) (hp : p ≤ 2) (hr : 0 < r) (hrp : r < p)
    (ha : a.Nonempty) (hd : distinct a d) {α : ℝ} (hα : 0 < α)
    (hsmall : (constant (Fintype.card J) p r)^((p/r)⁻¹) * α^(1-(p/r)⁻¹) ≤ 1/2)
    (hl : ∀ A : Finset J, A.Nonempty → maximum ν d p r ha H A ≤ L) :
    let t := quantile (law ν) (fun x => |row a H x|) α
    α * t^p ≤ energy ν p (row a H) ∧
    energy ν p (row a H) ≤ constant (Fintype.card J) p r * max (2^(p/r)*t^p) L := by
  have hm : Measurable (row a H) := Finset.measurable_fun_sum a fun i _ => h.meas i
  have hi : MemLp (fun x => |row a H x|) (ENNReal.ofReal p) (law ν) := by
    simpa only [Real.norm_eq_abs] using (sum_lp h).norm
  exact Low.threshold hr hrp (fun x => abs_nonneg (row a H x))
    (by simpa only [Real.norm_eq_abs] using hm.norm) hi
    (constant_nonneg _ hr hrp) hα hsmall (rosenthal h hp hr hrp ha hd hl)

end SomeBounds.Decoupling.LargeTerms.LowSigns.Invariant
end
