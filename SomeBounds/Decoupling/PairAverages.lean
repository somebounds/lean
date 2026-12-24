module

public import SomeBounds.Decoupling.Paired

/-!
# Cost of averaging over the two choices per row

The exponent may be less than one. Bound the power of a mean
by the sum of the powers before integrating.
-/
open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.LowSigns
open Rows Rows.Canonical SomeBounds.Decoupling.FiniteOrder

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {H : K → (J → I → E) → ℝ} {a : Finset K} {p r L : ℝ}

def scale (m : ℕ) (r : ℝ) := ((2:ℝ)^m)^r * 2^m

lemma scale_pos (m : ℕ) (r : ℝ) : 0 < scale m r := by unfold scale; positivity

lemma mean_bound (u : (J → Bool) → ℝ) (hu : ∀ b, 0 ≤ u b) (hr : 0 < r) :
    (𝔼 b, u b)^r ≤ (2:ℝ)^(Fintype.card J) * 𝔼 b, (u b)^r := by
  have hcard : (2:ℝ)^(Fintype.card J) = (Fintype.card (J → Bool):ℝ) := by simp
  rw [hcard,Fintype.card_mul_expect]
  let z := univ.sup' univ_nonempty u
  have he : (𝔼 b, u b) ≤ z := by
    have hs := expect_le_expect (s := univ) (fun b hb => show u b ≤ z from le_sup' u hb)
    rwa [Fintype.expect_const] at hs
  obtain ⟨b,hb,hb'⟩ := exists_mem_eq_sup' univ_nonempty u
  refine (Real.rpow_le_rpow (expect_nonneg fun b _ => hu _) (he.trans_eq hb') hr.le).trans ?_
  exact single_le_sum (f := fun k => (u k)^r) (fun i _ => Real.rpow_nonneg (hu i) r) hb

lemma signed_bound (u : (J → Bool) → ℝ) (hr : 0 < r) :
    |∑ b, sign b * u b|^r ≤ scale (Fintype.card J) r * 𝔼 b, |u b|^r := by
  have hs : |∑ b, sign b * u b| ≤ ∑ b, |u b| := by
    simpa only [abs_mul,sign_abs,one_mul] using abs_sum_le_sum_abs (fun b => sign b * u b) univ
  have hu := Real.rpow_le_rpow (abs_nonneg _) hs hr.le
  have hc : (Fintype.card (J → Bool):ℝ) = 2^(Fintype.card J) := by simp
  rw [← Fintype.card_mul_expect (fun b => |u b|),hc,Real.mul_rpow (by positivity)
    (expect_nonneg fun _ _ => abs_nonneg _)] at hu
  rw [scale,mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left
    (mean_bound (fun b => |u b|) (fun _ => abs_nonneg _) hr) (by positivity))

omit [Fintype I] [MeasurableSpace E] in
lemma slice_bound (H : K → (J → I → E) → ℝ) (s : Finset K)
    (z : J → I → E × E) (hr : 0 < r) :
    row s (squares (delta H)) z ^ (r/2) ≤ scale (Fintype.card J) r *
      𝔼 b, row s (squares H) (pick b z) ^ (r/2) := by
  let u := fun b => row s (squares H) (pick b z)
  let n := (2:ℝ)^(Fintype.card J)
  have hn : 0 ≤ n := by unfold n; positivity
  have hu (b) : 0 ≤ u b := sum_nonneg fun _ _ => sq_nonneg _
  have hsq (k : K) : squares (delta H) k z ≤ n^2 * 𝔼 b, squares H k (pick b z) := by
    have hh := sum_power (show (1:ℝ) ≤ 2 by norm_num) (fun b => H k (pick b z))
    simpa only [squares,delta,Real.rpow_two,sq_abs,n] using hh
  have hi : row s (squares (delta H)) z ≤ n^2 * 𝔼 b, u b := by
    simp only [u,row,expect_sum_comm,mul_sum]
    exact sum_le_sum fun k _ => hsq k
  have hq := Real.rpow_le_rpow (show 0 ≤ row s (squares (delta H)) z from
    sum_nonneg fun _ _ => sq_nonneg _) hi (show 0 ≤ r/2 by positivity)
  rw [Real.mul_rpow (sq_nonneg _) (expect_nonneg fun b _ => hu b),half_power,abs_of_nonneg hn] at hq
  rw [scale,mul_assoc]
  exact hq.trans (mul_le_mul_of_nonneg_left (mean_bound u hu (by positivity)) (by positivity))

end SomeBounds.Decoupling.LargeTerms.LowSigns
end
