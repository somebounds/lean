import SomeBounds.Decoupling.Rows

/-!
# From summed powers to expected maxima

Adamczak, Moment inequalities for U-statistics (v2), Lemma 5, pp. 7–8
and the deduction of Theorem 6 on p. 21. Apply this to the squared section
norms on the outside slots, with q = p/2 and w the squared price of a term.
The already proved nonnegative Rosenthal estimate and Hölder give the
replacement directly. The factor w outside the q-th power has bounded
q-th root when w is a fixed power of p. The endpoint q = 1 uses the mean.
-/
noncomputable section
open Finset MeasureTheory
open scoped ENNReal Classical
namespace SomeBounds.Decoupling.LargeTerms.Rows
variable {J I E K : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
    {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
    {d : J → K → I} {H : K → (J → I → E) → ℝ}
    {a : Finset K} {q w L : ℝ}

lemma Array.full_score (h : Array ν d q H) (hq : 1 ≤ q)
    (hd : Function.Injective (fun k j => d j k)) (a : Finset K) :
    (∑ k ∈ a, ∫ x, H k x ^ q ∂law ν) = score ν d q a univ (univ \ univ) H := by
  have hav : Rows.avg ν (univ \ univ) H = H := by
    have he (x y : J → I → E) : draw (univ \ univ) x y = x := by
      funext j
      simp [draw]
    funext k x
    simp only [Rows.avg, marginal, he, integral_const, probReal_univ, one_smul]
  unfold score
  rw [hav]
  refine sum_congr rfl fun k hk => ?_
  have hc : cell a d univ k = {k} := by
    ext l
    rw [mem_cell, mem_singleton]
    exact ⟨fun hl => hd (funext fun j => hl.2 j (mem_univ j)),
      by rintro rfl; exact ⟨hk, fun _ _ => rfl⟩⟩
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [term, hc, row, sum_singleton]
  rw [← Real.rpow_one_add' (h.nn k x) (by linarith), show 1 + (q - 1) = q by ring]

/-- Conditional maxima control the sum of the powered entries. All labels
are sampled together before taking the maximum on any set of slots. -/
theorem Array.expected_maximum [Nonempty I] (h : Array ν d q H) (hq : 1 ≤ q)
    (ha : a.Nonempty) (hd : Function.Injective (fun k j => d j k))
    (hw : 0 ≤ w) (hL : 0 ≤ L)
    (hfull : w * moment (law ν) q (biggest ν d ha univ H) ≤ L)
    (hpart : ∀ B : Finset J, q ^ B.card * moment (law ν) q (biggest ν d ha B H) ≤ L) :
    w ^ q * (∑ k ∈ a, ∫ x, H k x ^ q ∂law ν) ≤
      orderConstant (Fintype.card J) * w * L ^ q := by
  have hr := h.rosenthal hq ha hpart
  have hC := orderConstant_one (Fintype.card J)
  rcases hq.eq_or_lt with hq | hq
  · subst q
    have hi (k) : Integrable (H k) (law ν) :=
      (h.lp k).integrable (ENNReal.one_le_ofReal.mpr le_rfl)
    simp only [Real.rpow_one, ← integral_finsetSum a (fun k _ => hi k)]
    simp only [moment, inv_one, Real.rpow_one] at hr
    exact (mul_le_mul_of_nonneg_left hr hw).trans_eq (by ring)
  let A := moment (law ν) q (biggest ν d ha univ H)
  have hA : 0 ≤ A := moment_nn (h.biggest_nn ha univ) _ _
  have he (x : ℝ) (hx : 0 ≤ x) : x ^ q = x * x ^ (q - 1) := by
    rw [← Real.rpow_one_add' hx (by linarith), show 1 + (q - 1) = q by ring]
  rw [h.full_score hq.le hd a]
  calc
    _ ≤ w ^ q * (orderConstant (Fintype.card J) * L * A ^ (q - 1)) :=
      mul_le_mul_of_nonneg_left ((h.score_holder hq ha univ).trans
        (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hA _))) (Real.rpow_nonneg hw _)
    _ = orderConstant (Fintype.card J) * w * (L * (w * A) ^ (q - 1)) := by
      rw [he w hw, Real.mul_rpow hw hA]
      ring
    _ ≤ orderConstant (Fintype.card J) * w * (L * L ^ (q - 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg hw hA) hfull (by linarith)) hL)
          (mul_nonneg (by linarith) hw)
    _ = _ := by rw [← he L hL]

end SomeBounds.Decoupling.LargeTerms.Rows
