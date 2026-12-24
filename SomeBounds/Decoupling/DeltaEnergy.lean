module

public import SomeBounds.Decoupling.ConditionalSigns

/-!
# The two exponents in the paired comparison

Use the moment of the paired square function to bound the original
sum at p. To bound the term with no fixed labels in the opposite
direction, randomize the paired square function at r.
-/
open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.LowSigns
open Rows Rows.Canonical SomeBounds.Decoupling.FiniteOrder

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {H : K → (J → I → E) → ℝ} {a : Finset K} {p r L : ℝ}
local instance (priority := high) deltaPairEquality (A B : Type*) : DecidableEq (A × B) :=
  Classical.decEq _

lemma small_square (h : Centered ν d p H) (hr : 0 < r) (hrp : r ≤ p) (hd : distinct a d) :
    squareCost (paired ν) r a (delta H) ≤ loss (Fintype.card J) r *
      (scale (Fintype.card J) r * energy ν r (row a H)) := by
  let V := fun e => row a (signed d e (delta H))
  have hi (e) : Integrable (fun x => |V e x|^r) (law (paired ν)) :=
    power_int (randomized_lp h a e) hr hrp
  have hs := delta_array h (hr.trans_le hrp)
  have ht := (hs.row_lp a).mono_exponent (ENNReal.ofReal_le_ofReal
    (show r/2 ≤ p/2 by linarith))
  have hS := int_power (row_nn hs.nn a) (show 0 ≤ r/2 by positivity) ht
  have hb : squareCost (paired ν) r a (delta H) ≤
      loss (Fintype.card J) r * 𝔼 e, energy (paired ν) r (V e) := by
    unfold energy
    rw [← expectation hi, ← integral_const_mul]
    exact integral_mono hS ((expectation_int hi).const_mul _) fun x =>
      sign_lower hr (fun k => delta H k x) hd
  have he := expect_le_expect (s := univ) (fun e _ => small h hr hrp a e)
  rw [Fintype.expect_const] at he
  exact hb.trans (mul_le_mul_of_nonneg_left he (loss_pos _ _).le)

lemma paired_upper (h : Centered ν d p H) (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hd : distinct a d) : energy ν p (row a H) ≤ ((2:ℝ)^(Fintype.card J))^p *
      squareCost (paired ν) p a (delta H) := by
  let V := fun e => row a (signed d e (delta H))
  let B := ((2:ℝ)^(Fintype.card J))^p
  have hB : 0 ≤ B := by unfold B; positivity
  have hp0 := zero_lt_one.trans_le hp
  have hi (e) : Integrable (fun x => |V e x|^p) (law (paired ν)) :=
    power_int (randomized_lp h a e) hp0 le_rfl
  have hs := delta_array h hp0
  have hS := int_power (row_nn hs.nn a) (show 0 ≤ p/2 by positivity) (hs.row_lp a)
  have he (e : J × I → Bool) : energy ν p (row a H) ≤ B * energy (paired ν) p (V e) := by
    have hu := (h.signs e).change_signs hp a e
    rw [sign_twice] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (project h hp a e) hB)
  have hb := expect_le_expect (s := univ) (fun e _ => he e)
  rw [Fintype.expect_const, ← mul_expect] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hB)
  unfold energy
  rw [← expectation hi]
  exact integral_mono (expectation_int hi) hS fun x =>
    sign_upper hp0 hp2 (fun k => delta H k x) hd

end SomeBounds.Decoupling.LargeTerms.LowSigns
end
