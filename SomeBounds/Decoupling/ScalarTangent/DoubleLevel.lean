import SomeBounds.Decoupling.ScalarTangent.CrossingFactors
import SomeBounds.Decoupling.ScalarTangent.JumpComparison

/-!
# Comparing the two running maxima at a pair of levels

After a jump and an exceptional conditional probability have
been excluded, one of the two signed exponential products must
record the displacement. The same argument covers level zero
by putting every nonzero observation into the jump event.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set unitInterval
open scoped ENNReal Classical
namespace SomeBounds.Decoupling.Travel
open SmallTail Tangent Products

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
  {P : Measure Ω} {D : ℕ → Ω → ℝ} {F : ℕ → Ω → I → ℝ} {L s : ℝ}

lemma level_zero {n : ℕ} {ω : Ω} (hj : ω ∉ jump D 0 n) :
    ω ∉ event D 0 n := by
  rintro ⟨k,hk,hu⟩
  have hz : path D k ω = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    by_contra h
    exact hj ⟨i,(Finset.mem_range.mp hi).trans_le hk,by simpa using abs_pos.mpr h⟩
  simp [hz] at hu

variable (h : ∀ i, Draw P (ℱ i) (D i) (F i))
  (hy : ∀ i ω, IdentDistrib (F i ω) (-F i ω) volume volume)
include h hy

lemma cover (hL : 0 ≤ L) (hs : 0 ≤ s) (n : ℕ) :
    event D (10*L) n ⊆ jump D L n ∪ {ω | (2 * exp (3*s))⁻¹ ≤ tail F L n ω} ∪
      (good D L s n (factor D L (s/L)) (mean F (loss L (s/L))) ∪
       good D L s n (factor D L (-(s/L))) (mean F (loss L (-(s/L)))) ) := by
  intro ω hw
  by_cases hj : ω ∈ jump D L n
  · exact Or.inl (Or.inl hj)
  by_cases hp : (2 * exp (3*s))⁻¹ ≤ tail F L n ω
  · exact Or.inl (Or.inr hp)
  right
  have hl : 0 < L := by
    rcases hL.eq_or_lt with he|he
    · subst L
      rw [mul_zero] at hw
      exact (level_zero hj hw).elim
    exact he
  have hu : tail F L n ω * exp (3*s) ≤ 1/2 := by
    rw [← one_div] at hp
    have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * exp (3*s))).mp (lt_of_not_ge hp)
    linarith
  have hb : ω ∈ event D L n := by
    obtain ⟨k,hk,hu'⟩ := hw
    exact ⟨k,hk,by linarith⟩
  let x := path (selected D L) n ω
  have ht : 0 ≤ s/L := div_nonneg hs hL
  have eq := div_mul_cancel₀ s hl.ne'
  have he : 7*s ≤ s/L * |x| := by
    calc
      7*s = s/L * (7*L) := by rw [mul_left_comm,eq]
      _ ≤ s/L * |x| := mul_le_mul_of_nonneg_left (displacement hL hj hw).le ht
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at he
    exact Or.inl (meet h hy hL (by rw [abs_of_nonneg ht,eq]) n ω hb hu he)
  rw [abs_of_nonpos hx,mul_neg,← neg_mul] at he
  exact Or.inr (meet h hy hL (by rw [abs_neg,abs_of_nonneg ht,eq]) n ω hb hu he)

theorem compare [IsProbabilityMeasure P] (hd : ∀ i, Measurable[ℱ (i+1)] (D i))
    (hL : 0 ≤ L) (hs : 0 ≤ s) (n : ℕ) :
    P.real (event D (10*L) n) ≤
      (2 + 2*exp (3*s)) * (P.prod uniforms).real (event (copy F) L n) +
      4*exp (-6*s) * P.real (event D L n) := by
  have hp (t) : Predict P ℱ (factor D L t) (mean F (loss L t)) :=
    predict_draw h hd (loss_meas L t)
  have hm := ℱ.le _ _ (event_known hd L n)
  rw [← integral_tail h L n]
  refine two_signs (ae_of_all _ fun ω => show 0 ≤ tail F L n ω from measureReal_nonneg)
    (tail_int h L n) hm ?_ (between hd L s (hp (s/L)) n) (between hd L s (hp (-(s/L))) n)
    (cover h hy hL hs n)
  rw [integral_tail h L n]
  exact large_jump h hd L n

end SomeBounds.Decoupling.Travel
end
