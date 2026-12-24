import SomeBounds.Decoupling.ScalarTangent.Travel
import SomeBounds.Decoupling.ScalarTangent.TwoCrossings

/-!
# Selecting a predictable part of an exponential product

Outside the interval between the two crossings, both the observed
factor and its conditional mean are one. The test identity is linear
in the weight restricted to the active observations.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Classical
namespace SomeBounds.Decoupling.Travel
open SmallTail Products

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
  {P : Measure Ω} {D : ℕ → Ω → ℝ} {A X : ℕ → Ω → ℝ≥0∞} {L t s : ℝ}

def keep (D : ℕ → Ω → ℝ) (L : ℝ) (X : ℕ → Ω → ℝ≥0∞) (i : ℕ) (ω : Ω) :=
  if ω ∈ active D L i then X i ω else 1

def factor (D : ℕ → Ω → ℝ) (L t : ℝ) (i : ℕ) (ω : Ω) :=
  ENNReal.ofReal (exp (t * clip L (D i ω)))

lemma predictable (hm : ∀ i, Measurable[ℱ (i+1)] (D i)) (L : ℝ) (h : Predict P ℱ X A) :
    Predict P ℱ (keep D L X) (keep D L A) := by
  constructor
  · exact fun i => Measurable.ite (ℱ.mono (Nat.le_succ i) _ (known hm L i))
      (h.adapted i) measurable_const
  · exact fun i => Measurable.ite (known hm L i) (h.known i) measurable_const
  intro i w hw
  have hu := known hm L i
  have hi := (hw.indicator hu.compl).mono (ℱ.le i) le_rfl
  have pieces (Y : ℕ → Ω → ℝ≥0∞) :
      (∫⁻ ω, w ω * keep D L Y i ω ∂P) =
        (∫⁻ ω, (active D L i).indicator w ω * Y i ω ∂P) +
        ∫⁻ ω, (active D L i)ᶜ.indicator w ω ∂P := by
    rw [← lintegral_add_right _ hi]
    apply lintegral_congr
    intro ω
    by_cases ha : ω ∈ active D L i <;> simp [keep,ha]
  rw [pieces,pieces,h.test _ _ (hw.indicator hu)]

lemma actual (D : ℕ → Ω → ℝ) (n : ℕ) (L t : ℝ) (ω : Ω) :
    prefixProduct (keep D L (factor D L t)) n ω =
      ENNReal.ofReal (exp (t * path (selected D L) n ω)) := by
  unfold path prefixProduct
  rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases ha : ω ∈ active D L i <;> simp [keep,selected,ha,factor]

def good (D : ℕ → Ω → ℝ) (L s : ℝ) (n : ℕ) (X A : ℕ → Ω → ℝ≥0∞) :=
  event D L n ∩ {ω | ENNReal.ofReal (exp (7*s)) ≤ prefixProduct (keep D L X) n ω} ∩
    {ω | prefixProduct (keep D L A) n ω ≤ ENNReal.ofReal (2 * exp s)}

lemma between (hm : ∀ i, Measurable[ℱ (i+1)] (D i)) (L s : ℝ)
    (h : Predict P ℱ X A) (n : ℕ) :
    Between P ℱ (event D L n) (good D L s n X A) n s (keep D L X) (keep D L A) := by
  have hp := predictable hm L h
  have mx : Measurable (prefixProduct (keep D L X) n) :=
    Finset.measurable_fun_prod _ fun i _ => (hp.adapted i).mono (ℱ.le _) le_rfl
  have ma : Measurable (prefixProduct (keep D L A) n) :=
    Finset.measurable_fun_prod _ fun i _ => (hp.known i).mono (ℱ.le _) le_rfl
  have hb := ℱ.le _ _ (event_known hm L n)
  refine ⟨hp,fun _ hw => hw.1.1,
    (hb.inter (measurableSet_le measurable_const mx)).inter (measurableSet_le ma measurable_const),
    ?_, fun _ hw => hw.1.2,fun _ hw => hw.2⟩
  intro ω hw i hi
  have ho : ω ∉ active D L i := fun ha => hw (event_inc hi.le ha.1)
  simp [keep,ho]

lemma small_product {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {Y : ℕ → S → ℝ} (hm : ∀ i, Measurable (Y i)) (hind : iIndepFun Y Q)
    (hy : ∀ i, IdentDistrib (Y i) (-Y i) Q Q) (hL : 0 ≤ L) (hs : |t| * L ≤ s)
    (n : ℕ) (ht : Q.real (event Y L n) * exp (3*s) ≤ 1/2)
    (D : ℕ → Ω → ℝ) (ω : Ω)
    (ha : ∀ i, A i ω = ENNReal.ofReal (moment Q Y L t i)) :
    prefixProduct (keep D L A) n ω ≤ ENNReal.ofReal (2 * exp s) := by
  have h1 := moment_ge hm hL hy t
  have h2 := ENNReal.ofReal_le_ofReal (truncated hm hind hy hL hs n ht)
  unfold denom at h2
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => zero_le_one.trans (h1 i))] at h2
  refine le_trans (Finset.prod_le_prod ?_) h2
  intro i _
  by_cases hx : ω ∈ active D L i
  · rw [keep,ite_eq_left hx,ha]
  rw [keep,ite_eq_right hx]
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (h1 i)

end SomeBounds.Decoupling.Travel
end
