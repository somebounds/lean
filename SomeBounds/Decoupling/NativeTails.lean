import SomeBounds.Decoupling.NativeTailBound

/-!
# Both tail bounds with the original section norms

Adamczak, Moment inequalities for U-statistics (v2), Theorem 7, pp. 21–22.
Only nonzero coefficients enter the minimum. If every coefficient
vanishes, the probability is zero at every positive threshold.
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.NativeSections
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails

variable {D S : Type*} [MeasurableSpace S] {I : Finset D} {n : ℕ}

variable {ν : D → Fin n → Measure S} [∀ j k, IsProbabilityMeasure (ν j k)]
    {g : (D → Fin n) → (D → S) → ℝ}
open SectionMaximum ScalarSections
open Filter
open scoped Topology

variable [Fintype D] [NeZero n] {M p t : ℝ}

def positiveTerms (ν : D → Fin n → Measure S) (g : (D → Fin n) → (D → S) → ℝ) :=
  (terms (univ : Finset D)).filter fun i => size ν g i ≠ 0

def multiplier7 (D : Type*) [Fintype D] := max 1 (SectionMaximum.constant D)

def tailBound (ν : D → Fin n → Measure S) (g : (D → Fin n) → (D → S) → ℝ) (t : ℝ) :=
  if t = 0 then (1 : ℝ)
  else if h : (positiveTerms ν g).Nonempty then
    Real.exp (2 - ((positiveTerms ν g).inf' h fun i =>
      (t / size ν g i) ^ (2 / ((i.2.parts.card : ℝ) + 2 * (univ \ i.1).card))) /
        (HigherTails.cost (multiplier7 D) (terms (univ : Finset D)))^2)
  else 0

omit [NeZero n] in
lemma of_primitive (hm : ∀ l, StronglyMeasurable (g l))
    (hz : ∀ l j, ∀ᵐ x ∂Measure.pi (laws ν l),
      (∫ s, g l (Function.update x j s) ∂ν j (l j)) = 0)
    (hb : ∀ l, ∀ᵐ x ∂Measure.pi (laws ν l), ‖g l x‖ ≤ M) :
    Kernels ν g 2 ∧ Uniform ν g |M| := by
  refine ⟨⟨hm,fun l => ?_,hz⟩, fun l => (hb l).mono fun _ h => h.trans (le_abs_self M)⟩
  have hprob : ∀ j, IsProbabilityMeasure (laws ν l j) :=
    fun j => inferInstanceAs (IsProbabilityMeasure (ν j (l j)))
  exact MemLp.of_bound (hm l).aestronglyMeasurable M (hb l)

variable [Nonempty D]

theorem order_tail (hm : ∀ l, StronglyMeasurable (g l))
    (hz : ∀ l j, ∀ᵐ x ∂Measure.pi (laws ν l),
      (∫ s, g l (Function.update x j s) ∂ν j (l j)) = 0)
    (hb : ∀ l, ∀ᵐ x ∂Measure.pi (laws ν l), ‖g l x‖ ≤ M) (hp : 2 ≤ p) :
    (rows ν).real {X | Real.exp 1 * (multiplier7 D *
      ∑ i ∈ terms (univ : Finset D), p ^ exponent univ i * size ν g i) <
        ‖original g X‖} ≤ Real.exp (-p) := by
  obtain ⟨H,hu⟩ := of_primitive hm hz hb
  exact HigherTails.at_order (full_bound H (abs_nonneg M) hu) hp

lemma zero_tail (H : Kernels ν g 2) (hm : 0 ≤ M) (hv : Uniform ν g M) (ht : 0 < t)
    (h : ¬(positiveTerms ν g).Nonempty) :
    (rows ν).real {X | t ≤ ‖original g X‖} ≤ 0 := by
  have he (i) (hi : i ∈ terms (univ : Finset D)) : size ν g i = 0 := by
    by_contra hne
    exact h ⟨i,mem_filter.mpr ⟨hi,hne⟩⟩
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot) ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with p hp
  apply HigherTails.markov (full_bound H hm hv) hp ht
  rw [sum_eq_zero (fun i hi => mul_eq_zero_of_right _ (he i hi)),mul_zero,mul_zero]
  exact ht.le

theorem threshold_tail (hm : ∀ l, StronglyMeasurable (g l))
    (hz : ∀ l j, ∀ᵐ x ∂Measure.pi (laws ν l),
      (∫ s, g l (Function.update x j s) ∂ν j (l j)) = 0)
    (hb : ∀ l, ∀ᵐ x ∂Measure.pi (laws ν l), ‖g l x‖ ≤ M) (ht : 0 ≤ t) :
    (rows ν).real {X | t ≤ ‖original g X‖} ≤ tailBound ν g t := by
  obtain ⟨H,hu⟩ := of_primitive hm hz hb
  rcases ht.eq_or_lt with he|ht
  · rw [← he,tailBound,ite_eq_left rfl]
    exact measureReal_le_one
  rw [tailBound,ite_eq_right ht.ne']
  split
  · rename_i h
    refine HigherTails.partition_tail univ_nonempty (le_max_left 1 _)
      (full_bound H (abs_nonneg M) hu) (fun i _ => size_nn i) ht ?_ ?_
    · exact le_inf' h _ fun i _ => Real.rpow_nonneg (div_nonneg ht.le (size_nn i)) _
    intro i hi
    by_cases hz : size ν g i = 0
    · exact .inl hz
    exact .inr (inf'_le _ (show i ∈ positiveTerms ν g from mem_filter.mpr ⟨hi,hz⟩))
  · exact zero_tail H (abs_nonneg M) hu ht ‹_›

end SomeBounds.Decoupling.NativeSections
