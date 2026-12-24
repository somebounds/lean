import SomeBounds.Decoupling.NativeResult

/-!
# The essential suprema in Adamczak’s Theorem 7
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

variable [Fintype D] [NeZero n] {M p : ℝ}

def size (ν : D → Fin n → Measure S) (g : (D → Fin n) → (D → S) → ℝ)
    (i : Index D) :=
  univ.sup' univ_nonempty fun l : D → Fin n =>
    (eLpNormEssSup (fun X => normJ ν i.2 (kernelSection g i.1 l X)) (rows ν)).toReal

omit [∀ j k, IsProbabilityMeasure (ν j k)] in
lemma fixed_le (i : Index D) (l : D → Fin n) (X : D → Fin n → S) :
    normJ ν i.2 (kernelSection g i.1 l X) ≤ maximal ν g i X :=
  le_sup' (fun k => normJ ν i.2 (kernelSection g i.1 k X)) (mem_univ l)

omit [∀ j k, IsProbabilityMeasure (ν j k)] in
lemma maximal_nn (i : Index D) (X : D → Fin n → S) : 0 ≤ maximal ν g i X :=
  (normJ_nn _ _).trans (fixed_le i (fun _ => 0) X)

omit [∀ j k, IsProbabilityMeasure (ν j k)] in
lemma size_nn (i : Index D) : 0 ≤ size ν g i :=
  ENNReal.toReal_nonneg.trans (le_sup' (fun l : D → Fin n =>
    (eLpNormEssSup (fun X => normJ ν i.2 (kernelSection g i.1 l X)) (rows ν)).toReal)
    (mem_univ (fun _ => 0)))

lemma max_le_size (H : Kernels ν g 2) (hm : 0 ≤ M) (hv : Uniform ν g M) (i : Index D) :
    ∀ᵐ X ∂rows ν, maximal ν g i X ≤ size ν g i := by
  let F := fun (l : D → Fin n) X => normJ ν i.2 (kernelSection g i.1 l X)
  have ht := maximal_lp H hm hv i ∞
  have hn := ht.eLpNorm_ne_top
  rw [eLpNorm_exponent_top ht.aestronglyMeasurable] at hn
  have he (l) : eLpNormEssSup (F l) (rows ν) ≠ ∞ := by
    refine ne_top_of_le_ne_top hn (eLpNormEssSup_mono_eNorm_ae (ae_of_all _ fun X => ?_))
    have hl : ‖F l X‖ ≤ ‖maximal ν g i X‖ := by
      rw [Real.norm_of_nonneg (normJ_nn _ _),Real.norm_of_nonneg (maximal_nn _ _)]
      exact fixed_le _ _ _
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hl
  have ha : ∀ᵐ X ∂rows ν, ∀ l, ‖F l X‖ₑ ≤ eLpNormEssSup (F l) (rows ν) :=
    ae_all_iff.mpr fun _ => ae_le_eLpNormEssSup
  filter_upwards [ha] with X hX
  refine sup'_le _ _ fun l hl => le_trans ?_ (le_sup'
    (fun k => (eLpNormEssSup (F k) (rows ν)).toReal) hl)
  have hb := ENNReal.toReal_mono (he l) (hX l)
  rw [toReal_eNorm,Real.norm_of_nonneg (show 0 ≤ F l X from normJ_nn _ _)] at hb
  exact hb

lemma maximal_moment_le (H : Kernels ν g 2) (hm : 0 ≤ M) (hv : Uniform ν g M)
    (hp : 0 < p) (i : Index D) :
    (∫ X, maximal ν g i X ^ p ∂rows ν) ≤ size ν g i ^ p := by
  have hi := (maximal_lp H hm hv i (ENNReal.ofReal p)).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hp.le,Real.norm_of_nonneg (maximal_nn _ _)] at hi
  have he := integral_mono_ae hi (integrable_const (size ν g i ^ p)) <|
    (max_le_size H hm hv i).mono fun X hx => Real.rpow_le_rpow (maximal_nn i X) hx hp.le
  simpa using he

lemma sum_powers {T : Type*} (s : Finset T) (f : T → ℝ) (hf : ∀ i, 0 ≤ f i) (hp : 1 ≤ p) :
    (∑ i ∈ s, f i ^ p) ≤ (∑ i ∈ s, f i) ^ p := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (show p ≠ 0 by linarith)]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (add_le_add le_rfl ih).trans (Real.add_rpow_le_rpow_add (hf i)
      (sum_nonneg fun j _ => hf j) hp)

variable [Nonempty D]

theorem full_bound (H : Kernels ν g 2) (hm : 0 ≤ M) (hv : Uniform ν g M) :
    Bound (rows ν) (original g) (max 1 (SectionMaximum.constant D))
      (terms (univ : Finset D)) (size ν g) (exponent univ) := by
  intro p hp
  have hp0 : 0 < p := by linarith
  have hi := (original_lp (bounded_kernels H hv p hp)).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at hi
  let c := SectionMaximum.constant D
  have hc : 0 ≤ c := SectionMaximum.constant_nn D
  let f (i : Index D) := p ^ exponent univ i * size ν g i
  have hf (i) : 0 ≤ f i := mul_nonneg (rpow_nonneg hp0.le _) (size_nn i)
  have hsum : 0 ≤ ∑ i ∈ terms (univ : Finset D), f i := sum_nonneg fun i _ => hf i
  refine ⟨hi,le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 c) hsum)⟩
  apply (Real.rpow_inv_le_iff_of_pos
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hc hsum) hp0).mpr
  rw [Real.mul_rpow hc hsum]
  refine (moment H hm hv hp).trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (sum_powers _ f hf (by linarith : 1 ≤ p))) (Real.rpow_nonneg hc _))
  refine sum_le_sum fun i _ => ?_
  unfold f
  rw [Real.mul_rpow (Real.rpow_nonneg hp0.le _) (size_nn i)]
  exact mul_le_mul_of_nonneg_left (maximal_moment_le H hm hv hp0 i)
    (Real.rpow_nonneg (Real.rpow_nonneg hp0.le _) _)

end SomeBounds.Decoupling.NativeSections
