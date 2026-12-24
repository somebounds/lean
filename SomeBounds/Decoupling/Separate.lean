module

public import SomeBounds.Decoupling.SignedSlots
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Independent signs at the selected positions

Fix the observations. Sum the kernel over all completions of a tuple on
the selected positions. The resulting coefficients are symmetric because
every permutation of the selected positions extends to a permutation of
all positions. Decouple only the signs in this polynomial.
-/

open MeasureTheory Finset
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.Partial
open Hoeffding

variable {I K S : Type*} [Fintype I] {m r : ℕ} [Countable K] {p : ℝ}

def separate (s : Fin r ↪ Fin m) (h : (Fin m → S) → ℝ) (e : I → Fin r → Bool) (x : I → S) :=
  ∑ i : Fin m ↪ I, (∏ j, sign (e (i (s j)) j)) * h (x ∘ i)

def completeTuple (s : Fin r ↪ Fin m) (h : (Fin m → S) → ℝ) (x : I → S) (u : Fin r ↪ I) :=
  ∑ i : Fin m ↪ I, if s.trans i = u then h (x ∘ i) else 0

lemma complete_symm (s : Fin r ↪ Fin m) {h : (Fin m → S) → ℝ}
    (hs : ∀ z (q : Equiv.Perm (Fin m)), h (z ∘ q) = h z)
    (x : I → S) (u : Fin r ↪ I) (q : Equiv.Perm (Fin r)) :
    completeTuple s h x (q.toEmbedding.trans u) = completeTuple s h x u := by
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_extending_pair s (s ∘ q) s.injective
    (s.injective.comp q.injective)
  symm
  refine Fintype.sum_equiv (a.symm.embeddingCongr (Equiv.refl I)) _ _ fun i => ?_
  change (if s.trans i = u then h (x ∘ i) else 0) =
    if s.trans (a.toEmbedding.trans i) = q.toEmbedding.trans u then h ((x ∘ i) ∘ a) else 0
  have he : s.trans (a.toEmbedding.trans i) = q.toEmbedding.trans u ↔ s.trans i = u := by
    constructor
    · intro ht
      ext j
      obtain ⟨l,rfl⟩ := q.surjective j
      have hl : i (a (s l)) = u (q l) := DFunLike.congr_fun ht l
      rw [ha] at hl
      exact hl
    · intro ht
      ext j
      change i (a (s j)) = u (q j)
      rw [ha]
      exact DFunLike.congr_fun ht (q j)
  simp only [he,hs]

def signKernel (s : Fin r ↪ Fin m) (h : (Fin m → S) → ℝ) (x : I → S)
    (u : Fin r ↪ I) (z : Fin r → Bool) := (∏ j, sign (z j)) * completeTuple s h x u

lemma kernel_symm (s : Fin r ↪ Fin m) {h : (Fin m → S) → ℝ}
    (hs : ∀ z (q : Equiv.Perm (Fin m)), h (z ∘ q) = h z) (x : I → S) :
    SimultaneousSymmetry (signKernel s h x) := by
  intro u z q
  unfold signKernel
  rw [complete_symm s hs]
  exact congrArg (· * completeTuple s h x u) (Equiv.prod_comp q (fun j => sign (z j)))

lemma split_formula (s : Fin r ↪ Fin m) (h : (Fin m → S) → ℝ) (x : I → S)
    (e : I → Fin r → Bool) : decoupled (signKernel s h x) e = separate s h e x := by
  simp only [decoupled, orderedSum, signKernel, completeTuple, mul_sum]
  rw [sum_comm]
  simp [separate, mul_ite]

lemma shared_formula (s : Fin r ↪ Fin m) (h : (Fin m → S) → ℝ) (x : I → S)
    (e : I → Bool) : coupled (signKernel s h x) e = randomized (univ.map s) h e x := by
  change decoupled (signKernel s h x) (fun i _ => e i) = _
  rw [split_formula]
  simp only [separate, randomized, prod_map]

variable [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

def fair : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance fair_probability : IsProbabilityMeasure fair := by
  constructor
  simp [fair]
  exact ENNReal.inv_two_add_inv_two

lemma fair_singleton (b : Bool) : fair {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [fair]

lemma fair_average (F : (I → Bool) → ℝ≥0∞) :
    (∫⁻ e, F e ∂law I fair) =
      ∑ e, ENNReal.ofReal (Fintype.card (I → Bool) : ℝ)⁻¹ * F e := by
  rw [lintegral_fintype]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_comm]
  congr 1
  simp [law, Measure.pi_singleton, fair_singleton,
    ENNReal.ofReal_inv_of_pos, ENNReal.inv_pow]

lemma separate_measurable (s : Fin r ↪ Fin m) {h : (Fin m → S) → ℝ} (hh : Measurable h)
    (e : I → Fin r → Bool) : Measurable (separate s h e) :=
  Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (hh.comp (Measurable.of_eval fun j => measurable_pi_apply (i j)))

def separateMoment (p : ℝ) (ν : Measure S) (s : Fin r ↪ Fin m) (I : Type*) [Fintype I]
    (H : K → (Fin m → S) → ℝ) :=
  ∫⁻ e, moment p (law I ν) (fun k => separate s (H k) e) ∂law I (law (Fin r) fair)

lemma swap_moment {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (F : A → K → (I → S) → ℝ)
    (hm : ∀ e k, Measurable (F e k)) :
    (∫⁻ e, moment p (law I ν) (F e) ∂ρ) =
    ∫⁻ x, moment p ρ (fun k e => F e k x) ∂law I ν := by
  exact lintegral_lintegral_swap
    (measurable_from_prod_countable_right fun e =>
      Measurable.iSup fun k => ((hm e k).norm.pow_const p).ennreal_ofReal).aemeasurable

omit [MeasurableSpace S] in
lemma frozen_forward (s : Fin r ↪ Fin m) (hr : 0 < r) (hp : 1 ≤ p)
    (H : K → (Fin m → S) → ℝ) (x : I → S) :
    moment p (law I fair) (fun k e => randomized (univ.map s) (H k) e x) ≤
      ENNReal.ofReal (((2 * (r : ℝ) - 1)^r)^p) *
        moment p (law I (law (Fin r) fair)) (fun k e => separate s (H k) e x) := by
  have hc : 0 ≤ (2 * (r : ℝ) - 1)^r :=
    pow_nonneg (by linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr]) _
  rw [← real_scale hc]
  have h := Maxima.forward (fun _ : I => fair) (fun k => signKernel s (H k) x)
    (fun _ _ => measurable_of_countable _) (Φ := fun t => t^p)
    (fun _ ht => Real.rpow_nonneg ht _)
    (fun _ ha _ _ hab => Real.rpow_le_rpow ha hab (by linarith)) (convexOn_rpow hp) hr
  simpa only [moment, law, shared_formula, split_formula, Real.norm_eq_abs] using h

omit [MeasurableSpace S] in
lemma frozen_reverse (s : Fin r ↪ Fin m) (hr : 0 < r) (hp : 1 ≤ p)
    (H : K → (Fin m → S) → ℝ) (hs : ∀ k z (q : Equiv.Perm (Fin m)), H k (z ∘ q) = H k z)
    (x : I → S) :
    moment p (law I (law (Fin r) fair)) (fun k e => separate s (H k) e x) ≤
      ENNReal.ofReal ((reverseConstant r)^p) *
        moment p (law I fair) (fun k e => randomized (univ.map s) (H k) e x) := by
  rw [← real_scale (reverseConstant_pos hr).le]
  have h := Maxima.reverse (fun _ : I => fair) (fun k => signKernel s (H k) x)
    (fun _ _ => measurable_of_countable _) (Φ := fun t => t^p)
    (fun _ ht => Real.rpow_nonneg ht _)
    (fun _ ha _ _ hab => Real.rpow_le_rpow ha hab (by linarith)) (convexOn_rpow hp)
    hr (fun k => kernel_symm s (hs k) x)
  simpa only [moment, law, shared_formula, split_formula, Real.norm_eq_abs] using h

lemma shared_at_data (s : Fin r ↪ Fin m) (H : K → (Fin m → S) → ℝ)
    (hm : ∀ k, Measurable (H k)) :
    randomizedMoment (I := I) p (law I ν) (fun e k => randomized (univ.map s) (H k) e) =
    ∫⁻ x, moment p (law I fair) (fun k e => randomized (univ.map s) (H k) e x) ∂law I ν := by
  rw [← swap_moment (law I fair) (fun e k => randomized (univ.map s) (H k) e)
    (fun e k => by
      have he : randomized (univ.map s) (H k) e = separate s (H k) (fun i _ => e i) := by
        funext x
        simp only [randomized, separate, prod_map]
      rw [he]
      exact separate_measurable s (hm k) _), fair_average]
  rfl

lemma separate_at_data (s : Fin r ↪ Fin m) (H : K → (Fin m → S) → ℝ)
    (hm : ∀ k, Measurable (H k)) :
    separateMoment p ν s I H =
    ∫⁻ x, moment p (law I (law (Fin r) fair)) (fun k e => separate s (H k) e x) ∂law I ν :=
  swap_moment _ _ (fun e k => separate_measurable s (hm k) e)

/-- Split the signs even when the original kernels are not symmetric. -/
theorem to_separate (s : Fin r ↪ Fin m) (hr : 0 < r) (hp : 1 ≤ p)
    (H : K → (Fin m → S) → ℝ) (hm : ∀ k, Measurable (H k)) :
    randomizedMoment (I := I) p (law I ν) (fun e k => randomized (univ.map s) (H k) e) ≤
      ENNReal.ofReal (((2 * (r : ℝ) - 1)^r)^p) * separateMoment p ν s I H := by
  rw [shared_at_data s H hm, separate_at_data s H hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (frozen_forward s hr hp H)

/-- Restore shared signs under symmetry. -/
theorem from_separate (s : Fin r ↪ Fin m) (hr : 0 < r) (hp : 1 ≤ p)
    (H : K → (Fin m → S) → ℝ) (hm : ∀ k, Measurable (H k))
    (hs : ∀ k z (q : Equiv.Perm (Fin m)), H k (z ∘ q) = H k z) :
    separateMoment p ν s I H ≤
      ENNReal.ofReal ((reverseConstant r)^p) *
        randomizedMoment (I := I) p (law I ν) (fun e k => randomized (univ.map s) (H k) e) := by
  rw [separate_at_data s H hm, shared_at_data s H hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (frozen_reverse s hr hp H hs)

/-- Control the original process by independent signs on r positions
when the averages below order r vanish. -/
theorem separate_lower (s : Fin r ↪ Fin m) (hr : 0 < r) (hp : 1 ≤ p)
    (H : K → (Fin m → S) → ℝ) (hm : ∀ k, Measurable (H k))
    (hi : ∀ k, Integrable (H k) (law (Fin m) ν))
    (hs : ∀ k z (q : Equiv.Perm (Fin m)), H k (z ∘ q) = H k z)
    (hz : ∀ k, degenerate ν r (H k)) :
    moment p (law I ν) (fun k => U (H k)) ≤
      ENNReal.ofReal ((recoveryCost m r)^p) *
        (ENNReal.ofReal (((2 * (r : ℝ) - 1)^r)^p) * separateMoment p ν s I H) := by
  have hcard : (univ.map s).card = r := by simp
  have ha := lower (I := I) (univ.map s) hp H hm hi hs (by rwa [hcard])
  rw [hcard] at ha
  exact ha.trans (mul_le_mul_right (to_separate s hr hp H hm) _)

/-- The reverse inequality only needs symmetry and integrability. -/
theorem separate_upper (s : Fin r ↪ Fin m) (hr : 0 < r) (hp : 1 ≤ p)
    (H : K → (Fin m → S) → ℝ) (hm : ∀ k, Measurable (H k))
    (hi : ∀ k, Integrable (H k) (law (Fin m) ν))
    (hs : ∀ k z (q : Equiv.Perm (Fin m)), H k (z ∘ q) = H k z) :
    separateMoment p ν s I H ≤
      ENNReal.ofReal ((reverseConstant r)^p) * (ENNReal.ofReal ((colorConstant Bool m)^p) *
        moment p (law I ν) (fun k => U (H k))) :=
  (from_separate s hr hp H hm hs).trans
    (mul_le_mul_right (upper (univ.map s) hp H hm hi hs) _)

end SomeBounds.Decoupling.Partial
