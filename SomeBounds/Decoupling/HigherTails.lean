module

public import SomeBounds.Decoupling.FourTerms
public import Mathlib.Order.Partition.Finpartition

/-!
# From finitely many moment terms to a tail bound

For a positive order d, a subset I of the slots and a partition of I
into k blocks contribute the exponent d - |I| + k/2. It is convenient
to allow any finite collection of exponents at least one half.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.HigherTails

variable {Ω L E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup E] {Z : Ω → E}
variable {s : Finset L} {K t r p : ℝ} {a q : L → ℝ}

/-- The sum of moment terms is an input. The exponents may vary with
the index, and the coefficients may vanish. -/
def Bound (μ : Measure Ω) (Z : Ω → E) (K : ℝ) (s : Finset L) (a q : L → ℝ) :=
  ∀ p : ℝ, 2 ≤ p → Integrable (fun x => ‖Z x‖ ^ p) μ ∧
    (∫ x, ‖Z x‖ ^ p ∂μ) ^ p⁻¹ ≤ K * ∑ i ∈ s, p ^ q i * a i

lemma markov (h : Bound μ Z K s a q) (hp : 2 ≤ p) (ht : 0 < t)
    (hle : Real.exp 1 * (K * ∑ i ∈ s, p ^ q i * a i) ≤ t) :
    μ.real {x | t ≤ ‖Z x‖} ≤ Real.exp (-p) := by
  obtain ⟨hi,hm⟩ := h p hp
  have hb := hm.trans ((le_div_iff₀ (Real.exp_pos 1)).mpr ((mul_comm _ _).le.trans hle))
  have hk := FourTerms.markov_exp (Z := fun x => ‖Z x‖) (p := p) (μ := μ)
    (by linarith) ht
  simp only [abs_of_nonneg (norm_nonneg _)] at hk
  exact hk hi hb

/-- Use a strict inequality at the natural threshold. If the threshold
vanishes, the moment hypothesis forces the norm to vanish almost surely. -/
theorem at_order (h : Bound μ Z K s a q) (hp : 2 ≤ p) :
    μ.real {x | Real.exp 1 * (K * ∑ i ∈ s, p ^ q i * a i) < ‖Z x‖} ≤ Real.exp (-p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hi,hm⟩ := h p hp
  have hn (x) : 0 ≤ ‖Z x‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  have hv : 0 ≤ ∫ x, ‖Z x‖ ^ p ∂μ := integral_nonneg hn
  have hz := (Real.rpow_nonneg hv _).trans hm
  rcases hz.eq_or_lt with he | ht
  · have h0 := (Real.rpow_inv_le_iff_of_pos hv le_rfl hp0).mp (hm.trans_eq he.symm)
    rw [Real.zero_rpow hp0.ne'] at h0
    have hae := (integral_eq_zero_iff_of_nonneg hn hi).mp (le_antisymm h0 hv)
    have heq : ∀ᵐ x ∂μ, ‖Z x‖ = 0 := by
      filter_upwards [hae] with x hx
      change ‖Z x‖ ^ p = 0 at hx
      exact (Real.rpow_eq_zero (norm_nonneg _) hp0.ne').mp hx
    have hm0 : μ {x | 0 < ‖Z x‖} = 0 := by
      refine measure_mono_null (t := {x | ¬ ‖Z x‖ = 0}) (fun _ hx => ne_of_gt hx) ?_
      exact ae_iff.mp heq
    rw [← he, mul_zero, Measure.real, hm0, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · let u := Real.exp 1 * (K * ∑ i ∈ s, p ^ q i * a i)
    have hsub : {x | u < ‖Z x‖} ⊆ {x | u ≤ ‖Z x‖} :=
      fun x hx => (show u < ‖Z x‖ from hx).le
    exact (measureReal_mono hsub).trans (markov h hp (mul_pos (Real.exp_pos _) ht) le_rfl)

def cost (K : ℝ) (s : Finset L) := Real.exp 1 * K * s.card

/-- A single rescaling works simultaneously for every power at least 1/2. -/
theorem tail (h : Bound μ Z K s a q) (hK : 1 ≤ K) (hs : s.Nonempty)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hq : ∀ i ∈ s, 1/2 ≤ q i)
    (ht : 0 < t) (hr : 0 ≤ r) (hmin : ∀ i ∈ s, a i = 0 ∨ r ≤ (t/a i) ^ (q i)⁻¹) :
    μ.real {x | t ≤ ‖Z x‖} ≤ Real.exp (2 - r / (cost K s)^2) := by
  have hn : 1 ≤ (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hM : 1 ≤ cost K s :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hK) hn
  let u := r / (cost K s)^2
  rcases le_total 2 u with hu | hu
  · have hc (i) (hi : i ∈ s) : cost K s * (u ^ q i * a i) ≤ t :=
      FourTerms.scaled_term hM ht hr (hq i hi) (ha i hi) (hmin i hi)
    have ht' : Real.exp 1 * (K * ∑ i ∈ s, u ^ q i * a i) ≤ t := by
      have hsum := sum_le_sum hc
      rw [← mul_sum, sum_const, nsmul_eq_mul, cost] at hsum
      apply le_of_mul_le_mul_left _ (show 0 < (s.card : ℝ) by linarith)
      linarith only [hsum]
    exact (markov h hu ht ht').trans (Real.exp_le_exp.mpr (show -u ≤ 2-u by linarith))
  · exact measureReal_le_one.trans (Real.one_le_exp (sub_nonneg.mpr hu))

variable {I : Type*}

/-- A subset of the d slots together with a partition of it. -/
abbrev Index (I : Type*) := Σ b : Finset I, Finpartition b

def terms (d : Finset I) : Finset (Index I) := d.powerset.sigma fun _ => univ

def exponent (d : Finset I) (i : Index I) : ℝ :=
  ((d \ i.1).card : ℝ) + (i.2.parts.card : ℝ)/2

lemma terms_nonempty (d : Finset I) : (terms d).Nonempty :=
  ⟨⟨∅, Finpartition.empty (Finset I)⟩, mem_sigma.mpr ⟨mem_powerset.mpr (empty_subset _), mem_univ _⟩⟩

lemma exponent_lower {d : Finset I} (hd : d.Nonempty) (i : Index I) :
    1/2 ≤ exponent d i := by
  unfold exponent
  by_cases hi : i.1 = ∅
  · rw [show d \ i.1 = d by rw [hi, sdiff_empty]]
    have h : 1 ≤ (d.card : ℝ) := by exact_mod_cast card_pos.mpr hd
    linarith [Nat.cast_nonneg (α := ℝ) i.2.parts.card]
  · have hn := i.2.parts_nonempty (by simpa only [bot_eq_empty] using hi)
    have h : 1 ≤ (i.2.parts.card : ℝ) := by exact_mod_cast card_pos.mpr hn
    linarith [Nat.cast_nonneg (α := ℝ) (d \ i.1).card]

theorem partition_tail {d : Finset I} {A : Index I → ℝ}
    (hd : d.Nonempty) (hK : 1 ≤ K) (h : Bound μ Z K (terms d) A (exponent d))
    (ha : ∀ i ∈ terms d, 0 ≤ A i) (ht : 0 < t) (hr : 0 ≤ r)
    (hmin : ∀ i ∈ terms d, A i = 0 ∨
      r ≤ (t / A i) ^ (2 / ((i.2.parts.card : ℝ) + 2 * (d \ i.1).card))) :
    μ.real {x | t ≤ ‖Z x‖} ≤ Real.exp (2 - r / (cost K (terms d))^2) := by
  apply tail h hK (terms_nonempty d) ha (fun i _ => exponent_lower hd i) ht hr
  intro i hi
  have he : (exponent d i)⁻¹ =
      2 / ((i.2.parts.card : ℝ) + 2 * (d \ i.1).card) := by
    rw [show exponent d i = ((i.2.parts.card : ℝ) + 2 * (d \ i.1).card)/2 by unfold exponent; ring,
      inv_div]
  rw [he]
  exact hmin i hi

end SomeBounds.Decoupling.HigherTails
