import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-!
# Dual Sudakov minoration

We bound the size of every finite separated set before choosing a largest one.
Scaling the set by the square root of its log cardinality puts a fixed fraction
of the Gaussian mass outside the ball of half the scaled separation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace DualSudakov

variable {ι : Type} [Fintype ι]

private abbrev gauss (a : ι → ℝ) := Measure.pi fun i => gaussianReal (a i) 1

private def density (a x : ι → ℝ) : ℝ := ∏ i, gaussianPDFReal (a i) 1 (x i)

private lemma density_nonneg (a x : ι → ℝ) : 0 ≤ density a x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

private lemma density_integrable (a : ι → ℝ) :
    Integrable (density a) (Measure.pi fun _ : ι => (volume : Measure ℝ)) :=
  Integrable.fintype_prod (f := fun i => gaussianPDFReal (a i) 1)
    fun _ => integrable_gaussianPDFReal _ _

/-- Identify the product density on rectangles, then integrate it over any set. -/
private lemma gauss_real (a : ι → ℝ) (K : Set (ι → ℝ)) :
    (gauss a).real K = ∫ x in K, density a x ∂Measure.pi (fun _ : ι => (volume : Measure ℝ)) := by
  let ν := Measure.pi fun _ : ι => (volume : Measure ℝ)
  have h (S : Set (ι → ℝ)) :
      (ν.withDensity fun x => ENNReal.ofReal (density a x)) S =
        ENNReal.ofReal (∫ x in S, density a x ∂ν) := by
    rw [withDensity_apply', ofReal_integral_eq_lintegral_ofReal (density_integrable a).restrict
      (ae_of_all _ (density_nonneg a))]
  have eq : gauss a = ν.withDensity fun x => ENNReal.ofReal (density a x) := by
    apply Measure.pi_eq
    intro s _
    rw [h]
    unfold ν density
    rw [Measure.restrict_pi_pi]
    rw [integral_fintype_prod_eq_prod (fun i => gaussianPDFReal (a i) 1),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
    exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral _ one_ne_zero _).symm
  rw [measureReal_def, eq, h, ENNReal.toReal_ofReal (integral_nonneg (density_nonneg a))]

private lemma density_shift (a x : ι → ℝ) :
    density a x = density 0 x * exp (-(∑ i, a i ^ 2) / 2) * exp (∑ i, a i * x i) := by
  rw [← Finset.sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul, Real.exp_sum, Real.exp_sum]
  unfold density
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [gaussianPDFReal, Pi.zero_apply, NNReal.coe_one, mul_one, sub_zero,
    mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Averaging opposite translations cancels the linear term in the exponent. -/
private lemma two_shifts (K : Set (ι → ℝ)) (t : ι → ℝ) (ht : ∑ i, t i ^ 2 ≤ 1) (s : ℝ) :
    (2 * exp (-(s ^ 2) / 2)) * (gauss (0 : ι → ℝ)).real K ≤
      (gauss (s • t)).real K + (gauss ((-s) • t)).real K := by
  rw [gauss_real, gauss_real, gauss_real, ← integral_const_mul,
    ← integral_add (density_integrable _).restrict (density_integrable _).restrict]
  apply integral_mono ((density_integrable _).restrict.const_mul _)
    ((density_integrable _).restrict.add (density_integrable _).restrict)
  intro x
  let a := s • t
  have ha : ∑ i, a i ^ 2 ≤ s ^ 2 := by
    simp only [a, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg s) ht
  simp only [Pi.add_apply]
  rw [neg_smul, density_shift (s • t), density_shift (-(s • t))]
  simp only [Pi.neg_apply, neg_sq, neg_mul, Finset.sum_neg_distrib]
  let u := ∑ i, a i * x i
  have h : 2 ≤ exp u + exp (-u) := by linarith [add_one_le_exp u, add_one_le_exp (-u)]
  rw [← mul_add]
  calc
    _ = density 0 x * exp (-(s ^ 2) / 2) * 2 := by ring
    _ ≤ density 0 x * exp (-(∑ i, a i ^ 2) / 2) * (exp u + exp (-u)) := by
      have hn := density_nonneg (0 : ι → ℝ) x
      exact mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hn) h
        (by norm_num) (mul_nonneg hn (exp_pos _).le)

private lemma continuous_p (p : Seminorm ℝ (ι → ℝ)) : Continuous p :=
  continuousOn_univ.mp (p.convexOn.continuousOn isOpen_univ)

private lemma integrable_p (p : Seminorm ℝ (ι → ℝ)) :
    Integrable p (gauss (0 : ι → ℝ)) := by
  obtain ⟨C, _, hC⟩ := p.bound_of_continuous_normedSpace (continuous_p p)
  have hi : Integrable id (gauss (0 : ι → ℝ)) :=
    Integrable.of_eval fun i => integrable_eval (i := i) IsGaussian.integrable_id
  refine (hi.norm.const_mul C).mono' (continuous_p p).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (apply_nonneg p x)]
  exact hC x

private def packing (p : Seminorm ℝ (ι → ℝ)) (ε : ℝ) (T : Finset (ι → ℝ)) : Prop :=
  (∀ t ∈ T, ∑ i, t i ^ 2 ≤ 1) ∧ (T : Set (ι → ℝ)).Pairwise fun t u => ε < p (t - u)

/-- The translated half-radius balls are disjoint, for either sign of the scale. -/
private lemma translated_mass {p : Seminorm ℝ (ι → ℝ)} {ε : ℝ} {T : Finset (ι → ℝ)}
    (hT : packing p ε T) {s : ℝ} (hs : 0 < s) (u : ℝ) (hu : |u| = s) :
    ∑ t ∈ T, (gauss (u • t)).real {x | p x < s * ε / 2} ≤ 1 := by
  let K := {x | p x < s * ε / 2}
  have hK : MeasurableSet K := measurableSet_lt (continuous_p p).measurable measurable_const
  let A := fun t : ι → ℝ => (fun x => x + u • t) ⁻¹' K
  have eq (t : ι → ℝ) : (gauss (u • t)).real K = (gauss (0 : ι → ℝ)).real (A t) := by
    have mp : MeasurePreserving (fun x => x + u • t) (gauss (0 : ι → ℝ)) (gauss (u • t)) :=
      measurePreserving_pi _ _ (f := fun i x => x + (u • t) i) fun i =>
        ⟨by fun_prop, by rw [gaussianReal_map_add_const, Pi.zero_apply, zero_add]⟩
    rw [measureReal_def, ← mp.map_eq, Measure.map_apply mp.measurable hK]
    rfl
  have disj : (T : Set (ι → ℝ)).PairwiseDisjoint A := by
    intro t ht v hv hne
    apply Set.disjoint_left.mpr
    intro x hxt hxv
    change p (x + u • t) < s * ε / 2 at hxt
    change p (x + u • v) < s * ε / 2 at hxv
    have h := map_sub_le_add p (x + u • t) (x + u • v)
    rw [add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul, Real.norm_eq_abs, hu] at h
    linarith [mul_lt_mul_of_pos_left (hT.2 ht hv hne) hs]
  change ∑ t ∈ T, (gauss (u • t)).real K ≤ 1
  simp_rw [eq]
  exact (sum_measureReal_le_measureReal_univ (μ := gauss (0 : ι → ℝ))
    (fun t _ => hK.preimage (by fun_prop)) disj).trans_eq probReal_univ

private lemma packing_bound {p : Seminorm ℝ (ι → ℝ)} {ε : ℝ} (hε : 0 < ε)
    {T : Finset (ι → ℝ)} (hT : packing p ε T) :
    ε ^ 2 * log T.card ≤ (8 : ℝ) ^ 2 * (∫ x, p x ∂gauss (0 : ι → ℝ)) ^ 2 := by
  by_cases h : T.card ≤ 1
  · interval_cases T.card <;> simp <;> positivity
  have hc : (2 : ℝ) ≤ T.card := by exact_mod_cast (show 2 ≤ T.card by omega)
  have hc' : (0 : ℝ) < T.card := by linarith
  have hl : 0 < log T.card := Real.log_pos (by linarith)
  let s := √(log T.card)
  have hs : 0 < s := Real.sqrt_pos.mpr hl
  have hs2 : s ^ 2 = log T.card := Real.sq_sqrt hl.le
  let K := {x | p x < s * ε / 2}
  have hK : MeasurableSet K := measurableSet_lt (continuous_p p).measurable measurable_const
  let γ := gauss (0 : ι → ℝ)
  have hsum := Finset.sum_le_sum (s := T) fun t ht => two_shifts K t (hT.1 t ht) s
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hsum
  have hmass : (T.card : ℝ) * exp (-(s ^ 2) / 2) * γ.real K ≤ 1 := by
    have hpos := translated_mass hT hs s (abs_of_pos hs)
    have hneg := translated_mass hT hs (-s) (by rw [abs_neg, abs_of_pos hs])
    change (T.card : ℝ) * (2 * exp (-(s ^ 2) / 2) * γ.real K) ≤ _ at hsum
    linarith only [hsum, hpos, hneg]
  have heq : (T.card : ℝ) * exp (-(s ^ 2) / 2) = √(T.card : ℝ) := by
    rw [hs2, ← Real.exp_log hc', ← Real.exp_add, Real.log_exp]
    rw [show log T.card + -log T.card / 2 = log T.card / 2 by ring, Real.exp_half]
  rw [heq] at hmass
  have hroot : (4 : ℝ) / 3 ≤ √(T.card : ℝ) := by
    nlinarith [Real.sq_sqrt hc'.le, Real.sqrt_nonneg (T.card : ℝ)]
  have hout : 1 / 4 ≤ γ.real Kᶜ := by
    rw [measureReal_compl hK, probReal_univ]
    linarith [mul_le_mul_of_nonneg_right hroot (measureReal_nonneg (μ := γ) (s := K))]
  have hmean : ε * s ≤ 8 * ∫ x, p x ∂γ := by
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (apply_nonneg p))
      (integrable_p p) (s * ε / 2)
    have eq : Kᶜ = {x | s * ε / 2 ≤ p x} := by ext x; simp [K]
    rw [← eq] at hm
    linarith only [hm, mul_le_mul_of_nonneg_left hout (mul_pos hs hε).le]
  rw [← hs2, ← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_pos hε hs).le hmean 2

/-- Dual Sudakov minoration (Ledoux–Talagrand, 1991, eq. 3.15).
The packing argument also works for seminorms with a nontrivial kernel. -/
theorem dualSudakov :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (p : Seminorm ℝ (ι → ℝ)),
      (∀ x, p x = 0 → x = 0) → ∀ ε : ℝ, 0 < ε → ∃ T : Finset (ι → ℝ),
      (∀ x : ι → ℝ, ∑ i, x i ^ 2 ≤ 1 → ∃ t ∈ T, p (x - t) ≤ ε) ∧
      ε ^ 2 * Real.log T.card ≤ C ^ 2 *
        (∫ x, p x ∂Measure.pi (fun _ : ι => gaussianReal 0 1)) ^ 2 := by
  classical
  refine ⟨8, by norm_num, ?_⟩
  intro ι _ p _ ε hε
  let sizes := {n : ℕ | ∃ T, packing p ε T ∧ T.card = n}
  let B := (8 : ℝ) ^ 2 * (∫ x, p x ∂gauss (0 : ι → ℝ)) ^ 2 / ε ^ 2
  have hb : BddAbove sizes := by
    obtain ⟨m, hm⟩ := exists_nat_gt (exp B)
    refine ⟨m, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    by_cases h : T.card = 0
    · simp [h]
    have hlog : log T.card ≤ B := (le_div_iff₀' (by positivity)).mpr (packing_bound hε hT)
    have hle := (Real.log_le_iff_le_exp (by positivity)).mp hlog
    exact_mod_cast (hle.trans hm.le)
  have hn : sizes.Nonempty := ⟨0, ∅, by simp [packing]⟩
  obtain ⟨_, ⟨T, hT, rfl⟩, hmax⟩ := hb.exists_isGreatest_of_nonempty hn
  refine ⟨T, ?_, packing_bound hε hT⟩
  intro x hx
  by_contra! h
  have hnot : x ∉ T := fun hxT => (h x hxT).not_ge (by simpa using hε.le)
  have hins : packing p ε (insert x T) := by
    constructor
    · simpa only [Finset.forall_mem_insert] using And.intro hx hT.1
    · rw [Finset.coe_insert]
      let _ : Std.Symm (fun t u : ι → ℝ => ε < p (t - u)) :=
        ⟨fun t u htu => by rwa [map_sub_rev]⟩
      exact pairwise_insert_of_symm.mpr ⟨hT.2, fun t ht _ => h t ht⟩
  have hle := hmax (show (insert x T).card ∈ sizes from ⟨_, hins, rfl⟩)
  simp [Finset.card_insert_of_notMem hnot] at hle

end DualSudakov
