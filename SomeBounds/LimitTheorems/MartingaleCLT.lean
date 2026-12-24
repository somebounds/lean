/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import SomeBounds.LimitTheorems.MartingalePredictable
public import SomeBounds.LimitTheorems.MartingaleMcLeish

/-! # The martingale central limit theorem (Hall and Heyde, Corollary 3.1)

Rows live on varying probability spaces `(Ωr n, P n)` with filtrations
`F n`. Let `x n i` (`i < k n`) be a square-integrable martingale difference
array: `x n i` is `F n (i+1)`-measurable and `E[x n i | F n i] = 0`. Suppose
* (V) `∑_{i<k} E[xᵢ² | F i] → 1` in probability, and
* (L) `∑_{i<k} E[xᵢ² 1{|xᵢ| > ε} | F i] → 0` in probability for every `ε > 0`.

Then (`hall_heyde`)
* `∑_{i<k} xᵢ →d N(0,1)` (Hall and Heyde 1980, Corollary 3.1), and
* `∑_{i<k} xᵢ² - ∑_{i<k} E[xᵢ² | F i] → 0` in probability (the terminal-time
  consequence of Hall and Heyde 1980, Theorem 2.23).

The proof stops the array at the predictable time where the conditional
variances first exceed two (`MartingalePredictable`), checks McLeish's
conditions for the stopped array (`MartingaleQV`, Markov), applies
`mcleish_clt`, and removes the stopping with Slutsky on varying spaces.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace InferenceToolkit

variable {Ωr : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ωr n)]
  {P : (n : ℕ) → Measure (Ωr n)} [∀ n, IsProbabilityMeasure (P n)]

/-- Sum of two remainders vanishing in probability vanishes in probability. -/
theorem vanishes_add₂ {X Y : (n : ℕ) → Ωr n → ℝ} (hX : VanishesInProbability P atTop X)
    (hY : VanishesInProbability P atTop Y) :
    VanishesInProbability P atTop (fun n ω ↦ X n ω + Y n ω) := by
  intro ε hε
  have h := (hX (ε / 2) (by positivity)).add (hY (ε / 2) (by positivity))
  rw [add_zero] at h
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hcon hω
  linarith [abs_add_le (X n ω) (Y n ω)]

/-- A set inclusion off a null set does not increase probability. -/
theorem measureReal_mono_ae' {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- **Hall–Heyde Corollary 3.1 and Theorem 2.23 for arrays on varying spaces.** -/
theorem hall_heyde (F : (n : ℕ) → ℕ → MeasurableSpace (Ωr n)) (hF : ∀ n, Monotone (F n))
    (hFle : ∀ n j, F n j ≤ mΩ n) (k : ℕ → ℕ) (x : (n : ℕ) → ℕ → Ωr n → ℝ)
    (hxm : ∀ n i, StronglyMeasurable[F n (i + 1)] (x n i))
    (hx2 : ∀ n i, MemLp (x n i) 2 (P n)) (hmds : ∀ n i, (P n)[x n i | F n i] =ᵐ[P n] 0)
    (hV : VanishesInProbability P atTop
      (fun n ω ↦ ∑ i ∈ range (k n), ((P n)[fun ω ↦ (x n i ω) ^ 2 | F n i]) ω - 1))
    (hL : ∀ ε > (0 : ℝ), VanishesInProbability P atTop
      (fun n ω ↦ ∑ i ∈ range (k n), ((P n)[fun ω ↦ largeSq ε (x n i ω) | F n i]) ω)) :
    TendstoInDistribution (fun n ω ↦ ∑ i ∈ range (k n), x n i ω) atTop id P
        (gaussianReal 0 1) ∧
      VanishesInProbability P atTop (fun n ω ↦ ∑ i ∈ range (k n), (x n i ω) ^ 2 -
        ∑ i ∈ range (k n), ((P n)[fun ω ↦ (x n i ω) ^ 2 | F n i]) ω) := by
  -- notation
  let y : (n : ℕ) → ℕ → Ωr n → ℝ := fun n ↦ predStop (P := P n) (F n) (x n)
  let a : (n : ℕ) → ℕ → Ωr n → ℝ := fun n ↦ predInd (P := P n) (F n) (x n)
  let v : (n : ℕ) → ℕ → Ωr n → ℝ := fun n ↦ condVarSeq (P := P n) (F n) (x n)
  let vp : (n : ℕ) → ℕ → Ωr n → ℝ := fun n ↦ condVarPos (P := P n) (F n) (x n)
  let ℓ : ℝ → (n : ℕ) → ℕ → Ωr n → ℝ := fun ε n i ↦ (P n)[fun ω ↦ largeSq ε (x n i ω) | F n i]
  have hxmeas : ∀ n i, Measurable (x n i) := fun n i ↦ ((hxm n i).mono (hFle n _)).measurable
  have hym : ∀ n i, StronglyMeasurable[F n (i + 1)] (y n i) := fun n i ↦
    stronglyMeasurable_predStop (P := P n) (F n) (hF n) (x n) (hxm n) i
  have hymeas : ∀ n i, Measurable (y n i) := fun n i ↦ ((hym n i).mono (hFle n _)).measurable
  have hy2 : ∀ n i, MemLp (y n i) 2 (P n) := fun n i ↦
    memLp_predStop (P := P n) (F n) (hF n) (hFle n) (x n) (hxm n) (hx2 n) i
  have hymds : ∀ n i, (P n)[y n i | F n i] =ᵐ[P n] 0 := fun n i ↦
    predStop_mds (P := P n) (F n) (hF n) (hFle n) (x n) (hx2 n) (hmds n) i
  have ha01 : ∀ n i ω, a n i ω = 0 ∨ a n i ω = 1 := fun n i ω ↦
    predInd_mem (P := P n) (F n) (x n) i ω
  have ha0 : ∀ n i ω, 0 ≤ a n i ω := fun n i ω ↦ by rcases ha01 n i ω with h | h <;> simp [h]
  have ha1 : ∀ n i ω, a n i ω ≤ 1 := fun n i ω ↦ by rcases ha01 n i ω with h | h <;> simp [h]
  -- a.e. facts, uniformly over the finitely many indices of a row
  have hvae : ∀ n, ∀ᵐ ω ∂P n, ∀ i ∈ range (k n), vp n i ω = v n i ω := fun n ↦
    (eventually_all_finset _).mpr fun i _ ↦ condVarPos_ae_eq (P := P n) (F n) (x n) i
  have hℓv : ∀ ε, ∀ n, ∀ᵐ ω ∂P n, ∀ i ∈ range (k n), 0 ≤ ℓ ε n i ω ∧ ℓ ε n i ω ≤ v n i ω := by
    intro ε n
    refine (eventually_all_finset _).mpr fun i _ ↦ ?_
    have hsq := (hx2 n i).integrable_sq
    have hlg : Integrable (fun ω ↦ largeSq ε (x n i ω)) (P n) :=
      hsq.mono' ((measurable_largeSq ε).comp (hxmeas n i)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (largeSq_nonneg _ _)]; exact largeSq_le_sq _ _)
    filter_upwards [condExp_nonneg (m := F n i) (μ := P n)
        (ae_of_all _ fun ω ↦ largeSq_nonneg ε (x n i ω)),
      condExp_mono (m := F n i) hlg hsq (ae_of_all _ fun ω ↦ largeSq_le_sq ε (x n i ω))]
      with ω h1 h2
    exact ⟨h1, h2⟩
  have hysq : ∀ n, ∀ᵐ ω ∂P n, ∀ i ∈ range (k n),
      ((P n)[fun ω ↦ (y n i ω) ^ 2 | F n i]) ω = a n i ω * v n i ω := fun n ↦
    (eventually_all_finset _).mpr fun i _ ↦
      condExp_sq_predStop (P := P n) (F n) (hF n) (hFle n) (x n) (hx2 n) i
  have hylarge : ∀ ε, 0 ≤ ε → ∀ n, ∀ᵐ ω ∂P n, ∀ i ∈ range (k n),
      ((P n)[fun ω ↦ largeSq ε (y n i ω) | F n i]) ω = a n i ω * ℓ ε n i ω := fun ε hε n ↦
    (eventually_all_finset _).mpr fun i _ ↦
      condExp_largeSq_predStop (P := P n) (F n) (hF n) (hFle n) (x n) (hxm n) (hx2 n) hε i
  -- the good event `∑ vp ≤ 2`
  have hgood : Tendsto (fun n ↦ (P n).real {ω | 2 < ∑ i ∈ range (k n), vp n i ω}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hV 1 one_pos)
    refine measureReal_mono_ae' ((hvae n).mono fun ω hω hmem ↦ ?_)
    have h2 : 2 < ∑ i ∈ range (k n), v n i ω := by
      rw [← Finset.sum_congr rfl hω]; exact hmem
    show 1 ≤ ‖∑ i ∈ range (k n), v n i ω - 1‖
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hag : ∀ n ω, ∑ i ∈ range (k n), vp n i ω ≤ 2 → ∀ i < k n, a n i ω = 1 :=
    fun n ω h i hi ↦ predInd_eq_one (P := P n) (F n) (x n) h hi
  have hsumav : ∀ n ω, ∑ i ∈ range (k n), a n i ω * vp n i ω ≤ 2 := fun n ω ↦
    sum_predInd_mul_le (P := P n) (F n) (x n) (k n) ω
  -- the conditional Lindeberg terms of the stopped array have vanishing expectation
  have hLy_le : ∀ ε, 0 ≤ ε → ∀ n,
      ∑ i ∈ range (k n), ∫ ω, largeSq ε (y n i ω) ∂P n =
        ∫ ω, ∑ i ∈ range (k n), a n i ω * ℓ ε n i ω ∂P n := by
    intro ε hε n
    have hlgy : ∀ i, Integrable (fun ω ↦ largeSq ε (y n i ω)) (P n) := fun i ↦
      (hy2 n i).integrable_sq.mono' ((measurable_largeSq ε).comp (hymeas n i)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (largeSq_nonneg _ _)]; exact largeSq_le_sq _ _)
    have hci : ∀ i ∈ range (k n),
        Integrable (fun ω ↦ ((P n)[fun ω ↦ largeSq ε (y n i ω) | F n i]) ω) (P n) :=
      fun i _ ↦ integrable_condExp
    calc ∑ i ∈ range (k n), ∫ ω, largeSq ε (y n i ω) ∂P n
        = ∑ i ∈ range (k n), ∫ ω, ((P n)[fun ω ↦ largeSq ε (y n i ω) | F n i]) ω ∂P n :=
          Finset.sum_congr rfl fun i _ ↦ (integral_condExp (hFle n i)).symm
      _ = ∫ ω, ∑ i ∈ range (k n), ((P n)[fun ω ↦ largeSq ε (y n i ω) | F n i]) ω ∂P n :=
          (integral_finsetSum _ hci).symm
      _ = ∫ ω, ∑ i ∈ range (k n), a n i ω * ℓ ε n i ω ∂P n := by
          refine integral_congr_ae ((hylarge ε hε n).mono fun ω hω ↦ ?_)
          exact Finset.sum_congr rfl hω
  have hLy_bd : ∀ ε, 0 ≤ ε → ∀ n, ∀ᵐ ω ∂P n,
      0 ≤ ∑ i ∈ range (k n), a n i ω * ℓ ε n i ω ∧
      ∑ i ∈ range (k n), a n i ω * ℓ ε n i ω ≤ 2 ∧
      ∑ i ∈ range (k n), a n i ω * ℓ ε n i ω ≤ ∑ i ∈ range (k n), ℓ ε n i ω := by
    intro ε hε n
    filter_upwards [hℓv ε n] with ω hω
    refine ⟨Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha0 n i ω) (hω i hi).1, ?_, ?_⟩
    · refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (hsumav n ω)
      exact mul_le_mul_of_nonneg_left ((hω i hi).2.trans (le_max_left _ _)) (ha0 n i ω)
    · exact Finset.sum_le_sum fun i hi ↦
        mul_le_of_le_one_left (hω i hi).1 (ha1 n i ω)
  have hLy : ∀ ε > (0 : ℝ),
      Tendsto (fun n ↦ ∑ i ∈ range (k n), ∫ ω, largeSq ε (y n i ω) ∂P n) atTop (𝓝 0) := by
    intro ε hε
    rw [Metric.tendsto_nhds]
    intro γ hγ
    have hP := (Metric.tendsto_nhds.mp (hL ε hε (γ / 2) (by positivity))) (γ / 4) (by positivity)
    filter_upwards [hP] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
    rw [hLy_le ε hε.le n, Real.dist_eq, sub_zero]
    have hLm : Measurable fun ω ↦ ∑ i ∈ range (k n), ℓ ε n i ω :=
      Finset.measurable_fun_sum _ fun i _ ↦ (stronglyMeasurable_condExp.mono (hFle n i)).measurable
    have hset : MeasurableSet {ω | γ / 2 ≤ ‖∑ i ∈ range (k n), ℓ ε n i ω‖} :=
      measurableSet_le measurable_const hLm.norm
    have hbound : ∀ᵐ ω ∂P n, ∑ i ∈ range (k n), a n i ω * ℓ ε n i ω ≤
        γ / 2 + 2 * {ω | γ / 2 ≤ ‖∑ i ∈ range (k n), ℓ ε n i ω‖}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      filter_upwards [hLy_bd ε hε.le n] with ω ⟨h0, h2, hL'⟩
      by_cases hω : ω ∈ {ω | γ / 2 ≤ ‖∑ i ∈ range (k n), ℓ ε n i ω‖}
      · rw [Set.indicator_of_mem hω]; linarith
      · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
        simp only [Set.mem_ofPred_eq, not_le, Real.norm_eq_abs] at hω
        linarith [le_abs_self (∑ i ∈ range (k n), ℓ ε n i ω)]
    have hint : Integrable (fun ω ↦ γ / 2 + 2 * {ω | γ / 2 ≤ ‖∑ i ∈ range (k n), ℓ ε n i ω‖}.indicator (fun _ ↦ (1 : ℝ)) ω)
        (P n) := (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hset).const_mul 2)
    have hnn : 0 ≤ ∫ ω, ∑ i ∈ range (k n), a n i ω * ℓ ε n i ω ∂P n :=
      integral_nonneg_of_ae ((hLy_bd ε hε.le n).mono fun ω h ↦ h.1)
    rw [abs_of_nonneg hnn]
    calc ∫ ω, ∑ i ∈ range (k n), a n i ω * ℓ ε n i ω ∂P n
        ≤ ∫ ω, (γ / 2 + 2 * {ω | γ / 2 ≤ ‖∑ i ∈ range (k n), ℓ ε n i ω‖}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P n :=
          integral_mono_of_nonneg ((hLy_bd ε hε.le n).mono fun ω h ↦ h.1) hint hbound
      _ = γ / 2 + 2 * (P n).real {ω | γ / 2 ≤ ‖∑ i ∈ range (k n), ℓ ε n i ω‖} := by
          have hI : ∫ ω, {ω | γ / 2 ≤ ‖∑ i ∈ range (k n), ℓ ε n i ω‖}.indicator
              (fun _ ↦ (1 : ℝ)) ω ∂P n = (P n).real {ω | γ / 2 ≤ ‖∑ i ∈ range (k n), ℓ ε n i ω‖} := by
            rw [integral_indicator hset]; simp
          have hI2 : Integrable (fun ω ↦ 2 * {ω | γ / 2 ≤ ‖∑ i ∈ range (k n), ℓ ε n i ω‖}.indicator
              (fun _ ↦ (1 : ℝ)) ω) (P n) :=
            ((integrable_const (1 : ℝ)).indicator hset).const_mul 2
          rw [integral_add (integrable_const _) hI2, integral_const_mul, hI]
          simp
      _ < γ := by linarith
  have haℓint : ∀ ε n i, Integrable (fun ω ↦ a n i ω * ℓ ε n i ω) (P n) := by
    intro ε n i
    refine (integrable_condExp (m := F n i) (μ := P n)
      (f := fun ω ↦ largeSq ε (x n i ω))).mono
      (((stronglyMeasurable_predInd (P := P n) (F n) (hF n) (x n) i).mono
        (hFle n i)).aestronglyMeasurable.mul (stronglyMeasurable_condExp.mono (hFle n i)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    simp only [norm_mul]
    rcases ha01 n i ω with h | h <;> rw [h] <;> simp [ℓ]
  have hLy2 : ∀ ε, 0 ≤ ε → ∀ n, ∑ i ∈ range (k n), ∫ ω, largeSq ε (y n i ω) ∂P n ≤ 2 := by
    intro ε hε n
    rw [hLy_le ε hε n]
    calc _ ≤ ∫ _ω, (2 : ℝ) ∂P n :=
          integral_mono_ae (integrable_finsetSum _ fun i _ ↦ haℓint ε n i)
            (integrable_const 2) ((hLy_bd ε hε n).mono fun ω h ↦ h.2.1)
      _ = 2 := by simp
  -- y agrees with x on the good event
  have hyx : ∀ n ω, ∑ i ∈ range (k n), vp n i ω ≤ 2 → ∀ i < k n, y n i ω = x n i ω := by
    intro n ω h i hi
    have h1 : predInd (P := P n) (F n) (x n) i ω = 1 := hag n ω h i hi
    show predInd (P := P n) (F n) (x n) i ω * x n i ω = x n i ω
    rw [h1, one_mul]
  -- conditional variances of the stopped array have sum at most two
  have hW : ∀ n, ∀ᵐ ω ∂P n, ∑ i ∈ range (k n), ((P n)[fun ω ↦ (y n i ω) ^ 2 | F n i]) ω ≤ 2 := by
    intro n
    filter_upwards [hysq n] with ω hω
    rw [Finset.sum_congr rfl hω]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (hsumav n ω)
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (ha0 n i ω)
  -- (T1) square sums against conditional variances, stopped array
  have hT1 : VanishesInProbability P atTop (fun n ω ↦ ∑ i ∈ range (k n), (y n i ω) ^ 2 -
      ∑ i ∈ range (k n), ((P n)[fun ω ↦ (y n i ω) ^ 2 | F n i]) ω) := by
    intro τ hτ
    rw [Metric.tendsto_nhds]
    intro η hη
    set ε := τ * Real.sqrt η / 8 with hεdef
    have hε : 0 < ε := by positivity
    have hε2 : 32 * ε ^ 2 / τ ^ 2 = η / 2 := by
      rw [hεdef, div_pow, mul_pow, Real.sq_sqrt hη.le]; field_simp; ring
    have hev := (Metric.tendsto_nhds.mp (hLy ε hε)) (η * τ / 16) (by positivity)
    filter_upwards [hev] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    have hbd := qv_row_bound (F n) (hFle n) (y n) (hym n) (hF n) (hy2 n) (k n) (hW n) hε hτ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hset : {ω | τ ≤ ‖∑ i ∈ range (k n), (y n i ω) ^ 2 -
        ∑ i ∈ range (k n), ((P n)[fun ω ↦ (y n i ω) ^ 2 | F n i]) ω‖} =
        {ω | τ ≤ |∑ i ∈ range (k n), (y n i ω) ^ 2 -
        ∑ i ∈ range (k n), ((P n)[fun ω ↦ (y n i ω) ^ 2 | F n i]) ω|} := by
      ext ω; simp [Real.norm_eq_abs]
    rw [hset]
    have h4 : 4 / τ * ∑ i ∈ range (k n), ∫ ω, largeSq ε (y n i ω) ∂P n < η / 2 := by
      have hlt := (abs_lt.mp hn).2
      calc 4 / τ * ∑ i ∈ range (k n), ∫ ω, largeSq ε (y n i ω) ∂P n < 4 / τ * (η * τ / 16) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
        _ = η / 4 := by field_simp; ring
        _ < η / 2 := by linarith
    linarith
  -- (T2) stopped against original conditional variances
  have hT2 : VanishesInProbability P atTop
      (fun n ω ↦ ∑ i ∈ range (k n), ((P n)[fun ω ↦ (y n i ω) ^ 2 | F n i]) ω -
        ∑ i ∈ range (k n), ((P n)[fun ω ↦ (x n i ω) ^ 2 | F n i]) ω) := by
    intro τ hτ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hgood
    refine measureReal_mono_ae' ((hysq n).mono fun ω hω hmem ↦ ?_)
    by_contra hle
    simp only [Set.mem_ofPred_eq, not_lt] at hle hmem
    have heq : ∑ i ∈ range (k n), ((P n)[fun ω ↦ (y n i ω) ^ 2 | F n i]) ω =
        ∑ i ∈ range (k n), ((P n)[fun ω ↦ (x n i ω) ^ 2 | F n i]) ω := by
      rw [Finset.sum_congr rfl hω]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h1 : predInd (P := P n) (F n) (x n) i ω = 1 := hag n ω hle i (mem_range.mp hi)
      show predInd (P := P n) (F n) (x n) i ω * condVarSeq (P := P n) (F n) (x n) i ω = _
      rw [h1, one_mul]; rfl
    rw [heq, sub_self, norm_zero] at hmem
    linarith
  -- (U) square sums of the stopped array tend to one
  have hU : VanishesInProbability P atTop
      (fun n ω ↦ ∑ i ∈ range (k n), (y n i ω) ^ 2 - 1) := by
    have h := vanishes_add₂ (vanishes_add₂ hT1 hT2) hV
    have heq : (fun n ω ↦ ∑ i ∈ range (k n), (y n i ω) ^ 2 - 1) = fun n ω ↦
        ((∑ i ∈ range (k n), (y n i ω) ^ 2 -
          ∑ i ∈ range (k n), ((P n)[fun ω ↦ (y n i ω) ^ 2 | F n i]) ω) +
        (∑ i ∈ range (k n), ((P n)[fun ω ↦ (y n i ω) ^ 2 | F n i]) ω -
          ∑ i ∈ range (k n), ((P n)[fun ω ↦ (x n i ω) ^ 2 | F n i]) ω)) +
        (∑ i ∈ range (k n), ((P n)[fun ω ↦ (x n i ω) ^ 2 | F n i]) ω - 1) := by
      funext n ω; ring
    rw [heq]; exact h
  -- (M) the largest stopped increment is small
  have hlgint : ∀ ε n i, Integrable (fun ω ↦ largeSq ε (y n i ω)) (P n) := fun ε n i ↦
    (hy2 n i).integrable_sq.mono' ((measurable_largeSq ε).comp (hymeas n i)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (largeSq_nonneg _ _)]; exact largeSq_le_sq _ _)
  have hmax : ∀ η > (0 : ℝ),
      Tendsto (fun n ↦ (P n).real {ω | ∃ i < k n, η ≤ |y n i ω|}) atTop (𝓝 0) := by
    intro η hη
    have hlim := (hLy (η / 2) (by positivity)).div_const (η ^ 2)
    rw [zero_div] at hlim
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hlim
    have hsub : {ω | ∃ i < k n, η ≤ |y n i ω|} ⊆
        ⋃ i ∈ range (k n), {ω | η ^ 2 ≤ largeSq (η / 2) (y n i ω)} := by
      intro ω ⟨i, hi, hω⟩
      refine Set.mem_biUnion (mem_range.mpr hi) ?_
      show η ^ 2 ≤ largeSq (η / 2) (y n i ω)
      unfold largeSq
      rw [Set.indicator_of_mem (show y n i ω ∈ {u : ℝ | η / 2 < |u|} by
        show η / 2 < |y n i ω|; linarith)]
      rw [← sq_abs (y n i ω)]
      exact pow_le_pow_left₀ hη.le hω 2
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ largeSq_nonneg (η / 2) (y n i ω))
      (hlgint (η / 2) n i) (η ^ 2)
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hm
  -- (B) the square bound
  have hB : ∀ n, ∫ ω, sqBound (y n) (k n) ω ∂P n ≤ 3 := by
    intro n
    have hI : ∀ i ∈ range (k n), Integrable (fun ω ↦ largeSq 1 (y n i ω)) (P n) :=
      fun i _ ↦ hlgint 1 n i
    show ∫ ω, (1 + ∑ i ∈ range (k n), largeSq 1 (y n i ω)) ∂P n ≤ 3
    rw [integral_add (integrable_const 1) (integrable_finsetSum _ hI), integral_finsetSum _ hI]
    have := hLy2 1 zero_le_one n
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  have hclt := mcleish_clt F hF hFle k y hym hy2 hymds hU hmax hB
  -- remove the stopping
  have hdiff : VanishesInProbability P atTop
      (fun n ω ↦ ∑ i ∈ range (k n), x n i ω - ∑ i ∈ range (k n), y n i ω) := by
    intro ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hgood
    refine measureReal_mono (fun ω hmem ↦ ?_) (measure_ne_top _ _)
    by_contra hle
    simp only [Set.mem_ofPred_eq, not_lt] at hle hmem
    rw [Finset.sum_congr rfl fun i hi ↦ (hyx n ω hle i (mem_range.mp hi)).symm, sub_self,
      norm_zero] at hmem
    linarith
  refine ⟨?_, ?_⟩
  · have h := tendstoInDistribution_of_vanishing_sub
      (fun n ω ↦ ∑ i ∈ range (k n), x n i ω) hclt (by simpa using hdiff)
      (fun n ↦ (Finset.measurable_fun_sum _ fun i _ ↦ hxmeas n i).aemeasurable)
    exact h
  · intro τ hτ
    have hlim := (hT1 τ hτ).add hgood
    rw [add_zero] at hlim
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hlim
    refine (measureReal_mono_ae' ((hysq n).mono fun ω hω hmem ↦ ?_)).trans
      (measureReal_union_le _ _)
    by_cases hle : ∑ i ∈ range (k n), vp n i ω ≤ 2
    · left
      have hsq : ∑ i ∈ range (k n), (x n i ω) ^ 2 = ∑ i ∈ range (k n), (y n i ω) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hyx n ω hle i (mem_range.mp hi)]
      have hcv : ∑ i ∈ range (k n), ((P n)[fun ω ↦ (y n i ω) ^ 2 | F n i]) ω =
          ∑ i ∈ range (k n), ((P n)[fun ω ↦ (x n i ω) ^ 2 | F n i]) ω := by
        rw [Finset.sum_congr rfl hω]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have h1 : predInd (P := P n) (F n) (x n) i ω = 1 := hag n ω hle i (mem_range.mp hi)
        show predInd (P := P n) (F n) (x n) i ω * condVarSeq (P := P n) (F n) (x n) i ω = _
        rw [h1, one_mul]; rfl
      simp only [Set.mem_ofPred_eq] at hmem ⊢
      rw [hsq, ← hcv] at hmem
      exact hmem
    · right
      simp only [Set.mem_ofPred_eq]
      exact lt_of_not_ge hle

end InferenceToolkit
