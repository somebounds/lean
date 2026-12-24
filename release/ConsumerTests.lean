import SomeBounds.Decoupling.UStats
import SomeBounds.Decoupling.IndependentSums
import SomeBounds.Decoupling.Martingales

/-!
# Downstream usability examples drawn from actual paper consumers

All four examples are read-only tests against actual statistical steps in the
companion papers (no paper files are modified):

1. **Own-observation / debiasing** (Hirshberg, Maleki and Zubizarreta,
   Lemma G.3 `lem:subrootn-decoupling` and `lem:subrootn-bias-var`): direct match for
   Items 1–3 via `SomeBounds.Decoupling.UStats`.
2. **Coupled-phase bandits** (spanning-tree argument,
   `offdiag_hilbert_2q_le` for `\ref{lem:2q-tree}`): direct match for Item 5 via
   `UStats.convex_forward_offDiag_canonical` (replaces the 50-line ad-hoc subset-decoupling
   and Jensen step with the exact factor `4^{2q}`).
3. **EIV / least-squares** (Hirshberg and Klosin,
   `ChaosBound`): narrow match for the off-diagonal quadratic-chaos supremum via
   Items 5 & 8 (`UStats.maxima_moment_forward`, `UStats.maxima_tail_forward`).
   *Inapplicability note:* The main EIV argument proves weight
   decoupling via Bellec–Zhang Gaussian Stein IBP and Krylov recursion
   (`SomeBounds.Gaussian.GaussianStein`), which is outside de la Peña–Giné decoupling.
4. **Idiosyncratic randomization** (Section 7.2,
   `LevyMaximal`, plus sampling without replacement): applicable to Item 16 (`IndependentSums.levy_partial`)
   and Item 27 (`Martingales.without_replacement_exponential_le`).
   *Inapplicability note:* The Section 7.2 comparison (`DuembgenTheorem2`, uniform random
   permutation of a deterministic array vs. independent uniform ranks) is outside the 31-item list.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

noncomputable section

namespace SomeBounds.Decoupling.Examples

/-! ## Example 1: Own-observation Lemma G.3 -/

section OwnObservation

variable {I B S Ω : Type*} [Fintype I] [Fintype B]
  [MeasurableSpace S] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- All three parts of Lemma G.3 (`lem:subrootn-decoupling`) in *Own-Observation Bias in Balancing Weights*
follow directly from `SomeBounds.Decoupling.UStats`, for arbitrary dependent observations
in parts (1)–(2) and independent / i.i.d. observations in part (3). -/
theorem own_observation_lemma_G3 {m : ℕ} {b : B → ℕ}
    (hb : ∀ c, 0 < b c) (hs : ∑ c, b c = Fintype.card I)
    (t : Fin m ↪ B) {f : (Fin m ↪ I) → Ω → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) :
    (∀ ω, FixedPartition.avg (fun p : FixedPartition.Part I b =>
        FixedPartition.split p t (fun i => f i ω)) =
      uStatAvg (fun i => f i ω)) ∧
    variance (fun ω => uStatAvg (fun i => f i ω)) μ ≤
      FixedPartition.avg (fun p : FixedPartition.Part I b =>
        variance (fun ω => FixedPartition.split p t (fun i => f i ω)) μ) :=
  ⟨fun ω => UStats.split_average_eq_full hb hs t (fun i => f i ω),
   UStats.variance_le_avg_split hb hs t hf⟩

/-- Part (3) of Lemma G.3: for i.i.d. observations and a common kernel `h`, any single
fixed split `p` has mutually independent blocks, equals the full U-statistic mean,
and upper-bounds the full U-statistic variance; moreover any convex loss transfers. -/
theorem own_observation_lemma_G3_iid {m : ℕ} {b : B → ℕ}
    (hb : ∀ c, 0 < b c) (hs : ∑ c, b c = Fintype.card I)
    (p : FixedPartition.Part I b) (t : Fin m ↪ B)
    {O : I → Ω → S} (ho : iIndepFun O μ) (hmO : ∀ i, Measurable (O i))
    (hi : ∀ i j, IdentDistrib (O i) (O j) μ μ)
    {h : (Fin m → S) → ℝ} (hm : Measurable h)
    (hl : ∀ i : Fin m ↪ I, MemLp (fun ω => h (fun j => O (i j) ω)) 2 μ) :
    iIndepFun (FixedPartition.block p O) μ ∧
    (∫ ω, uStatAvgOf h (fun i => O i ω) ∂μ) =
      (∫ ω, FixedPartition.statistic p t h (fun i => O i ω) ∂μ) ∧
    variance (fun ω => uStatAvgOf h (fun i => O i ω)) μ ≤
      variance (fun ω => FixedPartition.statistic p t h (fun i => O i ω)) μ := by
  have h1 := UStats.independent_blocks p ho hmO
  have h23 := UStats.variance_le_fixed_split_iid hb hs p t ho hi hm hl
  exact ⟨h1, h23.1, h23.2⟩

omit [Fintype B] in
/-- Exact canonical split-to-full variance ratio (Item 3, matching the balanced-split
efficiency analysis alongside `lem:subrootn-bias-var`). -/
theorem own_observation_canonical_ratio {r : ℕ} {b : B → ℕ}
    (hn : r + 1 ≤ Fintype.card I) (p : FixedPartition.Part I b) (t : Fin (r + 1) ↪ B)
    (hb : ∀ j, 0 < b (t j)) {ν : Measure S} [IsProbabilityMeasure ν]
    {O : I → Ω → S} (ho : iIndepFun O μ) (hmO : ∀ i, AEMeasurable (O i) μ)
    (hlaw : ∀ i, μ.map (O i) = ν)
    {h : (Fin (r + 1) → S) → ℝ}
    (hl : MemLp h 2 (FixedPartition.Canonical.sample (Fin (r + 1)) ν))
    (hz : IsSlotCentered (fun _ => ν) h)
    (hsym : ∀ e : Equiv.Perm (Fin (r + 1)), ∀ᵐ x ∂FixedPartition.Canonical.sample (Fin (r + 1)) ν,
      h (x ∘ e) = h x) :
    variance (fun ω => FixedPartition.statistic p t h (fun i => O i ω)) μ =
      ((Nat.choose (Fintype.card I) (r + 1) : ℝ) / (∏ j, b (t j) : ℕ)) *
        variance (fun ω => uStatAvgOf h (fun i => O i ω)) μ :=
  UStats.canonical_variance_ratio hn p t hb ho hmO hlaw hl hz hsym

end OwnObservation

/-! ## Example 2: Coupled-phase off-diagonal Hilbert `2q`-moment decoupling
(spanning-tree argument) -/

section CoupledPhase

variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Direct decoupling step for `offdiag_hilbert_2q_le` in the spanning-tree argument:
reduces the `2q`-th moment of the coupled off-diagonal Hilbert inner-product sum
`∑_{t ≠ s} ⟪A_t(X_t), B_s(X_s)⟫_ℝ` to the decoupled sum on two independent sample copies
with the exact factor `4^{2q}` (`2² = 4` from order-2 canonical convex decoupling). -/
theorem coupled_phase_offdiag_hilbert_2q_decouple
    (ν : Measure α) [IsProbabilityMeasure ν] {n q : ℕ}
    (A B : Fin n → α → E) {M_A M_B : ℝ}
    (hMA0 : 0 ≤ M_A)
    (hA_m : ∀ t, Measurable (A t)) (hB_m : ∀ s, Measurable (B s))
    (hA_bd : ∀ t a, ‖A t a‖ ≤ M_A) (hB_bd : ∀ s b, ‖B s b‖ ≤ M_B)
    (hA_mean : ∀ t (y : E), (∫ a, inner ℝ (A t a) y ∂ν) = 0)
    (hB_mean : ∀ s (x : E), (∫ b, inner ℝ x (B s b) ∂ν) = 0) :
    (∫⁻ x, ENNReal.ofReal
        ((∑ t : Fin n, ∑ s : Fin n, if t ≠ s then inner ℝ (A t (x t)) (B s (x s)) else 0) ^ (2 * q))
        ∂Measure.pi (fun _ : Fin n => ν)) ≤
      ∫⁻ y, ENNReal.ofReal
        ((4 : ℝ) ^ (2 * q) *
          (∑ t : Fin n, ∑ s : Fin n, if t ≠ s then inner ℝ (A t (y t 0)) (B s (y s 1)) else 0) ^ (2 * q))
        ∂copyLaw (fun _ : Fin n => ν) 2 := by
  let k : Fin n → Fin n → α → α → ℝ := fun t s a b => inner ℝ (A t a) (B s b)
  let Φ : ℝ → ℝ := fun r => r ^ (2 * q)
  have hΦ_nn : ∀ r, 0 ≤ r → 0 ≤ Φ r := fun r hr => pow_nonneg hr (2 * q)
  have hΦ_mono : MonotoneOn Φ (Set.Ici 0) :=
    fun a ha b _ hab => pow_le_pow_left₀ ha hab (2 * q)
  have hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ := convexOn_pow (2 * q)
  have hm_k : ∀ t s : Fin n, t ≠ s → Measurable (fun p : α × α => k t s p.1 p.2) := by
    intro t s _
    exact continuous_inner.measurable.comp ((hA_m t).prodMap (hB_m s))
  have hi_k : ∀ t s : Fin n, t ≠ s →
      Integrable (fun z : Fin 2 → α => k t s (z 0) (z 1)) (Measure.pi ![ν, ν]) := by
    intro t s hts
    have : ∀ j : Fin 2, IsProbabilityMeasure (![ν, ν] j) := fun j => by
      fin_cases j <;> simpa
    have hpair : Measurable (fun z : Fin 2 → α => (z 0, z 1)) :=
      (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
    have hm : Measurable (fun z : Fin 2 → α => k t s (z 0) (z 1)) :=
      (hm_k t s hts).comp hpair
    refine Integrable.of_bound hm.aestronglyMeasurable (M_A * M_B)
      (Filter.Eventually.of_forall fun z => ?_)
    calc ‖inner ℝ (A t (z 0)) (B s (z 1))‖
        ≤ ‖A t (z 0)‖ * ‖B s (z 1)‖ := norm_inner_le_norm _ _
      _ ≤ M_A * M_B := mul_le_mul (hA_bd t (z 0)) (hB_bd s (z 1)) (norm_nonneg _) hMA0
  have h0 : ∀ t s : Fin n, t ≠ s → ∀ b : α, (∫ a, k t s a b ∂ν) = 0 :=
    fun t s _ b => hA_mean t (B s b)
  have h1 : ∀ t s : Fin n, t ≠ s → ∀ a : α, (∫ b, k t s a b ∂ν) = 0 :=
    fun t s _ a => hB_mean s (A t a)
  have hdec := UStats.convex_forward_offDiag_canonical (P := fun _ : Fin n => ν)
    k hm_k hi_k h0 h1 hΦ_nn hΦ_mono hΦ_conv
  have heven (r : ℝ) : ‖r‖ ^ (2 * q) = r ^ (2 * q) := by
    rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
  have heven4 (r : ℝ) : (4 * ‖r‖) ^ (2 * q) = (4 : ℝ) ^ (2 * q) * r ^ (2 * q) := by
    rw [mul_pow, heven]
  simpa only [Φ, k, heven, heven4] using hdec

end CoupledPhase

/-! ## Example 3: EIV off-diagonal quadratic-chaos supremum -/

section EIVQuadraticChaos

variable {S : Type*} [MeasurableSpace S]

/-- Decoupling the finite-family maximum of order-2 off-diagonal quadratic forms
`sup_{k ∈ Fin p} |∑_{i ≠ j} a_{k,i,j}(X_i, X_j)|` (tail and `L^r` moment for any `r > 0`),
matching the off-diagonal quadratic chaos component in EIV's `ChaosBound`.
(The main EIV argument uses Bellec–Zhang Gaussian Stein IBP, which is
outside de la Peña–Giné decoupling.) -/
theorem eiv_offdiag_quadratic_chaos_max {n p : ℕ}
    (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]
    (a : Fin p → Fin n → Fin n → S → S → ℝ)
    (ha_m : ∀ k i j, i ≠ j → Measurable (fun z : S × S => a k i j z.1 z.2))
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    let U (k : Fin p) (x : Fin n → S) : ℝ :=
      ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then a k i j (x i) (x j) else 0
    let D (k : Fin p) (y : Fin n → Fin 2 → S) : ℝ :=
      ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then a k i j (y i 0) (y j 1) else 0
    ((Measure.pi P) {x | ∃ k : Fin p, t < |U k x|} ≤
      ENNReal.ofReal (tailConstant 2) *
        (copyLaw P 2) {y | ∃ k : Fin p, t < tailConstant 2 * |D k y|}) ∧
    ((∫⁻ x, ⨆ k : Fin p, ENNReal.ofReal (|U k x| ^ r) ∂Measure.pi P) ≤
      ENNReal.ofReal (tailConstant 2) *
        ∫⁻ y, ⨆ k : Fin p, ENNReal.ofReal ((tailConstant 2 * |D k y|) ^ r) ∂copyLaw P 2) := by
  intro U D
  let H : Fin p → (Fin 2 ↪ Fin n) → (Fin 2 → S) → ℝ :=
    fun k idx z => a k (idx 0) (idx 1) (z 0) (z 1)
  have hH : ∀ k (idx : Fin 2 ↪ Fin n), Measurable (H k idx) := by
    intro k idx
    have hne : idx 0 ≠ idx 1 := fun h => by have := idx.injective h; norm_num at this
    have hpair : Measurable (fun z : Fin 2 → S => (z 0, z 1)) :=
      (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
    exact (ha_m k (idx 0) (idx 1) hne).comp hpair
  have hU (k : Fin p) (x : Fin n → S) : coupled (H k) x = U k x := by
    rw [← uStat_eq_coupled]
    convert uStat_fin2_eq_offDiag (a k) x
  have hD (k : Fin p) (y : Fin n → Fin 2 → S) : decoupled (H k) y = D k y := by
    rw [← decoupledSum_eq_decoupled]
    convert decoupledSum_fin2_eq_offDiag (a k) y
  have htail := UStats.maxima_tail_forward P H hH (by decide : 0 < 2) ht
  have hmom := UStats.maxima_moment_forward P H hH (by decide : 0 < 2) hr
  simp only [hU, hD, Real.norm_eq_abs] at htail hmom
  exact ⟨htail, hmom⟩

end EIVQuadraticChaos

/-! ## Example 4: Idio Lévy maximal tail and without-replacement MGF -/

section IdioApplicable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Lévy's maximal tail inequality for independent symmetric Banach-valued increments
(Item 16, directly covering the tail form behind Idio's `Section72.LevyMaximal`).
(Idio's `Section72.DuembgenTheorem2` permutation decoupling is outside the 31-item list.) -/
theorem idio_levy_maximal_tail {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → E} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hs : ∀ i, IdentDistrib (fun ω => -(X i ω)) (X i) μ μ)
    (t : ℝ) :
    μ {ω | ∃ i : Fin n, t < ‖∑ j ∈ Iic i, X j ω‖} ≤
      2 * μ {ω | t < ‖∑ j : Fin n, X j ω‖} :=
  (IndependentSums.levy_maximal hm hi hs t).1

/-- Sampling without replacement exponential decoupling (Item 27): compares the Laplace
transform of a sum of without-replacement draws from a finite population against
conditionally independent uniform draws from the remaining population. -/
theorem idio_without_replacement_mgf {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [StandardBorelSpace ι]
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {d : ℕ → Ω → ι} {n : ℕ}
    (hd : Products.Sample P ℱ d n) :
    ∃ F : ℕ → Ω → unitInterval → ι,
      (∀ i, Tangent.Draw P (ℱ i) (d i) (F i)) ∧
      (∀ i < n, ∀ᵐ ω ∂P, volume.map (F i ω) = Measure.uniformOfFinset (Products.remaining d i ω)) ∧
      ∀ f : ℕ → ι → ℝ, ∀ t : ℝ,
        (∫⁻ ω, Products.laplace t (fun i => f i ∘ d i) n ω ∂P) ≤
          (∫⁻ z, Products.laplace (2 * t) (fun i => f i ∘ Tangent.copy F i) n z
            ∂P.prod Tangent.uniforms) ^ (1 / 2 : ℝ) :=
  Martingales.without_replacement_exponential_le hd

end IdioApplicable

end SomeBounds.Decoupling.Examples

#print axioms SomeBounds.Decoupling.Examples.coupled_phase_offdiag_hilbert_2q_decouple
#print axioms SomeBounds.Decoupling.Examples.eiv_offdiag_quadratic_chaos_max
#print axioms SomeBounds.Decoupling.Examples.idio_levy_maximal_tail
#print axioms SomeBounds.Decoupling.Examples.idio_without_replacement_mgf
#print axioms SomeBounds.Decoupling.Examples.own_observation_canonical_ratio
#print axioms SomeBounds.Decoupling.Examples.own_observation_lemma_G3
#print axioms SomeBounds.Decoupling.Examples.own_observation_lemma_G3_iid
