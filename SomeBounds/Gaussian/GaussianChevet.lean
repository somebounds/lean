import SomeBounds.Gaussian.GaussianComparison

/-!
# Gordon–Chevet inequality for Gaussian matrices

Proves the expected operator-norm bound for a projected Gaussian matrix with general
column covariance (Vershynin 2018, *High-Dimensional Probability*, Thm. 8.7.1 / Ex. 8.7.4),
with exact constant `1`:

If `g : Fin p → EuclideanSpace ℝ (Fin n)` has i.i.d. `stdGaussian` columns,
`L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)` satisfies `‖L x‖ ≤ s ‖x‖`
(`0 ≤ s`), and `K` is a subspace of dimension at most `R`, then
`M(g) = K.starProjection ∘L L ∘L (∑ j, proj_j.smulRight (g j))` satisfies

`Integrable (fun g ↦ ‖M g‖) μ` and `∫ g, ‖M g‖ ∂μ ≤ s * (√R + √p)`.

The proof applies finite-index Sudakov–Fernique (`GaussianComparison.sudakovFernique_pi`)
on a countable dense sequence in the product of unit spheres `S_K × S^{p-1}`, using the
exact identity `2 - 2 a b ≤ (2 - 2 a) + (2 - 2 b)` for `a, b ≤ 1`, and passes to the
supremum via monotone convergence.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace GaussianChevet

/-- `ℝ^n` with the Euclidean inner product. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Product of `p` i.i.d. standard Gaussian measures on `ℝ^n`. -/
def stdGaussMat (n p : ℕ) : Measure (Fin p → V n) :=
  Measure.pi fun _ : Fin p ↦ stdGaussian (V n)

instance isProbabilityMeasure_stdGaussMat (n p : ℕ) : IsProbabilityMeasure (stdGaussMat n p) := by
  unfold stdGaussMat; infer_instance

/-- Matrix operator `v ↦ ∑_j v_j g_j` built from columns `g : Fin p → V n`. -/
def colOp {n p : ℕ} (g : Fin p → V n) : V p →L[ℝ] V n :=
  ∑ j : Fin p, (EuclideanSpace.proj j : V p →L[ℝ] ℝ).smulRight (g j)

theorem colOp_apply {n p : ℕ} (g : Fin p → V n) (v : V p) :
    colOp g v = ∑ j : Fin p, v j • g j := by
  simp [colOp, ContinuousLinearMap.smulRight_apply]

theorem continuous_colOp (n p : ℕ) : Continuous (colOp (n := n) (p := p)) := by
  unfold colOp
  fun_prop

theorem inner_colOp_comp {n p : ℕ} (L : V n →L[ℝ] V n) (g : Fin p → V n) (u : V n) (v : V p) :
    ⟪u, (L ∘L colOp g) v⟫ = ∑ j : Fin p, v j * ⟪L.adjoint u, g j⟫ := by
  rw [ContinuousLinearMap.comp_apply, colOp_apply, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_right, ContinuousLinearMap.adjoint_inner_left]

/-! ### Measure-preserving reindexing of standard Gaussian products -/

/-- Standard product Gaussian measure on `Fin N → ℝ`. -/
abbrev gaussPi (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ gaussianReal 0 1

/-- Unflatten `x : Fin (p * n) → ℝ` into `Fin p → V n`. -/
def packMat (n p : ℕ) (x : Fin (p * n) → ℝ) : Fin p → V n :=
  fun j ↦ WithLp.toLp 2 fun i : Fin n ↦ x (finProdFinEquiv (j, i))

theorem measurable_packMat (n p : ℕ) : Measurable (packMat n p) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)

theorem map_packMat_gaussPi (n p : ℕ) :
    (gaussPi (p * n)).map (packMat n p) = stdGaussMat n p := by
  let ν : Measure (Fin p → Fin n → ℝ) :=
    Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let curry : (Fin (p * n) → ℝ) → (Fin p → Fin n → ℝ) :=
    fun x j i ↦ x (finProdFinEquiv (j, i))
  let uncurry : (Fin p → Fin n → ℝ) → (Fin (p * n) → ℝ) :=
    fun f k ↦ f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hcurry_m : Measurable curry :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have huncurry_m : Measurable uncurry :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)
  have huncurry_law : ν.map uncurry = gaussPi (p * n) := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply huncurry_m (MeasurableSet.univ_pi hs)]
    have hpre : uncurry ⁻¹' Set.univ.pi s =
        Set.univ.pi fun j : Fin p ↦ Set.univ.pi fun i : Fin n ↦ s (finProdFinEquiv (j, i)) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi, uncurry]
      constructor
      · intro h j i
        simpa [Equiv.symm_apply_apply] using h (finProdFinEquiv (j, i))
      · intro h k
        have h1 := h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
        rwa [finProdFinEquiv.apply_symm_apply] at h1
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv finProdFinEquiv _ _ fun _ ↦ rfl
  have hcurry_law : (gaussPi (p * n)).map curry = ν := by
    rw [← huncurry_law, Measure.map_map hcurry_m huncurry_m]
    have hid : curry ∘ uncurry = id := by
      funext f j i
      dsimp only [Function.comp_apply, curry, uncurry, id_eq]
      rw [finProdFinEquiv.symm_apply_apply]
    rw [hid, Measure.map_id]
  have hpack_eq : packMat n p = (fun f : Fin p → Fin n → ℝ ↦ fun j ↦ WithLp.toLp 2 (f j)) ∘ curry :=
    rfl
  have htoLp_m : Measurable (fun f : Fin p → Fin n → ℝ ↦ fun j ↦ WithLp.toLp 2 (f j)) :=
    measurable_pi_iff.mpr fun j ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply j)
  rw [hpack_eq, ← Measure.map_map htoLp_m hcurry_m, hcurry_law]
  have hpi : (Measure.pi fun _ : Fin p ↦ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
      (WithLp.toLp 2)) =
      ν.map (fun f j ↦ WithLp.toLp 2 (f j)) :=
    (Measure.pi_map_pi fun _ : Fin p ↦ (WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable).symm
  rw [← hpi]
  unfold stdGaussMat
  congr 1; funext _
  exact map_pi_eq_stdGaussian

/-- Prefix projection `Fin (a + b) → ℝ` onto `Fin a → ℝ` preserves `gaussPi`. -/
theorem map_castAdd_gaussPi (a b : ℕ) :
    (gaussPi (a + b)).map (fun x : Fin (a + b) → ℝ ↦ fun i : Fin a ↦ x (Fin.castAdd b i)) =
      gaussPi a := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hm : Measurable (fun x : Fin (a + b) → ℝ ↦ fun i : Fin a ↦ x (Fin.castAdd b i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : Fin (a + b) → Set ℝ := Fin.addCases s (fun _ ↦ Set.univ)
  have hpre : (fun x : Fin (a + b) → ℝ ↦ fun i : Fin a ↦ x (Fin.castAdd b i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [t, h i]
      · simp [t]
    · intro h i
      simpa [t] using h (Fin.castAdd b i)
  rw [hpre, Measure.pi_pi, Fin.prod_univ_add]
  simp [t]

/-- Single-coordinate projection `gaussPi N` to `gaussianReal 0 1`. -/
theorem map_eval_gaussPi {N : ℕ} (i : Fin N) :
    (gaussPi N).map (fun x : Fin N → ℝ ↦ x i) = gaussianReal 0 1 := by
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i).map_eq

/-- Second moment of a standard normal coordinate: `∫ x², gaussianReal 0 1 = 1`. -/
theorem integral_sq_gaussianReal_std :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
  rw [variance_eq_integral (aemeasurable_id)] at hvar
  simpa [integral_id_gaussianReal] using hvar

/-- `∫ √(∑_{a : Fin d} g (f a)² ) ∂(gaussPi N) ≤ √d` for any injective embedding `f : Fin d → Fin N`. -/
theorem integral_sqrt_sum_sq_le {N d : ℕ} (f : Fin d → Fin N) :
    Integrable (fun g : Fin N → ℝ ↦ Real.sqrt (∑ a : Fin d, g (f a) ^ 2)) (gaussPi N) ∧
    ∫ g : Fin N → ℝ, Real.sqrt (∑ a : Fin d, g (f a) ^ 2) ∂(gaussPi N) ≤ Real.sqrt d := by
  have hcoord_sq : ∀ i : Fin N, Integrable (fun g : Fin N → ℝ ↦ g i ^ 2) (gaussPi N) ∧
      ∫ g : Fin N → ℝ, g i ^ 2 ∂(gaussPi N) = 1 := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i
    have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    have hi_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
      have h1 := hmem.integrable_sq
      simpa only [id_eq, Real.norm_eq_abs, sq_abs] using h1
    refine ⟨(integrable_map_measure (g := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      (measurable_pi_apply i).aemeasurable).mp (by rwa [hmp.map_eq]), ?_⟩
    have hmap := integral_map (μ := gaussPi N) (φ := Function.eval i) (f := fun x : ℝ ↦ x ^ 2)
      (measurable_pi_apply i).aemeasurable (by fun_prop)
    rw [hmp.map_eq, integral_sq_gaussianReal_std] at hmap
    exact hmap.symm
  have hsum_int : Integrable (fun g : Fin N → ℝ ↦ ∑ a : Fin d, g (f a) ^ 2) (gaussPi N) :=
    integrable_finsetSum _ fun a _ ↦ (hcoord_sq (f a)).1
  have hsum_val : ∫ g : Fin N → ℝ, (∑ a : Fin d, g (f a) ^ 2) ∂(gaussPi N) = (d : ℝ) := by
    rw [integral_finsetSum _ fun a _ ↦ (hcoord_sq (f a)).1]
    simp [fun a ↦ (hcoord_sq (f a)).2]
  have hmeas : Measurable (fun g : Fin N → ℝ ↦ Real.sqrt (∑ a : Fin d, g (f a) ^ 2)) :=
    Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun a _ ↦ (measurable_pi_apply (f a)).pow_const 2)
  have hint_sqrt : Integrable (fun g : Fin N → ℝ ↦ Real.sqrt (∑ a : Fin d, g (f a) ^ 2)) (gaussPi N) := by
    refine Integrable.mono' (hsum_int.add (integrable_const 1)) hmeas.aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    have hnn : 0 ≤ ∑ a : Fin d, g (f a) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    dsimp only [Pi.add_apply]
    have hsq : (Real.sqrt (∑ a : Fin d, g (f a) ^ 2) - 1) ^ 2 ≥ 0 := sq_nonneg _
    have h2 : Real.sqrt (∑ a : Fin d, g (f a) ^ 2) ^ 2 = ∑ a : Fin d, g (f a) ^ 2 := Real.sq_sqrt hnn
    nlinarith
  refine ⟨hint_sqrt, ?_⟩
  have hnonneg : 0 ≤ ∫ g : Fin N → ℝ, Real.sqrt (∑ a : Fin d, g (f a) ^ 2) ∂(gaussPi N) :=
    integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hsq_le : (∫ g : Fin N → ℝ, Real.sqrt (∑ a : Fin d, g (f a) ^ 2) ∂(gaussPi N)) ^ 2 ≤ (d : ℝ) := by
    have hj := (convexOn_pow 2).map_integral_le (μ := gaussPi N)
      (f := fun g : Fin N → ℝ ↦ Real.sqrt (∑ a : Fin d, g (f a) ^ 2))
      (continuous_pow 2).continuousOn isClosed_Ici
      (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) hint_sqrt
      (by
        refine hsum_int.congr (ae_of_all _ fun g ↦ ?_)
        exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm)
    have heq : ∫ g : Fin N → ℝ, Real.sqrt (∑ a : Fin d, g (f a) ^ 2) ^ 2 ∂(gaussPi N) = (d : ℝ) := by
      rw [← hsum_val]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    simpa [heq] using hj
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hsq_le

/-! ### Core deterministic identities on unit spheres -/

/-- Operator norm of an operator with range in `K` equals `sup_{u ∈ S_K, v ∈ S^{p-1}} ⟪u, M v⟫`
when both `K` and `V p` are nontrivial. -/
theorem opNorm_eq_sup_spheres {n p : ℕ} (hp : 0 < p) {K : Submodule ℝ (V n)}
    (hK : 0 < Module.finrank ℝ K) (M : V p →L[ℝ] V n) (hM : ∀ v, M v ∈ K)
    {seq : ℕ → V n × V p}
    (hseq_mem : ∀ m, (seq m).1 ∈ K ∧ ‖(seq m).1‖ = 1 ∧ ‖(seq m).2‖ = 1)
    (hseq_dense : ∀ u ∈ K, ‖u‖ = 1 → ∀ v : V p, ‖v‖ = 1 → ∀ ε > 0,
      ∃ m, ‖(seq m).1 - u‖ < ε ∧ ‖(seq m).2 - v‖ < ε) :
    ‖M‖ = ⨆ k : ℕ, ⨆ m : Fin (k + 1), ⟪(seq m).1, M (seq m).2⟫ := by
  have hle_M : ∀ m : ℕ, ⟪(seq m).1, M (seq m).2⟫ ≤ ‖M‖ := fun m ↦ by
    calc ⟪(seq m).1, M (seq m).2⟫
        ≤ ‖(seq m).1‖ * ‖M (seq m).2‖ := real_inner_le_norm _ _
      _ ≤ ‖(seq m).1‖ * (‖M‖ * ‖(seq m).2‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm M _) (norm_nonneg _)
      _ = ‖M‖ := by rw [(hseq_mem m).2.1, (hseq_mem m).2.2]; ring
  have hbdd_k : ∀ k : ℕ, BddAbove (Set.range fun m : Fin (k + 1) ↦ ⟪(seq m).1, M (seq m).2⟫) :=
    fun _ ↦ Set.Finite.bddAbove (Set.finite_range _)
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ⨆ m : Fin (k + 1), ⟪(seq m).1, M (seq m).2⟫) := by
    refine ⟨‖M‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact ciSup_le fun m ↦ hle_M m
  apply le_antisymm
  · -- `‖M‖ ≤ ⨆ k, ⨆ m < k+1, ⟪u_m, M v_m⟫`
    refine ContinuousLinearMap.opNorm_le_bound M ?_ fun x ↦ ?_
    · -- First show RHS ≥ 0 (in fact, we show directly `‖M x‖ ≤ RHS * ‖x‖` by `ε`-approximation).
      have h0 : ∃ v0 : V p, ‖v0‖ = 1 :=
        ⟨EuclideanSpace.single ⟨0, hp⟩ 1, by simp⟩
      obtain ⟨v0, hv0⟩ := h0
      have hu0_ex : ∃ u0 ∈ K, ‖u0‖ = 1 := by
        let eK := stdOrthonormalBasis ℝ K
        have hpos : 0 < Module.finrank ℝ K := hK
        refine ⟨(eK ⟨0, hpos⟩ : V n), (eK ⟨0, hpos⟩).2, ?_⟩
        change ‖eK ⟨0, hpos⟩‖ = 1; exact eK.orthonormal.1 ⟨0, hpos⟩
      obtain ⟨u0, hu0K, hu0⟩ := hu0_ex
      by_contra hneg; push Not at hneg
      set R := ⨆ k : ℕ, ⨆ m : Fin (k + 1), ⟪(seq m).1, M (seq m).2⟫
      have hR_neg : R < 0 := hneg
      -- Pick `m₁` near `(u0, v0)` and `m₂` near `(-u0, v0)`.
      set δ : ℝ := (-R) / (2 * (‖M‖ + 1))
      have hδ : 0 < δ := div_pos (by linarith) (by positivity)
      obtain ⟨m1, hm1u, hm1v⟩ := hseq_dense u0 hu0K hu0 v0 hv0 δ hδ
      obtain ⟨m2, hm2u, hm2v⟩ := hseq_dense (-u0) (K.neg_mem hu0K) (by simpa using hu0) v0 hv0 δ hδ
      have hclose : ∀ (u : V n) (v : V p) (m : ℕ), ‖u‖ = 1 → ‖v‖ = 1 →
          ‖(seq m).1 - u‖ < δ → ‖(seq m).2 - v‖ < δ →
          |⟪(seq m).1, M (seq m).2⟫ - ⟪u, M v⟫| ≤ 2 * ‖M‖ * δ := by
        intro u v m hu hv hdu hdv
        have hsplit : ⟪(seq m).1, M (seq m).2⟫ - ⟪u, M v⟫ =
            ⟪(seq m).1 - u, M (seq m).2⟫ + ⟪u, M ((seq m).2 - v)⟫ := by
          rw [map_sub, inner_sub_left, inner_sub_right]; ring
        rw [hsplit]
        have ha : |⟪(seq m).1 - u, M (seq m).2⟫| ≤ ‖M‖ * δ := by
          calc |⟪(seq m).1 - u, M (seq m).2⟫|
              ≤ ‖(seq m).1 - u‖ * ‖M (seq m).2‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖(seq m).1 - u‖ * (‖M‖ * ‖(seq m).2‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm M _) (norm_nonneg _)
            _ = ‖M‖ * ‖(seq m).1 - u‖ := by rw [(hseq_mem m).2.2]; ring
            _ ≤ ‖M‖ * δ := mul_le_mul_of_nonneg_left hdu.le (norm_nonneg _)
        have hb : |⟪u, M ((seq m).2 - v)⟫| ≤ ‖M‖ * δ := by
          calc |⟪u, M ((seq m).2 - v)⟫|
              ≤ ‖u‖ * ‖M ((seq m).2 - v)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖u‖ * (‖M‖ * ‖(seq m).2 - v‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm M _) (norm_nonneg _)
            _ = ‖M‖ * ‖(seq m).2 - v‖ := by rw [hu]; ring
            _ ≤ ‖M‖ * δ := mul_le_mul_of_nonneg_left hdv.le (norm_nonneg _)
        exact (abs_add_le _ _).trans (by linarith)
      have hc1 := hclose u0 v0 m1 hu0 hv0 hm1u hm1v
      have hc2 := hclose (-u0) v0 m2 (by simpa using hu0) hv0 hm2u hm2v
      have h1_le : ⟪(seq m1).1, M (seq m1).2⟫ ≤ R :=
        le_trans (le_ciSup (hbdd_k m1) ⟨m1, Nat.lt_succ_self m1⟩) (le_ciSup hbdd m1)
      have h2_le : ⟪(seq m2).1, M (seq m2).2⟫ ≤ R :=
        le_trans (le_ciSup (hbdd_k m2) ⟨m2, Nat.lt_succ_self m2⟩) (le_ciSup hbdd m2)
      have h2Mδ : 2 * ‖M‖ * δ < -R := by
        have hpos : 0 < 2 * (‖M‖ + 1) := by positivity
        dsimp only [δ]
        have hlt : 2 * ‖M‖ < 2 * (‖M‖ + 1) := by linarith
        have := mul_lt_mul_of_pos_right hlt (div_pos (by linarith : 0 < -R) hpos)
        calc 2 * ‖M‖ * (-R / (2 * (‖M‖ + 1)))
            < 2 * (‖M‖ + 1) * (-R / (2 * (‖M‖ + 1))) := this
          _ = -R := mul_div_cancel₀ (-R) hpos.ne'
      rw [inner_neg_left] at hc2
      linarith [(abs_le.mp hc1).1, (abs_le.mp hc2).1]
    · -- For any `x : V p`, `‖M x‖ ≤ R * ‖x‖`.
      by_cases hx : x = 0
      · subst hx; simp
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      by_cases hMx : M x = 0
      · rw [hMx, norm_zero]
        -- Already showed `0 ≤ R` in the first branch; just prove directly `0 ≤ ‖M x‖` vs `R * ‖x‖`?
        -- Wait: we only need `0 ≤ R` which is identical; let's use `‖M x‖ = 0 ≤ ...` once `0 ≤ R` is in scope!
        have hR0 : 0 ≤ ⨆ k : ℕ, ⨆ m : Fin (k + 1), ⟪(seq m).1, M (seq m).2⟫ := by
          by_contra hneg; push Not at hneg
          set R := ⨆ k : ℕ, ⨆ m : Fin (k + 1), ⟪(seq m).1, M (seq m).2⟫
          obtain ⟨u0, hu0K, hu0⟩ : ∃ u0 ∈ K, ‖u0‖ = 1 := by
            let eK := stdOrthonormalBasis ℝ K
            exact ⟨(eK ⟨0, hK⟩ : V n), (eK ⟨0, hK⟩).2, by change ‖eK ⟨0, hK⟩‖ = 1; exact eK.orthonormal.1 ⟨0, hK⟩⟩
          set v0 : V p := ‖x‖⁻¹ • x
          have hv0 : ‖v0‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
          set δ : ℝ := (-R) / (2 * (‖M‖ + 1))
          have hδ : 0 < δ := div_pos (by linarith) (by positivity)
          obtain ⟨m1, hm1u, hm1v⟩ := hseq_dense u0 hu0K hu0 v0 hv0 δ hδ
          have h1 : |⟪(seq m1).1, M (seq m1).2⟫ - ⟪u0, M v0⟫| ≤ 2 * ‖M‖ * δ := by
            have hsplit : ⟪(seq m1).1, M (seq m1).2⟫ - ⟪u0, M v0⟫ =
                ⟪(seq m1).1 - u0, M (seq m1).2⟫ + ⟪u0, M ((seq m1).2 - v0)⟫ := by
              rw [map_sub, inner_sub_left, inner_sub_right]; ring
            rw [hsplit]
            have ha : |⟪(seq m1).1 - u0, M (seq m1).2⟫| ≤ ‖M‖ * δ :=
              (abs_real_inner_le_norm _ _).trans <|
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm M _) (norm_nonneg _)).trans <| by
                  rw [(hseq_mem m1).2.2, mul_one, mul_comm]; exact mul_le_mul_of_nonneg_left hm1u.le (norm_nonneg _)
            have hb : |⟪u0, M ((seq m1).2 - v0)⟫| ≤ ‖M‖ * δ :=
              (abs_real_inner_le_norm _ _).trans <|
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm M _) (norm_nonneg _)).trans <| by
                  rw [hu0, one_mul]; exact mul_le_mul_of_nonneg_left hm1v.le (norm_nonneg _)
            exact (abs_add_le _ _).trans (by linarith)
          have hMv0 : M v0 = 0 := by simp [v0, map_smul, hMx]
          have h1_le : ⟪(seq m1).1, M (seq m1).2⟫ ≤ R :=
            le_trans (le_ciSup (hbdd_k m1) ⟨m1, Nat.lt_succ_self m1⟩) (le_ciSup hbdd m1)
          have h2Mδ : 2 * ‖M‖ * δ < -R := by
            have hpos : 0 < 2 * (‖M‖ + 1) := by positivity
            dsimp only [δ]
            calc 2 * ‖M‖ * (-R / (2 * (‖M‖ + 1)))
                < 2 * (‖M‖ + 1) * (-R / (2 * (‖M‖ + 1))) :=
                  mul_lt_mul_of_pos_right (by linarith) (div_pos (by linarith) hpos)
              _ = -R := mul_div_cancel₀ (-R) hpos.ne'
          rw [hMv0, inner_zero_right, sub_zero] at h1
          linarith [(abs_le.mp h1).1]
        exact mul_nonneg hR0 (norm_nonneg _)
      have hMxpos : 0 < ‖M x‖ := norm_pos_iff.mpr hMx
      set v : V p := ‖x‖⁻¹ • x
      set u : V n := ‖M x‖⁻¹ • M x
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMxpos), inv_mul_cancel₀ hMxpos.ne']
      have huK : u ∈ K := K.smul_mem _ (hM x)
      have hval : ⟪u, M v⟫ = ‖M x‖ / ‖x‖ := by
        rw [show M v = ‖x‖⁻¹ • M x by simp [v, map_smul], inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq]
        simp only [conj_trivial]
        field_simp [hxpos.ne', hMxpos.ne']
      suffices hdiv : ‖M x‖ / ‖x‖ ≤ ⨆ k : ℕ, ⨆ m : Fin (k + 1), ⟪(seq m).1, M (seq m).2⟫ by
        exact (div_le_iff₀ hxpos).mp hdiv
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set δ : ℝ := ε / (2 * (‖M‖ + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨m, hmu, hmv⟩ := hseq_dense u huK hu v hv δ hδ
      have hdiff : |⟪(seq m).1, M (seq m).2⟫ - ⟪u, M v⟫| ≤ 2 * ‖M‖ * δ := by
        have hsplit : ⟪(seq m).1, M (seq m).2⟫ - ⟪u, M v⟫ =
            ⟪(seq m).1 - u, M (seq m).2⟫ + ⟪u, M ((seq m).2 - v)⟫ := by
          rw [map_sub, inner_sub_left, inner_sub_right]; ring
        rw [hsplit]
        have ha : |⟪(seq m).1 - u, M (seq m).2⟫| ≤ ‖M‖ * δ :=
          (abs_real_inner_le_norm _ _).trans <|
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm M _) (norm_nonneg _)).trans <| by
              rw [(hseq_mem m).2.2, mul_one, mul_comm]; exact mul_le_mul_of_nonneg_left hmu.le (norm_nonneg _)
        have hb : |⟪u, M ((seq m).2 - v)⟫| ≤ ‖M‖ * δ :=
          (abs_real_inner_le_norm _ _).trans <|
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm M _) (norm_nonneg _)).trans <| by
              rw [hu, one_mul]; exact mul_le_mul_of_nonneg_left hmv.le (norm_nonneg _)
        exact (abs_add_le _ _).trans (by linarith)
      have hm_le : ⟪(seq m).1, M (seq m).2⟫ ≤ ⨆ k : ℕ, ⨆ m : Fin (k + 1), ⟪(seq m).1, M (seq m).2⟫ :=
        le_trans (le_ciSup (hbdd_k m) ⟨m, Nat.lt_succ_self m⟩) (le_ciSup hbdd m)
      have h2Mδ : 2 * ‖M‖ * δ ≤ ε := by
        have hpos : 0 < 2 * (‖M‖ + 1) := by positivity
        dsimp only [δ]
        calc 2 * ‖M‖ * (ε / (2 * (‖M‖ + 1)))
            ≤ 2 * (‖M‖ + 1) * (ε / (2 * (‖M‖ + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le hpos.le)
          _ = ε := mul_div_cancel₀ ε hpos.ne'
      linarith [(abs_le.mp hdiff).1, hval]
  · -- `⨆ k, ⨆ m < k+1, ⟪u_m, M v_m⟫ ≤ ‖M‖`
    exact ciSup_le fun _ ↦ ciSup_le fun m ↦ hle_M m

/-- Existence of a countable dense sequence in `S_K × S^{p-1}` whose first two entries are
`(u_0, v_0)` and `(-u_0, v_0)` (so every finite prefix of length `≥ 2` has nonnegative supremum). -/
theorem exists_dense_sphere_seq {n p : ℕ} (hp : 0 < p) {K : Submodule ℝ (V n)}
    (hK : 0 < Module.finrank ℝ K) :
    ∃ seq : ℕ → V n × V p,
      (∀ m, (seq m).1 ∈ K ∧ ‖(seq m).1‖ = 1 ∧ ‖(seq m).2‖ = 1) ∧
      (seq 1 = (-(seq 0).1, (seq 0).2)) ∧
      (∀ u ∈ K, ‖u‖ = 1 → ∀ v : V p, ‖v‖ = 1 → ∀ ε > 0,
        ∃ m, ‖(seq m).1 - u‖ < ε ∧ ‖(seq m).2 - v‖ < ε) := by
  let S : Set (V n × V p) := {uv | uv.1 ∈ K ∧ ‖uv.1‖ = 1 ∧ ‖uv.2‖ = 1}
  have hS_ne : S.Nonempty := by
    let eK := stdOrthonormalBasis ℝ K
    refine ⟨((eK ⟨0, hK⟩ : V n), EuclideanSpace.single ⟨0, hp⟩ 1),
      (eK ⟨0, hK⟩).2, by change ‖eK ⟨0, hK⟩‖ = 1; exact eK.orthonormal.1 ⟨0, hK⟩, by simp⟩
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨f, hf_dense⟩ := TopologicalSpace.exists_dense_seq S
  let seq : ℕ → V n × V p := fun m ↦
    match m with
    | 0 => (f 0).1
    | 1 => (-((f 0).1.1), (f 0).1.2)
    | m' + 2 => (f m').1
  refine ⟨seq, fun m ↦ ?_, rfl, fun u huK hu v hv ε hε ↦ ?_⟩
  · cases m with
    | zero => exact (f 0).2
    | succ m' =>
      cases m' with
      | zero =>
        have h0 := (f 0).2
        exact ⟨K.neg_mem h0.1, by simp only [seq, norm_neg, h0.2.1], h0.2.2⟩
      | succ m'' => exact (f m'').2
  · have huv : (u, v) ∈ S := ⟨huK, hu, hv⟩
    have hmem := Metric.denseRange_iff.mp hf_dense ⟨(u, v), huv⟩ ε hε
    obtain ⟨m', hm'⟩ := hmem
    rw [dist_comm] at hm'
    refine ⟨m' + 2, ?_, ?_⟩
    · have h1 : dist ((f m').1.1) u ≤ dist (f m') ⟨(u, v), huv⟩ := le_max_left _ _
      rw [← dist_eq_norm]
      exact lt_of_le_of_lt h1 hm'
    · have h2 : dist ((f m').1.2) v ≤ dist (f m') ⟨(u, v), huv⟩ := le_max_right _ _
      rw [← dist_eq_norm]
      exact lt_of_le_of_lt h2 hm'

/-! ### Main Gordon–Chevet theorem -/

/-- **Gordon–Chevet inequality for projected Gaussian matrices**
(Vershynin 2018, *High-Dimensional Probability*, Thm. 8.7.1 / Ex. 8.7.4), with exact constant `1`.

Let `g : Fin p → ℝ^n` have i.i.d. `stdGaussian (ℝ^n)` columns (`stdGaussMat n p`),
`L : ℝ^n →L[ℝ] ℝ^n` satisfy `‖L x‖ ≤ s ‖x‖` (`0 ≤ s`), and `K ⊆ ℝ^n` be a subspace of
dimension at most `R`. Then `M(g) = K.starProjection ∘L L ∘L colOp g` satisfies:
`Integrable (fun g ↦ ‖M g‖) (stdGaussMat n p)` and
`∫ g, ‖M g‖ ∂(stdGaussMat n p) ≤ s * (√R + √p)`. -/
theorem expected_opNorm_le {n p R : ℕ} (L : V n →L[ℝ] V n) {s : ℝ} (hs : 0 ≤ s)
    (hL : ∀ x : V n, ‖L x‖ ≤ s * ‖x‖)
    (K : Submodule ℝ (V n)) (hKR : Module.finrank ℝ K ≤ R) :
    Integrable (fun g : Fin p → V n ↦ ‖K.starProjection ∘L L ∘L colOp g‖) (stdGaussMat n p) ∧
    ∫ g : Fin p → V n, ‖K.starProjection ∘L L ∘L colOp g‖ ∂(stdGaussMat n p) ≤
      s * (Real.sqrt R + Real.sqrt p) := by
  set r := Module.finrank ℝ K
  -- Degenerate cases `p = 0` or `r = 0`: operator is identically zero.
  by_cases hp : p = 0
  · subst hp
    have hzero : ∀ g : Fin 0 → V n, ‖K.starProjection ∘L L ∘L colOp g‖ = 0 := fun g ↦ by
      rw [norm_eq_zero]
      ext v
      have hv : v = 0 := Subsingleton.elim v 0
      simp [hv]
    simp_rw [hzero]
    exact ⟨integrable_const 0, by rw [integral_zero]; positivity⟩
  by_cases hr : r = 0
  · have hKbot : K = ⊥ := Submodule.finrank_eq_zero.mp hr
    have hzero : ∀ g : Fin p → V n, ‖K.starProjection ∘L L ∘L colOp g‖ = 0 := fun g ↦ by
      rw [norm_eq_zero]
      apply ContinuousLinearMap.ext; intro v
      have hmem : (K.starProjection ∘L L ∘L colOp g) v ∈ (⊥ : Submodule ℝ (V n)) :=
        hKbot ▸ Submodule.coe_mem _
      rw [zero_apply]; exact (Submodule.mem_bot ℝ).mp hmem
    simp_rw [hzero]
    exact ⟨integrable_const 0, by rw [integral_zero]; positivity⟩
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
  have hL_norm : ‖L‖ ≤ s := ContinuousLinearMap.opNorm_le_bound L hs hL
  have hLadj_norm : ‖L.adjoint‖ ≤ s := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact hL_norm
  -- Orthonormal basis of `K` of length `r`.
  let eK : OrthonormalBasis (Fin r) ℝ K := stdOrthonormalBasis ℝ K
  let ea : Fin r → V n := fun a ↦ (eK a : V n)
  have hK_norm_sq : ∀ u ∈ K, ∑ a : Fin r, ⟪ea a, u⟫ ^ 2 = ‖u‖ ^ 2 := by
    intro u hu
    have h1 := eK.sum_sq_norm_inner_right ⟨u, hu⟩
    simpa [ea, Real.norm_eq_abs, sq_abs] using h1
  have hK_inner_eq : ∀ u ∈ K, ∀ w ∈ K, ∑ a : Fin r, ⟪ea a, u⟫ * ⟪ea a, w⟫ = ⟪u, w⟫ := by
    intro u hu w hw
    have h1 := eK.sum_inner_mul_inner ⟨u, hu⟩ ⟨w, hw⟩
    simpa [ea, mul_comm, real_inner_comm] using h1
  -- Countable dense sequence on `S_K × S^{p-1}` with `seq 1 = (-(seq 0).1, (seq 0).2)`.
  obtain ⟨seq, hseq_mem, hseq1, hseq_dense⟩ := exists_dense_sphere_seq hp_pos hr_pos
  -- Finite-prefix supremum `Z k g = sup_{m : Fin (k + 2)} ⟪u_m, M(g) v_m⟫ ≥ 0`.
  let Z : ℕ → (Fin p → V n) → ℝ := fun k g ↦
    ⨆ m : Fin (k + 2), ⟪(seq m).1, (K.starProjection ∘L L ∘L colOp g) (seq m).2⟫
  have hZ_nn : ∀ k g, 0 ≤ Z k g := fun k g ↦ by
    have hbdd : BddAbove (Set.range fun m : Fin (k + 2) ↦
        ⟪(seq m).1, (K.starProjection ∘L L ∘L colOp g) (seq m).2⟫) :=
      Set.Finite.bddAbove (Set.finite_range _)
    have h0 := le_ciSup hbdd ⟨0, by omega⟩
    have h1 := le_ciSup hbdd ⟨1, by omega⟩
    simp only [hseq1, inner_neg_left] at h1
    linarith
  have hZ_mono : ∀ g, Monotone (fun k ↦ Z k g) := fun g k₁ k₂ hle ↦ by
    refine ciSup_le fun m ↦ ?_
    have hbdd : BddAbove (Set.range fun m : Fin (k₂ + 2) ↦
        ⟪(seq m).1, (K.starProjection ∘L L ∘L colOp g) (seq m).2⟫) :=
      Set.Finite.bddAbove (Set.finite_range _)
    exact le_ciSup hbdd ⟨m.1, by omega⟩
  have hZ_sup : ∀ g, (⨆ k : ℕ, Z k g) = ‖K.starProjection ∘L L ∘L colOp g‖ := by
    intro g
    rw [opNorm_eq_sup_spheres hp_pos hr_pos (K.starProjection ∘L L ∘L colOp g)
      (fun v ↦ Submodule.coe_mem _) hseq_mem hseq_dense]
    have hbdd1 : BddAbove (Set.range fun k : ℕ ↦ ⨆ m : Fin (k + 1),
        ⟪(seq m).1, (K.starProjection ∘L L ∘L colOp g) (seq m).2⟫) := by
      refine ⟨‖K.starProjection ∘L L ∘L colOp g‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      refine ciSup_le fun m ↦ ?_
      calc ⟪(seq m).1, (K.starProjection ∘L L ∘L colOp g) (seq m).2⟫
          ≤ ‖(seq m).1‖ * (‖K.starProjection ∘L L ∘L colOp g‖ * ‖(seq m).2‖) :=
            (real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ = ‖K.starProjection ∘L L ∘L colOp g‖ := by rw [(hseq_mem m).2.1, (hseq_mem m).2.2]; ring
    have hbdd2 : BddAbove (Set.range fun k : ℕ ↦ Z k g) := by
      refine ⟨‖K.starProjection ∘L L ∘L colOp g‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      refine ciSup_le fun m ↦ ?_
      calc ⟪(seq m).1, (K.starProjection ∘L L ∘L colOp g) (seq m).2⟫
          ≤ ‖(seq m).1‖ * (‖K.starProjection ∘L L ∘L colOp g‖ * ‖(seq m).2‖) :=
            (real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ = ‖K.starProjection ∘L L ∘L colOp g‖ := by rw [(hseq_mem m).2.1, (hseq_mem m).2.2]; ring
    apply le_antisymm
    · exact ciSup_le fun k ↦ le_ciSup hbdd1 (k + 1)
    · refine ciSup_le fun k ↦ ?_
      refine ciSup_le fun m ↦ ?_
      refine le_trans ?_ (le_ciSup hbdd2 k)
      have hbddk : BddAbove (Set.range fun m : Fin (k + 2) ↦
          ⟪(seq m).1, (K.starProjection ∘L L ∘L colOp g) (seq m).2⟫) :=
        Set.Finite.bddAbove (Set.finite_range _)
      exact le_ciSup hbddk ⟨m.1, by omega⟩
  -- Key finite-prefix bound via Sudakov–Fernique: `∫ Z k ∂stdGaussMat ≤ s * (√r + √p)`.
  have hZ_int_bound : ∀ k : ℕ,
      Integrable (Z k) (stdGaussMat n p) ∧
      ∫ g, Z k g ∂(stdGaussMat n p) ≤ s * (Real.sqrt r + Real.sqrt p) := by
    intro k
    let N := p * n + (r + p)
    let B : Fin (k + 2) → Fin N → ℝ := fun m ↦
      Fin.addCases
        (fun idx : Fin (p * n) ↦
          let ji := finProdFinEquiv.symm idx
          (seq m).2 ji.1 * (L.adjoint (seq m).1) ji.2)
        (fun _ : Fin (r + p) ↦ 0)
    let C : Fin (k + 2) → Fin N → ℝ := fun m ↦
      Fin.addCases
        (fun _ : Fin (p * n) ↦ 0)
        (Fin.addCases
          (fun a : Fin r ↦ s * ⟪ea a, (seq m).1⟫)
          (fun j : Fin p ↦ s * (seq m).2 j))
    -- Verify the Sudakov–Fernique increment variance inequality.
    have hinc : ∀ m l : Fin (k + 2),
        (∑ idx : Fin N, (B m idx - B l idx) ^ 2) ≤ ∑ idx : Fin N, (C m idx - C l idx) ^ 2 := by
      intro m l
      set um := (seq m).1; set vm := (seq m).2
      set ul := (seq l).1; set vl := (seq l).2
      have humK : um ∈ K := (hseq_mem m).1
      have hulK : ul ∈ K := (hseq_mem l).1
      have hum1 : ‖um‖ = 1 := (hseq_mem m).2.1
      have hvm1 : ‖vm‖ = 1 := (hseq_mem m).2.2
      have hul1 : ‖ul‖ = 1 := (hseq_mem l).2.1
      have hvl1 : ‖vl‖ = 1 := (hseq_mem l).2.2
      have hLHS : ∑ idx : Fin N, (B m idx - B l idx) ^ 2 ≤
          s ^ 2 * (2 - 2 * ⟪um, ul⟫ * ⟪vm, vl⟫) := by
        rw [Fin.sum_univ_add]
        simp only [B, Fin.addCases_left, Fin.addCases_right, sub_self, zero_pow two_ne_zero,
          Finset.sum_const_zero, add_zero]
        have hreidx : (∑ idx : Fin (p * n),
            ((seq m).2 (finProdFinEquiv.symm idx).1 * (L.adjoint (seq m).1) (finProdFinEquiv.symm idx).2 -
             (seq l).2 (finProdFinEquiv.symm idx).1 * (L.adjoint (seq l).1) (finProdFinEquiv.symm idx).2) ^ 2) =
            ∑ ji : Fin p × Fin n, (vm ji.1 * (L.adjoint um) ji.2 - vl ji.1 * (L.adjoint ul) ji.2) ^ 2 :=
          Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
        rw [hreidx, Fintype.sum_prod_type]
        have hcol : ∀ j : Fin p,
            (∑ i : Fin n, (vm j * (L.adjoint um) i - vl j * (L.adjoint ul) i) ^ 2) ≤
            s ^ 2 * ‖vm j • um - vl j • ul‖ ^ 2 := by
          intro j
          have hvec : (∑ i : Fin n, (vm j * (L.adjoint um) i - vl j * (L.adjoint ul) i) ^ 2) =
              ‖L.adjoint (vm j • um - vl j • ul)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_sub, map_smul, map_smul, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
              smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, sq_abs]
          rw [hvec]
          have h1 : ‖L.adjoint (vm j • um - vl j • ul)‖ ≤ s * ‖vm j • um - vl j • ul‖ :=
            (ContinuousLinearMap.le_opNorm L.adjoint _).trans
              (mul_le_mul_of_nonneg_right hLadj_norm (norm_nonneg _))
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          simpa [mul_pow] using h2
        calc ∑ j : Fin p, ∑ i : Fin n, (vm j * (L.adjoint um) i - vl j * (L.adjoint ul) i) ^ 2
            ≤ ∑ j : Fin p, s ^ 2 * ‖vm j • um - vl j • ul‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hcol j
          _ = s ^ 2 * ∑ j : Fin p, (vm j ^ 2 * ‖um‖ ^ 2 - 2 * (vm j * vl j) * ⟪um, ul⟫ +
                vl j ^ 2 * ‖ul‖ ^ 2) := by
              rw [← Finset.mul_sum]; congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
              simp only [conj_trivial]; ring
          _ = s ^ 2 * (‖vm‖ ^ 2 * ‖um‖ ^ 2 - 2 * ⟪vm, vl⟫ * ⟪um, ul⟫ + ‖vl‖ ^ 2 * ‖ul‖ ^ 2) := by
              congr 1
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
                ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
              have hvm_sq : ∑ j : Fin p, vm j ^ 2 = ‖vm‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
              have hvl_sq : ∑ j : Fin p, vl j ^ 2 = ‖vl‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
              have hv_in : ∑ j : Fin p, vm j * vl j = ⟪vm, vl⟫ := by
                rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
              rw [hvm_sq, hvl_sq, hv_in]
          _ = s ^ 2 * (2 - 2 * ⟪um, ul⟫ * ⟪vm, vl⟫) := by rw [hum1, hvm1, hul1, hvl1]; ring
      have hRHS : ∑ idx : Fin N, (C m idx - C l idx) ^ 2 =
          s ^ 2 * ((2 - 2 * ⟪um, ul⟫) + (2 - 2 * ⟪vm, vl⟫)) := by
        rw [Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [C, Fin.addCases_left, Fin.addCases_right, sub_self, zero_pow two_ne_zero,
          Finset.sum_const_zero, zero_add]
        have hK_part : ∑ a : Fin r, (s * ⟪ea a, um⟫ - s * ⟪ea a, ul⟫) ^ 2 =
            s ^ 2 * (2 - 2 * ⟪um, ul⟫) := by
          have h1 : ∀ a : Fin r, (s * ⟪ea a, um⟫ - s * ⟪ea a, ul⟫) ^ 2 =
              s ^ 2 * (⟪ea a, um⟫ ^ 2 + ⟪ea a, ul⟫ ^ 2 - 2 * (⟪ea a, um⟫ * ⟪ea a, ul⟫)) := fun a ↦ by ring
          simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, hK_norm_sq um humK, hK_norm_sq ul hulK,
            hK_inner_eq um humK ul hulK, hum1, hul1]
          ring
        have hp_part : ∑ j : Fin p, (s * vm j - s * vl j) ^ 2 =
            s ^ 2 * (2 - 2 * ⟪vm, vl⟫) := by
          have h1 : ∀ j : Fin p, (s * vm j - s * vl j) ^ 2 =
              s ^ 2 * (vm j ^ 2 + vl j ^ 2 - 2 * (vm j * vl j)) := fun j ↦ by ring
          simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          have hvm_sq : ∑ j : Fin p, vm j ^ 2 = ‖vm‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
          have hvl_sq : ∑ j : Fin p, vl j ^ 2 = ‖vl‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
          have hv_in : ∑ j : Fin p, vm j * vl j = ⟪vm, vl⟫ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
          rw [hvm_sq, hvl_sq, hv_in, hvm1, hvl1]; ring
        rw [hK_part, hp_part]; ring
      rw [hRHS]
      have hu_le : ⟪um, ul⟫ ≤ 1 := by
        calc ⟪um, ul⟫ ≤ ‖um‖ * ‖ul‖ := real_inner_le_norm _ _
          _ = 1 := by rw [hum1, hul1, mul_one]
      have hv_le : ⟪vm, vl⟫ ≤ 1 := by
        calc ⟪vm, vl⟫ ≤ ‖vm‖ * ‖vl‖ := real_inner_le_norm _ _
          _ = 1 := by rw [hvm1, hvl1, mul_one]
      have hdiff_nn : 0 ≤ 2 * (1 - ⟪um, ul⟫) * (1 - ⟪vm, vl⟫) := by nlinarith
      nlinarith [sq_nonneg s]
    -- Apply Sudakov–Fernique!
    have hSF := GaussianComparison.sudakovFernique_pi B C hinc
    -- Identify the LHS with `∫ Z k ∂stdGaussMat`.
    have hZ_pack : ∀ x : Fin N → ℝ,
        (⨆ m : Fin (k + 2), ∑ idx : Fin N, x idx * B m idx) =
        Z k (packMat n p (fun idx : Fin (p * n) ↦ x (Fin.castAdd (r + p) idx))) := by
      intro x
      unfold Z
      congr 1; funext m
      rw [Fin.sum_univ_add]
      simp only [B, Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero, add_zero]
      rw [ContinuousLinearMap.comp_apply, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (hseq_mem m).1, inner_colOp_comp]
      have hreidx : (∑ idx : Fin (p * n),
          x (Fin.castAdd (r + p) idx) *
            ((seq m).2 (finProdFinEquiv.symm idx).1 * (L.adjoint (seq m).1) (finProdFinEquiv.symm idx).2)) =
          ∑ ji : Fin p × Fin n,
            x (Fin.castAdd (r + p) (finProdFinEquiv ji)) *
              ((seq m).2 ji.1 * (L.adjoint (seq m).1) ji.2) :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ fun idx ↦ by rw [finProdFinEquiv.apply_symm_apply]
      rw [hreidx, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, packMat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    -- Integrability of `Z k` under `stdGaussMat n p` (via `B` linear forms + `Finset.sup'`).
    have hB_int : Integrable (fun x : Fin N → ℝ ↦ ⨆ m : Fin (k + 2), ∑ idx : Fin N, x idx * B m idx)
        (gaussPi N) := by
      have hlin_int : ∀ m : Fin (k + 2),
          Integrable (fun x : Fin N → ℝ ↦ ∑ idx : Fin N, x idx * B m idx) (gaussPi N) := fun m ↦ by
        refine integrable_finsetSum _ fun idx _ ↦ ?_
        have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) idx
        have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
          (memLp_id_gaussianReal 1).integrable le_rfl
        exact ((integrable_map_measure (g := (id : ℝ → ℝ)) (by fun_prop)
          (measurable_pi_apply idx).aemeasurable).mp (by rwa [hmp.map_eq])).mul_const (B m idx)
      have hmeas : Measurable (fun x : Fin N → ℝ ↦ ⨆ m : Fin (k + 2), ∑ idx : Fin N, x idx * B m idx) :=
        Measurable.iSup fun m ↦ Finset.measurable_sum _ fun idx _ ↦
          (measurable_pi_apply idx).mul measurable_const
      refine Integrable.mono' (integrable_finsetSum Finset.univ fun m : Fin (k + 2) ↦ fun _ ↦
        (hlin_int m).abs) hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by rw [hZ_pack]; exact hZ_nn k _)]
      refine ciSup_le fun m ↦ ?_
      exact le_trans (le_abs_self _) (Finset.single_le_sum
        (f := fun m' : Fin (k + 2) ↦ |∑ idx : Fin N, x idx * B m' idx|)
        (fun m' _ ↦ abs_nonneg _) (Finset.mem_univ m))
    have hproj_m : Measurable (fun x : Fin N → ℝ ↦
        packMat n p (fun idx : Fin (p * n) ↦ x (Fin.castAdd (r + p) idx))) :=
      (measurable_packMat n p).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hcomp_law : (gaussPi N).map (fun x : Fin N → ℝ ↦
        packMat n p (fun idx : Fin (p * n) ↦ x (Fin.castAdd (r + p) idx))) = stdGaussMat n p := by
      rw [← map_packMat_gaussPi n p, ← map_castAdd_gaussPi (p * n) (r + p),
        Measure.map_map (measurable_packMat n p) (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)]
      rfl
    have hZ_meas : Measurable (Z k) := by
      refine Measurable.iSup fun m ↦ ?_
      exact Continuous.measurable <| continuous_const.inner <|
        ((K.starProjection ∘L L).continuous.comp
          ((ContinuousLinearMap.apply ℝ (V n) (seq m).2).continuous.comp (continuous_colOp n p)))
    have hZ_int : Integrable (Z k) (stdGaussMat n p) := by
      rw [← hcomp_law]
      refine (integrable_map_measure hZ_meas.aestronglyMeasurable hproj_m.aemeasurable).mpr ?_
      simpa [Function.comp_def, hZ_pack] using hB_int
    have hLHS_eq : ∫ g, Z k g ∂(stdGaussMat n p) =
        ∫ x, (⨆ m : Fin (k + 2), ∑ idx : Fin N, x idx * B m idx) ∂(gaussPi N) := by
      rw [← hcomp_law, integral_map hproj_m.aemeasurable hZ_meas.aestronglyMeasurable]
      simp_rw [hZ_pack]
    -- Bound the RHS pointwise by `s * (√(∑ g_a²) + √(∑ h_j²))` via Cauchy–Schwarz!
    let fK : Fin r → Fin N := fun a ↦ Fin.natAdd (p * n) (Fin.castAdd p a)
    let fp : Fin p → Fin N := fun j ↦ Fin.natAdd (p * n) (Fin.natAdd r j)
    have hC_pw : ∀ x : Fin N → ℝ,
        (⨆ m : Fin (k + 2), ∑ idx : Fin N, x idx * C m idx) ≤
        s * (Real.sqrt (∑ a : Fin r, x (fK a) ^ 2) + Real.sqrt (∑ j : Fin p, x (fp j) ^ 2)) := by
      intro x
      refine ciSup_le fun m ↦ ?_
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [C, Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero, zero_add]
      have h1 : ∑ a : Fin r, x (fK a) * (s * ⟪ea a, (seq m).1⟫) ≤
          s * Real.sqrt (∑ a : Fin r, x (fK a) ^ 2) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
          (f := fun a : Fin r ↦ x (fK a)) (g := fun a : Fin r ↦ ⟪ea a, (seq m).1⟫)
        rw [hK_norm_sq (seq m).1 (hseq_mem m).1, (hseq_mem m).2.1, one_pow, mul_one] at hcs
        have hle : ∑ a : Fin r, x (fK a) * ⟪ea a, (seq m).1⟫ ≤
            Real.sqrt (∑ a : Fin r, x (fK a) ^ 2) :=
          le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
        have heq : ∑ a : Fin r, x (fK a) * (s * ⟪ea a, (seq m).1⟫) =
            s * ∑ a : Fin r, x (fK a) * ⟪ea a, (seq m).1⟫ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hle hs
      have h2 : ∑ j : Fin p, x (fp j) * (s * (seq m).2 j) ≤
          s * Real.sqrt (∑ j : Fin p, x (fp j) ^ 2) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
          (f := fun j : Fin p ↦ x (fp j)) (g := fun j : Fin p ↦ (seq m).2 j)
        have hvn : ∑ j : Fin p, (seq m).2 j ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq (seq m).2
          rw [(hseq_mem m).2.2, one_pow] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        rw [hvn, mul_one] at hcs
        have hle : ∑ j : Fin p, x (fp j) * (seq m).2 j ≤
            Real.sqrt (∑ j : Fin p, x (fp j) ^ 2) :=
          le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
        have heq : ∑ j : Fin p, x (fp j) * (s * (seq m).2 j) =
            s * ∑ j : Fin p, x (fp j) * (seq m).2 j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hle hs
      calc (∑ a : Fin r, x (fK a) * (s * ⟪ea a, (seq m).1⟫)) +
            ∑ j : Fin p, x (fp j) * (s * (seq m).2 j)
          ≤ s * Real.sqrt (∑ a : Fin r, x (fK a) ^ 2) + s * Real.sqrt (∑ j : Fin p, x (fp j) ^ 2) :=
            add_le_add h1 h2
        _ = s * (Real.sqrt (∑ a : Fin r, x (fK a) ^ 2) + Real.sqrt (∑ j : Fin p, x (fp j) ^ 2)) := by
            ring
    have hC_int : Integrable (fun x : Fin N → ℝ ↦ ⨆ m : Fin (k + 2), ∑ idx : Fin N, x idx * C m idx)
        (gaussPi N) := by
      have hlin_int : ∀ m : Fin (k + 2),
          Integrable (fun x : Fin N → ℝ ↦ ∑ idx : Fin N, x idx * C m idx) (gaussPi N) := fun m ↦ by
        refine integrable_finsetSum _ fun idx _ ↦ ?_
        have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) idx
        have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
          (memLp_id_gaussianReal 1).integrable le_rfl
        exact ((integrable_map_measure (g := (id : ℝ → ℝ)) (by fun_prop)
          (measurable_pi_apply idx).aemeasurable).mp (by rwa [hmp.map_eq])).mul_const (C m idx)
      have hmeas : Measurable (fun x : Fin N → ℝ ↦ ⨆ m : Fin (k + 2), ∑ idx : Fin N, x idx * C m idx) :=
        Measurable.iSup fun m ↦ Finset.measurable_sum _ fun idx _ ↦
          (measurable_pi_apply idx).mul measurable_const
      refine Integrable.mono' (integrable_finsetSum Finset.univ fun m : Fin (k + 2) ↦ fun _ ↦
        (hlin_int m).abs) hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hbdd : BddAbove (Set.range fun m : Fin (k + 2) ↦ ∑ idx : Fin N, x idx * C m idx) :=
        Set.Finite.bddAbove (Set.finite_range _)
      constructor
      · have h0 : ∑ idx : Fin N, x idx * C 0 idx ≤ ⨆ m : Fin (k + 2), ∑ idx : Fin N, x idx * C m idx :=
          le_ciSup hbdd 0
        have h0_le : |∑ idx : Fin N, x idx * C 0 idx| ≤
            ∑ m : Fin (k + 2), |∑ idx : Fin N, x idx * C m idx| :=
          Finset.single_le_sum (f := fun m' : Fin (k + 2) ↦ |∑ idx : Fin N, x idx * C m' idx|)
            (fun m _ ↦ abs_nonneg _) (Finset.mem_univ 0)
        linarith [(abs_le.mp h0_le).1]
      · refine ciSup_le fun m ↦ ?_
        exact le_trans (le_abs_self _) (Finset.single_le_sum
          (f := fun m' : Fin (k + 2) ↦ |∑ idx : Fin N, x idx * C m' idx|)
          (fun m' _ ↦ abs_nonneg _) (Finset.mem_univ m))
    have hK_bd := integral_sqrt_sum_sq_le fK
    have hp_bd := integral_sqrt_sum_sq_le fp
    have hRHS_bd : ∫ x, (⨆ m : Fin (k + 2), ∑ idx : Fin N, x idx * C m idx) ∂(gaussPi N) ≤
        s * (Real.sqrt r + Real.sqrt p) := by
      calc ∫ x, (⨆ m : Fin (k + 2), ∑ idx : Fin N, x idx * C m idx) ∂(gaussPi N)
          ≤ ∫ x, s * (Real.sqrt (∑ a : Fin r, x (fK a) ^ 2) +
              Real.sqrt (∑ j : Fin p, x (fp j) ^ 2)) ∂(gaussPi N) :=
            integral_mono hC_int ((hK_bd.1.add hp_bd.1).const_mul s) hC_pw
        _ = s * ((∫ x, Real.sqrt (∑ a : Fin r, x (fK a) ^ 2) ∂(gaussPi N)) +
              ∫ x, Real.sqrt (∑ j : Fin p, x (fp j) ^ 2) ∂(gaussPi N)) := by
            rw [integral_const_mul, integral_add hK_bd.1 hp_bd.1]
        _ ≤ s * (Real.sqrt r + Real.sqrt p) :=
            mul_le_mul_of_nonneg_left (add_le_add hK_bd.2 hp_bd.2) hs
    exact ⟨hZ_int, hLHS_eq.symm ▸ hSF.trans hRHS_bd⟩
  -- Monotone convergence from `Z k ↑ ‖K.starProjection ∘L L ∘L colOp g‖`!
  have hnorm_meas : Measurable (fun g : Fin p → V n ↦ ‖K.starProjection ∘L L ∘L colOp g‖) :=
    continuous_norm.measurable.comp <|
      ((ContinuousLinearMap.compL ℝ (V p) (V n) (V n) (K.starProjection ∘L L)).continuous.comp
        (continuous_colOp n p)).measurable
  have hlint : ∫⁻ g, ENNReal.ofReal ‖K.starProjection ∘L L ∘L colOp g‖ ∂(stdGaussMat n p) ≤
      ENNReal.ofReal (s * (Real.sqrt r + Real.sqrt p)) := by
    have hZ_meas : ∀ k, Measurable (fun g ↦ ENNReal.ofReal (Z k g)) := fun k ↦
      ENNReal.measurable_ofReal.comp <| Measurable.iSup fun m ↦
        Continuous.measurable <| continuous_const.inner <|
          ((K.starProjection ∘L L).continuous.comp
            ((ContinuousLinearMap.apply ℝ (V n) (seq m).2).continuous.comp (continuous_colOp n p)))
    have hEq_ofReal : (fun g ↦ ENNReal.ofReal ‖K.starProjection ∘L L ∘L colOp g‖) =
        fun g ↦ ⨆ k : ℕ, ENNReal.ofReal (Z k g) := by
      funext g
      rw [← hZ_sup g]
      have hbdd : BddAbove (Set.range fun k ↦ Z k g) := by
        refine ⟨‖K.starProjection ∘L L ∘L colOp g‖, ?_⟩
        rintro _ ⟨k, rfl⟩
        refine ciSup_le fun m ↦ ?_
        calc ⟪(seq m).1, (K.starProjection ∘L L ∘L colOp g) (seq m).2⟫
            ≤ ‖(seq m).1‖ * (‖K.starProjection ∘L L ∘L colOp g‖ * ‖(seq m).2‖) :=
              (real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
          _ = ‖K.starProjection ∘L L ∘L colOp g‖ := by rw [(hseq_mem m).2.1, (hseq_mem m).2.2]; ring
      exact Monotone.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
        (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h) hbdd
    rw [hEq_ofReal, lintegral_iSup hZ_meas (fun k₁ k₂ hle g ↦ ENNReal.ofReal_le_ofReal (hZ_mono g hle))]
    refine iSup_le fun k ↦ ?_
    have ⟨hZk_int, hZk_le⟩ := hZ_int_bound k
    rw [← ofReal_integral_eq_lintegral_ofReal hZk_int (ae_of_all _ (hZ_nn k))]
    exact ENNReal.ofReal_le_ofReal hZk_le
  have hint_norm : Integrable (fun g : Fin p → V n ↦ ‖K.starProjection ∘L L ∘L colOp g‖)
      (stdGaussMat n p) := by
    refine ⟨hnorm_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hint_norm, ?_⟩
  have h1 : ∫ g, ‖K.starProjection ∘L L ∘L colOp g‖ ∂(stdGaussMat n p) ≤
      s * (Real.sqrt r + Real.sqrt p) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    rwa [ofReal_integral_eq_lintegral_ofReal hint_norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (add_le_add (Real.sqrt_le_sqrt (Nat.cast_le.mpr hKR)) le_rfl) hs)

end GaussianChevet
