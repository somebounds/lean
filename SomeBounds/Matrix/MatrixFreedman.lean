import SomeBounds.Matrix.MatBernIntrinsic
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Matrix martingale inequalities

We use the real Euclidean operator norm. Increment `i` is observed at time
`i + 1`, so the first `k` increments have indices in `Finset.range k`.
The scalar parameter `v` denotes the variance budget σ².

The proof follows J. Tropp, *Freedman's inequality for matrix martingales*
(2011), §§2–3, using E. Lieb's trace concavity theorem (1973) on each
conditional probability space. For matrix Azuma (Tropp, *User-friendly
tail bounds for sums of random matrices*, Theorem 7.1) we compensate the
observed and predictable squares separately. The intrinsic bound applies
the trace test of Tropp (2015), §7.3, to a deterministic variance bound.
See also S. Minsker (2017), *On some extensions of Bernstein's inequality
for self-adjoint operators*.
-/

open Matrix RMT MeasureTheory ProbabilityTheory IntrinsicBernstein
open scoped Matrix.Norms.L2Operator MatrixOrder
open NormedSpace
noncomputable section
namespace MatrixFreedman

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]

/-- Sum through time k, starting from zero. -/
def total {E : Type*} [AddCommMonoid E] (X : ℕ → Ω → E) (k : ℕ) (ω : Ω) : E :=
  ∑ i ∈ Finset.range k, X i ω

def trExp (A : Mat d) := trace (exp A)

lemma self (r : ℝ) : IsSelfAdjoint r := by simp [isSelfAdjoint_iff]

lemma continuous_exp_mat : Continuous (exp : Mat d → Mat d) := by
  let : NormedAlgebra ℚ (Mat d) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact exp_continuous

lemma continuous_trExp : Continuous (trExp : Mat d → ℝ) :=
  (show Continuous (trace : Mat d → ℝ) by fun_prop).comp continuous_exp_mat

lemma trExp_mono {A B : Mat d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : A ≤ B) : trExp A ≤ trExp B :=
  Matrix.trace_exp_monotone_of_le ha hb h

lemma trExp_shift (r : ℝ) (A : Mat d) :
    trExp (r • (1 : Mat d) + A) = Real.exp r * trExp A := by
  let : NormedAlgebra ℚ (Mat d) := NormedAlgebra.restrictScalars ℚ ℝ _
  have he : exp (r • (1 : Mat d)) = Real.exp r • (1 : Mat d) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.map_exp (algebraMap ℝ (Mat d)) (continuous_algebraMap _ _) r,
      Real.exp_eq_exp_ℝ]
  unfold trExp
  rw [exp_add_of_commute ((Commute.one_left A).smul_left r), he, smul_mul_assoc,
    one_mul, trace_smul, smul_eq_mul]

lemma top_le_iff (hd : 0 < d) {A : Mat d} (ha : A.IsHermitian) {r : ℝ} :
    matrixLargestEigenvalue hd A ≤ r ↔ A ≤ r • (1 : Mat d) := by
  rw [matrixLargestEigenvalue_of_isHermitian hd ha, ← Algebra.algebraMap_eq_smul_one,
    le_algebraMap_iff_spectrum_le (show IsSelfAdjoint A from ha),
    ha.spectrum_real_eq_range_eigenvalues]
  let i : Fin (Fintype.card (Fin d)) := ⟨0, by simpa using hd⟩
  constructor
  · rintro h _ ⟨j, rfl⟩
    exact (ha.eigenvalues₀_antitone (show i ≤ (Fintype.equivOfCardEq
      (Fintype.card_fin _)).symm j from Nat.zero_le _)).trans h
  · intro h
    have hi := h _ (Set.mem_range_self (f := ha.eigenvalues)
      (Fintype.equivOfCardEq (Fintype.card_fin _) i))
    simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at hi
    exact hi

lemma top_le_norm (hd : 0 < d) {A : Mat d} (ha : A.IsHermitian) :
    matrixLargestEigenvalue hd A ≤ ‖A‖ := by
  rw [matrixLargestEigenvalue_of_isHermitian hd ha]
  exact eigenvaluesToEuclideanLin_le_norm ha _

lemma cap_of_norm {A : Mat d} {v : ℝ} (ha : A.IsHermitian) (hv : ‖A‖ ≤ v) :
    A ≤ v • (1 : Mat d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact le_of_eq (Subsingleton.elim _ _)
  exact (top_le_iff hd ha).mp ((top_le_norm hd ha).trans hv)

lemma norm_psd_le {A B : Mat d} (ha : A.PosSemidef) (h : A ≤ B) : ‖A‖ ≤ ‖B‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show A = B from Subsingleton.elim _ _]
  have hb := Matrix.nonneg_iff_posSemidef.mp (ha.nonneg.trans h)
  refine (matrix_norm_le_max_largestEigenvalue_neg hd ha.isHermitian).trans (max_le ?_ ?_)
  · exact (top_le_iff hd ha.isHermitian).mpr (h.trans (cap_of_norm hb.isHermitian le_rfl))
  · refine le_trans ((top_le_iff hd ha.isHermitian.neg (r := 0)).mpr ?_) (norm_nonneg _)
    rw [zero_smul]
    exact neg_nonpos.mpr ha.nonneg

lemma scale_le {A B : Mat d} {r : ℝ} (hr : 0 ≤ r) (h : A ≤ B) : r • A ≤ r • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul hr

lemma trace_integrable {μ : Measure Ω} {X : Ω → Mat d} (hi : Integrable X μ) :
    Integrable (fun ω => trace (X ω)) μ := by
  simpa [Matrix.traceRightMulContinuousLinearMap_apply] using
    (Matrix.traceRightMulContinuousLinearMap (1 : Mat d)).integrable_comp hi

lemma shifted_integrable {μ : Measure Ω} {Z : Ω → Mat d} {H : Mat d}
    (hh : H.IsHermitian) (hz : StronglyMeasurable Z)
    (hs : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) (hi : Integrable (fun ω => exp (Z ω)) μ) :
    Integrable (fun ω => trExp (H + Z ω)) μ := by
  refine ((trace_integrable hi).const_mul (Real.exp ‖H‖)).mono'
    (continuous_trExp.comp_stronglyMeasurable (stronglyMeasurable_const.add hz)).aestronglyMeasurable ?_
  filter_upwards [hs] with ω hw
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ trExp (H + Z ω) from trace_exp_nonneg_of_isHermitian (hh.add hw))]
  change _ ≤ Real.exp ‖H‖ * trExp (Z ω)
  rw [← trExp_shift]
  refine trExp_mono (hh.add hw) ((isHermitian_one.smul (self _)).add hw) (add_le_add_left ?_ _)
  exact cap_of_norm hh le_rfl

section Conditional

variable [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma ae_fiber (hm : m ≤ m₀) {P : Ω → Prop} (hp : ∀ᵐ ω ∂μ, P ω) :
    ∀ᵐ ω ∂μ, ∀ᵐ y ∂condExpKernel μ m ω, P y := by
  apply ae_of_ae_trim hm
  apply Measure.ae_ae_of_ae_comp
  rwa [condExpKernel_comp_trim hm]

/-- A predictable matrix is constant almost surely on almost every conditional space. -/
lemma freeze (hm : m ≤ m₀) {H : Ω → Mat d} (hh : StronglyMeasurable[m] H) :
    ∀ᵐ ω ∂μ, ∀ᵐ y ∂condExpKernel μ m ω, H y = H ω := by
  apply ae_of_ae_trim hm
  apply Measure.ae_ae_of_ae_compProd (p := fun z : Ω × Ω => H z.2 = H z.1)
  rw [compProd_trim_condExpKernel hm]
  have hd : @Measurable Ω (Ω × Ω) m₀ (m.prod m₀) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  have he : MeasurableSet[m.prod m₀] {z : Ω × Ω | H z.2 = H z.1} :=
    ((hh.mono hm).comp_measurable (@measurable_snd Ω Ω m m₀)).measurableSet_eq_fun
      (hh.comp_measurable (@measurable_fst Ω Ω m m₀))
  exact (@ae_map_iff Ω (Ω × Ω) m₀ (m.prod m₀) μ Function.diag
    ⟨Function.diag, hd, Filter.EventuallyEq.rfl⟩
    (fun z => H z.2 = H z.1) he).2 (Filter.Eventually.of_forall fun _ => rfl)

/-- A conditional upper bound for a nonnegative quantity also proves integrability. -/
lemma integrate_fibers (hm : m ≤ m₀) {f b : Ω → ℝ}
    (hf : StronglyMeasurable f) (hn : ∀ᵐ ω ∂μ, 0 ≤ f ω) (hb : Integrable b μ)
    (h : ∀ᵐ ω ∂μ, Integrable f (condExpKernel μ m ω) ∧
      (∫ y, f y ∂condExpKernel μ m ω) ≤ b ω) :
    Integrable f μ ∧ μ[f | m] ≤ᵐ[μ] b := by
  let K : Kernel Ω Ω := Kernel.comap (condExpKernel μ m) id (measurable_id'' hm)
  have hk : K ∘ₘ μ = μ := by
    unfold K
    rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map, ← trim_eq_map hm, condExpKernel_comp_trim hm]
  have hi : Integrable f μ := by
    rw [← hk]
    refine (Measure.integrable_comp_iff hf.aestronglyMeasurable).2 ⟨h.mono fun _ a => a.1,
      hb.mono' (hf.norm.integral_kernel.aestronglyMeasurable) ?_⟩
    filter_upwards [h, ae_fiber hm hn] with ω hw hw'
    change ‖∫ y, ‖f y‖ ∂condExpKernel μ m ω‖ ≤ b ω
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (integral_congr_ae (hw'.mono fun y hy => Real.norm_of_nonneg hy)).le.trans hw.2
  exact ⟨hi, (condExp_ae_eq_integral_condExpKernel hm hi).le.trans (h.mono fun _ a => a.2)⟩

/-- Conditional Lieb inequality with a predictable exponential majorant.
No integrability of the compensated trace is assumed. -/
theorem conditional_lieb (hm : m ≤ m₀) {H G Z : Ω → Mat d}
    (mh : StronglyMeasurable[m] H) (mz : StronglyMeasurable Z)
    (hh : ∀ᵐ ω ∂μ, (H ω).IsHermitian) (hg : ∀ᵐ ω ∂μ, (G ω).IsHermitian)
    (hz : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (hi : Integrable (fun ω => exp (Z ω)) μ)
    (hc : ∀ᵐ ω ∂μ, μ[fun y => exp (Z y) | m] ω ≤ exp (G ω))
    (hb : Integrable (fun ω => trExp (H ω + G ω)) μ) :
    Integrable (fun ω => trExp (H ω + Z ω)) μ ∧
      μ[fun ω => trExp (H ω + Z ω) | m] ≤ᵐ[μ] fun ω => trExp (H ω + G ω) := by
  apply integrate_fibers hm (continuous_trExp.comp_stronglyMeasurable ((mh.mono hm).add mz))
    ((hh.and hz).mono fun _ h => trace_exp_nonneg_of_isHermitian (h.1.add h.2)) hb
  filter_upwards [hh, hg, ae_fiber hm hz, freeze (μ := μ) hm mh, hi.condExpKernel_ae (m := m),
    condExp_ae_eq_integral_condExpKernel hm hi, hc] with ω hH hG hZ hF hI hE hC
  have heq : (fun y => trExp (H y + Z y)) =ᵐ[condExpKernel μ m ω]
      fun y => trExp (H ω + Z y) := hF.mono fun y hy => by simp only [hy]
  have ht := shifted_integrable hH mz hZ hI
  refine ⟨ht.congr heq.symm, (integral_congr_ae heq).le.trans ?_⟩
  refine (lieb_inequality_random_matrices_hdp_5_4_9 _ _ Z hH hZ ht hI).trans ?_
  rw [hE] at hC
  have hl := Matrix.cfc_log_le_log_of_le_posDef
    (integral_exp_posDef_of_ae_isHermitian hZ hI) hC
  rw [CFC.log_exp _ (ha := (show IsSelfAdjoint (G ω) from hG))] at hl
  exact trExp_mono (hH.add (IsSelfAdjoint.log).isHermitian) (hH.add hG)
    (add_le_add_right hl _)

/-- Conditional Lieb in logarithmic form, with a random shift known at time m. -/
theorem conditional_lieb_log (hm : m ≤ m₀) {H Z : Ω → Mat d}
    (mh : StronglyMeasurable[m] H)
    (hh : ∀ᵐ ω ∂μ, (H ω).IsHermitian) (hz : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (hi : Integrable (fun ω => exp (Z ω)) μ)
    (ht : Integrable (fun ω => trExp (H ω + Z ω)) μ) :
    μ[fun y => trExp (H y + Z y) | m] ≤ᵐ[μ]
      fun ω => trExp (H ω + CFC.log (μ[fun y => exp (Z y) | m] ω)) := by
  filter_upwards [hh, ae_fiber hm hz, freeze (μ := μ) hm mh, hi.condExpKernel_ae (m := m),
    ht.condExpKernel_ae (m := m), condExp_ae_eq_integral_condExpKernel hm hi,
    condExp_ae_eq_integral_condExpKernel hm ht] with ω hH hZ hF hI hT hE hL
  have heq : (fun y => trExp (H y + Z y)) =ᵐ[condExpKernel μ m ω]
      fun y => trExp (H ω + Z y) := hF.mono fun y hy => by simp only [hy]
  rw [hL, hE, integral_congr_ae heq]
  exact lieb_inequality_random_matrices_hdp_5_4_9 _ _ Z hH hZ (hT.congr heq) hI

end Conditional

/-! ## The compensated trace and the first crossing -/

variable {μ : Measure Ω} {F : Filtration ℕ m₀} {Z G X B : ℕ → Ω → Mat d}

/-- The conditional matrix exponential is bounded by a predictable exponential. -/
structure Majorant (μ : Measure Ω) (F : Filtration ℕ m₀) (Z G : ℕ → Ω → Mat d) : Prop where
  adapted : ∀ i, StronglyMeasurable[F (i+1)] (Z i)
  predictable : ∀ i, StronglyMeasurable[F i] (G i)
  herm : ∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian
  hermG : ∀ i, ∀ᵐ ω ∂μ, (G i ω).IsHermitian
  intExp : ∀ i, Integrable (fun ω => exp (Z i ω)) μ
  bound : ∀ i, ∀ᵐ ω ∂μ, μ[fun y => exp (Z i y) | F i] ω ≤ exp (G i ω)

def potential (H : Mat d) (Z G : ℕ → Ω → Mat d) (k : ℕ) (ω : Ω) :=
  H + total Z k ω - total G k ω

lemma herm_total (h : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) (k : ℕ) :
    ∀ᵐ ω ∂μ, (total X k ω).IsHermitian := by
  filter_upwards [ae_all_iff.2 h] with ω hw
  unfold total IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (hw i).eq

lemma Majorant.hermP (h : Majorant μ F Z G) {H : Mat d} (hh : H.IsHermitian) (k : ℕ) :
    ∀ᵐ ω ∂μ, (potential H Z G k ω).IsHermitian :=
  ((herm_total h.herm k).and (herm_total h.hermG k)).mono fun _ a => (hh.add a.1).sub a.2

lemma Majorant.adaptedP (h : Majorant μ F Z G) (H : Mat d) (k : ℕ) :
    StronglyMeasurable[F k] (potential H Z G k) := by
  unfold potential total
  refine (stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun i hi =>
    (h.adapted i).mono (F.mono (Finset.mem_range.mp hi)))).sub ?_
  exact Finset.stronglyMeasurable_fun_sum _ fun i hi =>
    (h.predictable i).mono (F.mono (Finset.mem_range.mp hi).le)

variable [IsProbabilityMeasure μ]

/-- Ville's inequality for an event that entails a crossing by time n. -/
theorem crossing {f : ℕ → Ω → ℝ} (hs : Supermartingale f F μ)
    (h0 : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ f k ω) {a : ℝ} (ha : 0 < a) {n : ℕ} {s : Set Ω}
    (he : ∀ᵐ ω ∂μ, ω ∈ s → ∃ k ≤ n, a ≤ f k ω) :
    μ.real s ≤ (∫ ω, f 0 ω ∂μ) / a := by
  let τ : Ω → WithTop ℕ := fun ω => ↑(hittingBtwn f (Set.Ici a) 0 n ω)
  have ht : IsStoppingTime F τ :=
    hs.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hb : ∀ ω, τ ω ≤ (n : WithTop ℕ) := fun ω => WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hi : Integrable (stoppedValue f τ) μ := by
    have hi' : Integrable (-(stoppedValue f τ)) μ := hs.neg.integrable_stoppedValue ht hb
    exact integrable_neg_iff.mp hi'
  have hm := hs.neg.expected_stoppedValue_mono (isStoppingTime_const F 0) ht
    (fun ω => by simp [τ]) hb
  rw [stoppedValue_const] at hm
  change (∫ ω, -f 0 ω ∂μ) ≤ ∫ ω, -stoppedValue f τ ω ∂μ at hm
  rw [integral_neg, integral_neg, neg_le_neg_iff] at hm
  have hn : 0 ≤ᵐ[μ] stoppedValue f τ :=
    (ae_all_iff.2 h0).mono fun ω h => h (τ ω).untopA
  have hm' := mul_meas_ge_le_integral_of_nonneg hn hi a
  have hsub : μ s ≤ μ {ω | a ≤ stoppedValue f τ ω} := by
    apply measure_mono_ae
    filter_upwards [he] with ω hw hw'
    obtain ⟨k, hk, ha'⟩ := hw hw'
    exact stoppedValue_hittingBtwn_mem (s := Set.Ici a) ⟨k, ⟨Nat.zero_le k, hk⟩, ha'⟩
  rw [le_div_iff₀ ha, mul_comm]
  exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) hsub) ha.le).trans
    (hm'.trans hm)

variable [StandardBorelSpace Ω]

theorem trace_supermartingale (h : Majorant μ F Z G) {H : Mat d} (hh : H.IsHermitian) :
    Supermartingale (fun k ω => trExp (potential H Z G k ω)) F μ := by
  let f := fun k ω => trExp (potential H Z G k ω)
  have step (k : ℕ) (hi : Integrable (f k) μ) :
      Integrable (f (k+1)) μ ∧ μ[f (k+1) | F k] ≤ᵐ[μ] f k := by
    let L := fun ω => potential H Z G k ω - G k ω
    have hprev : (fun ω => trExp (L ω + G k ω)) = f k := by
      funext ω
      simp only [L, f, sub_add_cancel]
    have hnext : (fun ω => trExp (L ω + Z k ω)) = f (k+1) := by
      funext ω
      simp only [L, f, potential, total, Finset.sum_range_succ]
      congr 1
      abel
    have c := conditional_lieb (F.le k) (H := L) (G := G k) (Z := Z k)
      ((h.adaptedP H k).sub (h.predictable k)) ((h.adapted k).mono (F.le _))
      (((h.hermP hh k).and (h.hermG k)).mono fun _ a => a.1.sub a.2)
      (h.hermG k) (h.herm k) (h.intExp k) (h.bound k) (hprev.symm ▸ hi)
    rwa [hnext, hprev] at c
  have hi (k : ℕ) : Integrable (f k) μ := by
    induction k with
    | zero => simp only [f, potential, total, Finset.range_zero, Finset.sum_empty, add_zero,
        sub_zero]; exact integrable_const _
    | succ k ih => exact (step k ih).1
  exact supermartingale_nat (fun k => continuous_trExp.comp_stronglyMeasurable (h.adaptedP H k))
    hi fun k => (step k (hi k)).2

/-- The initial shift H may be chosen before constructing the supermartingale. -/
theorem master_trace_shift (h : Majorant μ F Z G) {H : Mat d} (hh : H.IsHermitian) (n : ℕ) :
    (∫ ω, trExp (potential H Z G n ω) ∂μ) ≤ trExp H := by
  have c := (trace_supermartingale h hh).setIntegral_le (Nat.zero_le n) MeasurableSet.univ
  simpa [potential, total] using c

theorem master_trace (h : Majorant μ F Z G) (n : ℕ) :
    (∫ ω, trExp (total Z n ω - total G n ω) ∂μ) ≤ d := by
  simpa [potential, trExp] using master_trace_shift h isHermitian_zero n

/-- A deterministic cap on the sum of the predictable majorants. -/
theorem master_fixed (h : Majorant μ F Z G) {H : Mat d} (hh : H.IsHermitian) {n : ℕ}
    (hc : ∀ᵐ ω ∂μ, total G n ω ≤ H) :
    Integrable (fun ω => trExp (total Z n ω)) μ ∧
      (∫ ω, trExp (total Z n ω) ∂μ) ≤ trExp H := by
  have hb := (trace_supermartingale h hh).integrable n
  have hm : StronglyMeasurable (total Z n) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ => (h.adapted i).mono (F.le _)
  have hl : ∀ᵐ ω ∂μ, trExp (total Z n ω) ≤ trExp (potential H Z G n ω) := by
    filter_upwards [hc, herm_total h.herm n, h.hermP hh n] with ω a b c
    apply trExp_mono b c
    rw [potential, le_sub_iff_add_le, add_comm (total Z n ω)]
    exact add_le_add_left a _
  have hi := hb.mono' (continuous_trExp.comp_stronglyMeasurable hm).aestronglyMeasurable
    (by
      filter_upwards [hl, herm_total h.herm n] with ω a b
      rw [Real.norm_of_nonneg (show 0 ≤ trExp (total Z n ω) from trace_exp_nonneg_of_isHermitian b)]
      exact a)
  exact ⟨hi, (integral_mono_ae hi hb hl).trans (master_trace_shift h hh n)⟩

/-- A crossing is controlled by comparing its matrix exponent to the potential. -/
theorem master_crossing (hd : 0 < d) (h : Majorant μ F Z G) {θ t c : ℝ} (hθ : 0 ≤ θ)
    {n : ℕ} {s : Set Ω} (he : ∀ᵐ ω ∂μ, ω ∈ s → ∃ k ≤ n, ∃ A : Mat d,
      A.IsHermitian ∧ t ≤ matrixLargestEigenvalue hd A ∧
        θ • A - c • (1 : Mat d) ≤ potential 0 Z G k ω) :
    μ.real s ≤ (d : ℝ) * Real.exp (-(θ*t) + c) := by
  have hs := trace_supermartingale h isHermitian_zero
  have hp := h.hermP isHermitian_zero
  have hi : (∫ ω, trExp (potential 0 Z G 0 ω) ∂μ) = (d : ℝ) := by
    simp [potential, total, trExp]
  rw [show -(θ*t) + c = - (θ*t - c) by ring, Real.exp_neg, ← div_eq_mul_inv, ← hi]
  apply crossing hs (fun k => (hp k).mono fun _ a => trace_exp_nonneg_of_isHermitian a)
    (Real.exp_pos _) (n := n)
  filter_upwards [he, ae_all_iff.2 hp] with ω hw hs' hw'
  obtain ⟨k, hk, A, hA, ht, hle⟩ := hw hw'
  refine ⟨k, hk, ?_⟩
  rw [sub_eq_neg_add, Real.exp_add]
  have hl := mul_le_mul_of_nonneg_left
    (exp_mul_le_trace_exp_smul_of_largestEigenvalue_ge hd hA hθ ht) (Real.exp_pos (-c)).le
  refine hl.trans ?_
  change Real.exp (-c) * trExp (θ • A) ≤ _
  rw [← trExp_shift]
  apply trExp_mono ((isHermitian_one.smul (self _)).add (hA.smul (self θ))) (hs' k)
  rwa [neg_smul, ← sub_eq_neg_add]

/-- Joint event for the partial sum and its variance budget. -/
def upperEvent (hd : 0 < d) (X B : ℕ → Ω → Mat d) (n : ℕ) (t v : ℝ) :=
  {ω | ∃ k ≤ n, t ≤ matrixLargestEigenvalue hd (total X k ω) ∧
    matrixLargestEigenvalue hd (total B k ω) ≤ v}

def scaled (r : ℝ) (X : ℕ → Ω → Mat d) := fun i ω => r • X i ω

omit m₀ [StandardBorelSpace Ω] in
lemma total_scaled (r : ℝ) (X : ℕ → Ω → Mat d) (k : ℕ) (ω : Ω) :
    total (scaled r X) k ω = r • total X k ω := by simp [scaled, total, Finset.smul_sum]

/-- Tropp (2011), Theorem 2.3, at a fixed nonnegative Laplace parameter. -/
theorem master_maximal (hd : 0 < d) {θ g t v : ℝ} (hθ : 0 ≤ θ) (hg : 0 ≤ g)
    (h : Majorant μ F (scaled θ X) (scaled g B))
    (hx : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hb : ∀ i, ∀ᵐ ω ∂μ, (B i ω).IsHermitian) (n : ℕ) :
    μ.real (upperEvent hd X B n t v) ≤ (d : ℝ) * Real.exp (-(θ*t) + g*v) := by
  apply master_crossing hd h hθ (n := n)
  filter_upwards [ae_all_iff.2 (herm_total hx), ae_all_iff.2 (herm_total hb)] with ω hX hB hw
  obtain ⟨k, hk, ht, hv⟩ := hw
  refine ⟨k, hk, total X k ω, hX k, ht, ?_⟩
  rw [potential, zero_add, total_scaled, total_scaled, ← smul_smul]
  exact sub_le_sub_left (scale_le hg ((top_le_iff hd (hB k)).mp hv)) _

/-! ## Scalar envelopes and conditional second moments -/

/-- Integral remainder, including the value at zero. -/
def remainder (x : ℝ) := ∫ s : ℝ in (0 : ℝ)..1, (1-s) * Real.exp (s*x)

lemma remainder_eq (x : ℝ) : x^2 * remainder x = Real.exp x - 1 - x := by
  let f := fun s : ℝ => (1 + (1-s)*x) * Real.exp (s*x)
  have hd (s : ℝ) : HasDerivAt f (x^2 * ((1-s)*Real.exp (s*x))) s := by
    convert (((((hasDerivAt_id' s).const_sub 1).mul_const x).const_add 1).mul
      ((hasDerivAt_id' s).mul_const x).exp) using 1
    ring
  unfold remainder
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((by fun_prop : Continuous (fun s : ℝ => x^2 * ((1-s)*Real.exp (s*x)))).intervalIntegrable _ _)]
  simp [f]
  ring

lemma remainder_mono : Monotone remainder := by
  intro x y h
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro s hs
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs.1)) (sub_nonneg.mpr hs.2)

def bennettRate (R θ : ℝ) := (Real.exp (θ*R) - 1 - θ*R) / R^2

lemma bennett_nonneg (R θ : ℝ) : 0 ≤ bennettRate R θ :=
  div_nonneg (by linarith [Real.add_one_le_exp (θ*R)]) (sq_nonneg _)

lemma upper_envelope {R θ g x : ℝ} (hθ : 0 ≤ θ) (hx : x ≤ R)
    (hg : θ^2 * remainder (θ*R) ≤ g) :
    Real.exp (θ*x) ≤ 1 + θ*x + g*x^2 := by
  have h := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (remainder_mono (mul_le_mul_of_nonneg_left hx hθ))
      (sq_nonneg θ)).trans hg) (sq_nonneg x)
  linarith only [h, remainder_eq (θ*x)]

lemma bennett_envelope {R θ x : ℝ} (hr : 0 < R) (hθ : 0 ≤ θ) (hx : x ≤ R) :
    Real.exp (θ*x) ≤ 1 + θ*x + bennettRate R θ*x^2 := by
  apply upper_envelope hθ hx
  rw [bennettRate, le_div_iff₀ (sq_pos_of_pos hr), ← remainder_eq]
  exact le_of_eq (by ring)

lemma bernstein_envelope {R θ x : ℝ} (hr : 0 ≤ R) (hθ : 0 ≤ θ) (hx : x ≤ R)
    (hd : 0 < 1 - |θ| * R / 3) :
    Real.exp (θ*x) ≤ 1 + θ*x + matrixBernsteinMgfRate R θ*x^2 := by
  apply upper_envelope hθ hx
  rcases hr.eq_or_lt with rfl | hp
  · have h0 : remainder 0 = 1/2 := by
      simp only [remainder, mul_zero, Real.exp_zero, mul_one]
      rw [intervalIntegral.integral_sub (intervalIntegrable_const)
        ((show Continuous (fun s : ℝ => s) from continuous_id).intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
      norm_num
    simp [matrixBernsteinMgfRate, h0, div_eq_mul_inv]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    have h := matrixBernstein_scalar_mgfRate_envelope hd (le_of_eq (abs_of_nonneg hr))
    linarith only [remainder_eq (θ*R), h]

/-- A scalar bound for Azuma which requires no commutation of the predictable
bound with the observed square. -/
lemma azuma_envelope (x : ℝ) : Real.exp (x - x^2) ≤ 1 + x + x^2 := by
  rw [← neg_sub, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm (1 + x + x^2)]
  calc
    (1 : ℝ) ≤ (x^2 - x + 1) * (1 + x + x^2) := by nlinarith [sq_nonneg (x^2)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by nlinarith [sq_nonneg (x+1/2)])

lemma square_psd {A : Mat d} (ha : A.IsHermitian) : (A^2).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose A
  rwa [ha.eq, ← pow_two] at h

/-- Functional calculus transfers both scalar bounds to the same quadratic majorant. -/
lemma spectral_envelope {A : Mat d} (ha : A.IsHermitian) (θ b g : ℝ)
    (h : ∀ x ∈ spectrum ℝ A, Real.exp (θ*x - b*x^2) ≤ 1 + θ*x + g*x^2) :
    exp (θ • A - b • A^2) ≤ 1 + θ • A + g • A^2 := by
  have hs : IsSelfAdjoint A := ha
  have hq : (θ • A - b • A^2).IsHermitian :=
    (ha.smul (self θ)).sub ((square_psd ha).isHermitian.smul (self b))
  have hl := (cfc_le_iff (Real.exp ∘ (fun x : ℝ => θ*x - b*x^2))
    (fun x : ℝ => 1 + θ*x + g*x^2) A (ha := hs)).2 h
  rw [cfc_comp Real.exp _ A hs, cfc_sub (a := A) (f := fun x : ℝ => θ*x)
    (g := fun x : ℝ => b*x^2), cfc_add (a := A) (f := fun x : ℝ => 1+θ*x)
    (g := fun x : ℝ => g*x^2), cfc_const_add (1 : ℝ) (fun x : ℝ => θ*x) A (ha := hs),
    cfc_const_mul_id θ A hs, cfc_const_mul b (fun x : ℝ => x^2) A,
    cfc_const_mul g (fun x : ℝ => x^2) A, cfc_pow_id (R := ℝ) A 2 hs,
    CFC.real_exp_eq_normedSpace_exp (a := θ • A - b • A^2) (ha := (show IsSelfAdjoint (θ • A - b • A^2) from hq))] at hl
  simpa using hl

/-- Square-integrable Hermitian martingale differences. -/
structure Differences (μ : Measure Ω) (F : Filtration ℕ m₀) (X : ℕ → Ω → Mat d) : Prop where
  adapted : ∀ i, StronglyMeasurable[F (i+1)] (X i)
  herm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian
  intX : ∀ i, Integrable (X i) μ
  intSq : ∀ i, Integrable (fun ω => (X i ω)^2) μ
  centered : ∀ i, μ[X i | F i] =ᵐ[μ] 0

/-- Summing these increments gives the predictable quadratic variation. -/
def variance (μ : Measure Ω) (F : Filtration ℕ m₀) (X : ℕ → Ω → Mat d) :=
  fun i => μ[fun ω => (X i ω)^2 | F i]

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] in
lemma Differences.neg (h : Differences μ F X) : Differences μ F (-X) := by
  refine ⟨fun i => (h.adapted i).neg, fun i => (h.herm i).mono fun _ a => a.neg,
    fun i => (h.intX i).neg, fun i => ?_, fun i => ?_⟩
  · simpa using h.intSq i
  · filter_upwards [condExp_neg (μ := μ) (X i) (F i), h.centered i] with ω h₁ h₂
    change μ[-X i | F i] ω = 0
    simp only [h₁, Pi.neg_apply, h₂, Pi.zero_apply, neg_zero]

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] in
@[simp] lemma variance_neg : variance μ F (-X) = variance μ F X := by
  funext i
  simp [variance]

lemma Differences.psd (h : Differences μ F X) (i : ℕ) :
    ∀ᵐ ω ∂μ, (variance μ F X i ω).PosSemidef := by
  filter_upwards [condExp_ae_eq_integral_condExpKernel (F.le i) (h.intSq i),
    (h.intSq i).condExpKernel_ae (m := F i), ae_fiber (F.le i) (h.herm i)] with ω he hi hh
  unfold variance
  rw [he]
  exact Matrix.integral_posSemidef_of_ae hi (hh.mono fun _ a => square_psd a)

lemma Differences.hermV (h : Differences μ F X) (i : ℕ) :
    ∀ᵐ ω ∂μ, (variance μ F X i ω).IsHermitian := (h.psd i).mono fun _ a => a.isHermitian

def adjusted (θ b : ℝ) (X : ℕ → Ω → Mat d) :=
  fun i ω => θ • X i ω - b • (X i ω)^2

set_option maxHeartbeats 800000 in
theorem quadratic_majorant (h : Differences μ F X) {θ b g : ℝ} (hg : 0 ≤ g)
    (henv : ∀ i, ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (X i ω),
      Real.exp (θ*x - b*x^2) ≤ 1 + θ*x + g*x^2) :
    Majorant μ F (adjusted θ b X) (scaled g (variance μ F X)) := by
  let Z := adjusted θ b X
  have hm (i : ℕ) : StronglyMeasurable[F (i+1)] (Z i) :=
    ((h.adapted i).const_smul θ).sub (((h.adapted i).pow 2).const_smul b)
  have hs (i : ℕ) : ∀ᵐ ω ∂μ, (Z i ω).IsHermitian := (h.herm i).mono fun _ a =>
    (a.smul (self θ)).sub ((square_psd a).isHermitian.smul (self b))
  let Q := fun i ω => (1 : Mat d) + θ • X i ω + g • (X i ω)^2
  have hq (i : ℕ) : Integrable (Q i) μ :=
    ((integrable_const _).add ((h.intX i).smul θ)).add ((h.intSq i).smul g)
  have he (i : ℕ) : ∀ᵐ ω ∂μ, exp (Z i ω) ≤ Q i ω :=
    ((h.herm i).and (henv i)).mono fun _ a => spectral_envelope a.1 θ b g a.2
  have hi (i : ℕ) : Integrable (fun ω => exp (Z i ω)) μ := by
    refine (hq i).mono (continuous_exp_mat.comp_stronglyMeasurable
      ((hm i).mono (F.le _))).aestronglyMeasurable ?_
    filter_upwards [he i, hs i] with ω hle hw
    exact norm_psd_le (Matrix.exp_posDef_of_isHermitian hw).posSemidef hle
  refine ⟨hm, fun _ => stronglyMeasurable_condExp.const_smul g, hs,
    fun i => (h.hermV i).mono fun _ a => a.smul (self g), hi, ?_⟩
  intro i
  filter_upwards [condExp_ae_eq_integral_condExpKernel (F.le i) (hi i),
    condExp_ae_eq_integral_condExpKernel (F.le i) (h.intSq i),
    condExp_ae_eq_integral_condExpKernel (F.le i) (h.intX i), h.centered i,
    (hi i).condExpKernel_ae (m := F i), (hq i).condExpKernel_ae (m := F i),
    (h.intX i).condExpKernel_ae (m := F i), (h.intSq i).condExpKernel_ae (m := F i),
    ae_fiber (F.le i) (he i), h.psd i] with ω he' hv hx hz hi' hq' hx' hv' hl hp
  refine he'.le.trans ((integral_matrix_le_of_ae_le hi' hq' hl).trans ?_)
  refine le_trans ?_ (one_add_smul_le_exp_smul_of_posSemidef hp hg)
  unfold Q variance
  rw [integral_add (f := fun y => (1 : Mat d) + θ • X i y) (g := fun y => g • (X i y)^2)
      ((integrable_const _).add (hx'.smul θ)) (hv'.smul g),
    integral_add (f := fun _ => (1 : Mat d)) (g := fun y => θ • X i y)
      (integrable_const _) (hx'.smul θ), integral_const, integral_smul,
    integral_smul, ← hx, hz, hv]
  simp

theorem freedman_majorant (hd : 0 < d) (h : Differences μ F X) {θ g R : ℝ} (hg : 0 ≤ g)
    (hr : ∀ i, ∀ᵐ ω ∂μ, matrixLargestEigenvalue hd (X i ω) ≤ R)
    (henv : ∀ x ≤ R, Real.exp (θ*x) ≤ 1 + θ*x + g*x^2) :
    Majorant μ F (scaled θ X) (scaled g (variance μ F X)) := by
  have he : adjusted θ 0 X = scaled θ X := by funext i ω; simp [adjusted, scaled]
  rw [← he]
  apply quadratic_majorant h hg
  intro i
  filter_upwards [hr i, h.herm i] with ω hw ha x hx
  have hle := (top_le_iff hd ha).mp hw
  rw [← Algebra.algebraMap_eq_smul_one,
    le_algebraMap_iff_spectrum_le (show IsSelfAdjoint _ from ha)] at hle
  simpa only [zero_mul, sub_zero] using henv x (hle x hx)

/-! ## Matrix Freedman -/

variable {t R v : ℝ} {n : ℕ}

def bennett (v R t : ℝ) :=
  Real.exp (-(v/R^2) * ((1+R*t/v)*Real.log (1+R*t/v) - R*t/v))

def bernstein (v R t : ℝ) := Real.exp (-(t^2/2) / (v+R*t/3))

def normEvent (hd : 0 < d) (X B : ℕ → Ω → Mat d) (n : ℕ) (t v : ℝ) :=
  {ω | ∃ k ≤ n, t ≤ ‖total X k ω‖ ∧ matrixLargestEigenvalue hd (total B k ω) ≤ v}

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] in
lemma upper_of_norm (hd : 0 < d) (h : Differences μ F X)
    (hr : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R) :
    ∀ i, ∀ᵐ ω ∂μ, matrixLargestEigenvalue hd (X i ω) ≤ R :=
  fun i => ((h.herm i).and (hr i)).mono fun _ a => (top_le_norm hd a.1).trans a.2

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] in
lemma neg_bound (hr : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R) :
    ∀ i, ∀ᵐ ω ∂μ, ‖(-X) i ω‖ ≤ R := by simpa using hr

omit m₀ [StandardBorelSpace Ω] in
@[simp] lemma total_neg (X : ℕ → Ω → Mat d) (k : ℕ) (ω : Ω) :
    total (-X) k ω = -total X k ω := by simp [total, Finset.sum_neg_distrib]

omit [StandardBorelSpace Ω] in
lemma norm_union (hd : 0 < d) (h : Differences μ F X) {p : ℝ}
    (hu : μ.real (upperEvent hd X B n t v) ≤ p)
    (hl : μ.real (upperEvent hd (-X) B n t v) ≤ p) :
    μ.real (normEvent hd X B n t v) ≤ 2*p := by
  rw [two_mul]
  refine probability_real_le_of_ae_subset_union ?_ hu hl
  filter_upwards [ae_all_iff.2 (herm_total h.herm)] with ω hw he
  obtain ⟨k, hk, ht, hv⟩ := he
  rcases matrix_norm_ge_imp_largestEigenvalue_or_neg hd (hw k) ht with ha | ha
  · exact Or.inl ⟨k, hk, ha, hv⟩
  · exact Or.inr ⟨k, hk, by rwa [total_neg], hv⟩

omit [StandardBorelSpace Ω] in
lemma fixed_of_upper (hd : 0 < d) (hb : ∀ i, ∀ᵐ ω ∂μ, (B i ω).IsHermitian)
    (hc : ∀ᵐ ω ∂μ, total B n ω ≤ v • (1 : Mat d)) :
    μ.real {ω | t ≤ matrixLargestEigenvalue hd (total X n ω)} ≤
      μ.real (upperEvent hd X B n t v) := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hc, herm_total hb n] with ω a b hw
  exact ⟨n, le_rfl, hw, (top_le_iff hd b).mpr a⟩

omit [StandardBorelSpace Ω] in
lemma fixed_of_norm (hd : 0 < d) (hb : ∀ i, ∀ᵐ ω ∂μ, (B i ω).IsHermitian)
    (hc : ∀ᵐ ω ∂μ, total B n ω ≤ v • (1 : Mat d)) :
    μ.real {ω | t ≤ ‖total X n ω‖} ≤ μ.real (normEvent hd X B n t v) := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hc, herm_total hb n] with ω a b hw
  exact ⟨n, le_rfl, hw, (top_le_iff hd b).mpr a⟩

/-- Tropp (2011), Theorem 3.1. Only the top eigenvalue of each difference is bounded. -/
theorem freedman_bennett (hd : 0 < d) (h : Differences μ F X)
    (hr : ∀ i, ∀ᵐ ω ∂μ, matrixLargestEigenvalue hd (X i ω) ≤ R)
    (hR : 0 < R) (hv : 0 < v) (ht : 0 ≤ t) (n : ℕ) :
    μ.real (upperEvent hd X (variance μ F X) n t v) ≤ d * bennett v R t := by
  let θ := Real.log (1+R*t/v) / R
  have hθ : 0 ≤ θ := div_nonneg (Real.log_nonneg (by simp; positivity)) hR.le
  have hg := bennett_nonneg R θ
  refine (master_maximal hd hθ hg (freedman_majorant hd h hg hr
    (fun _ hx => bennett_envelope hR hθ hx)) h.herm h.hermV n).trans_eq ?_
  unfold bennett bennettRate
  rw [show θ * R = Real.log (1+R*t/v) from div_mul_cancel₀ _ hR.ne',
    Real.exp_log (by positivity)]
  unfold θ
  congr 2
  field_simp
  ring

theorem freedman_bennett_norm (hd : 0 < d) (h : Differences μ F X)
    (hr : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R)
    (hR : 0 < R) (hv : 0 < v) (ht : 0 ≤ t) (n : ℕ) :
    μ.real (normEvent hd X (variance μ F X) n t v) ≤ 2*d*bennett v R t := by
  rw [mul_assoc]
  apply norm_union hd h (freedman_bennett hd h (upper_of_norm hd h hr) hR hv ht n)
  simpa only [variance_neg] using
    freedman_bennett hd h.neg (upper_of_norm hd h.neg (neg_bound hr)) hR hv ht n

theorem freedman_bennett_fixed (hd : 0 < d) (h : Differences μ F X)
    (hr : ∀ i, ∀ᵐ ω ∂μ, matrixLargestEigenvalue hd (X i ω) ≤ R)
    (hR : 0 < R) (hv : 0 < v) (ht : 0 ≤ t)
    (hc : ∀ᵐ ω ∂μ, total (variance μ F X) n ω ≤ v • (1 : Mat d)) :
    μ.real {ω | t ≤ matrixLargestEigenvalue hd (total X n ω)} ≤ d * bennett v R t :=
  (fixed_of_upper hd h.hermV hc).trans (freedman_bennett hd h hr hR hv ht n)

lemma optimized_majorant (hd : 0 < d) (h : Differences μ F X)
    (hr : ∀ i, ∀ᵐ ω ∂μ, matrixLargestEigenvalue hd (X i ω) ≤ R)
    (hR : 0 ≤ R) (hv : 0 < v) (ht : 0 ≤ t) :
    Majorant μ F (scaled (matrixBernsteinOptimizingLambda v R t) X)
      (scaled (matrixBernsteinMgfRate R (matrixBernsteinOptimizingLambda v R t))
        (variance μ F X)) := by
  have hd' := matrixBernsteinMgfRate_den_optimizingLambda_pos hv hR ht
  exact freedman_majorant hd h (matrixBernsteinMgfRate_nonneg hd'.le) hr fun _ hx =>
    bernstein_envelope hR (matrixBernsteinOptimizingLambda_nonneg hv.le hR ht) hx hd'

/-- Matrix Freedman, Tropp (2011), Theorem 1.2. -/
theorem freedman_maximal (hd : 0 < d) (h : Differences μ F X)
    (hr : ∀ i, ∀ᵐ ω ∂μ, matrixLargestEigenvalue hd (X i ω) ≤ R)
    (hR : 0 ≤ R) (hv : 0 < v) (ht : 0 ≤ t) (n : ℕ) :
    μ.real (upperEvent hd X (variance μ F X) n t v) ≤ d * bernstein v R t := by
  have hg := matrixBernsteinMgfRate_nonneg
    (matrixBernsteinMgfRate_den_optimizingLambda_pos hv hR ht).le
  unfold bernstein
  rw [← matrixBernstein_chernoffExponent_optimizingLambda hv hR ht]
  exact master_maximal hd (matrixBernsteinOptimizingLambda_nonneg hv.le hR ht) hg
    (optimized_majorant hd h hr hR hv ht) h.herm h.hermV n

theorem freedman_norm_maximal (hd : 0 < d) (h : Differences μ F X)
    (hr : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R)
    (hR : 0 ≤ R) (hv : 0 < v) (ht : 0 ≤ t) (n : ℕ) :
    μ.real (normEvent hd X (variance μ F X) n t v) ≤ 2*d*bernstein v R t := by
  rw [mul_assoc]
  apply norm_union hd h (freedman_maximal hd h (upper_of_norm hd h hr) hR hv ht n)
  simpa only [variance_neg] using
    freedman_maximal hd h.neg (upper_of_norm hd h.neg (neg_bound hr)) hR hv ht n

theorem freedman_fixed (hd : 0 < d) (h : Differences μ F X)
    (hr : ∀ i, ∀ᵐ ω ∂μ, matrixLargestEigenvalue hd (X i ω) ≤ R)
    (hR : 0 ≤ R) (hv : 0 < v) (ht : 0 ≤ t)
    (hc : ∀ᵐ ω ∂μ, total (variance μ F X) n ω ≤ v • (1 : Mat d)) :
    μ.real {ω | t ≤ matrixLargestEigenvalue hd (total X n ω)} ≤ d * bernstein v R t :=
  (fixed_of_upper hd h.hermV hc).trans (freedman_maximal hd h hr hR hv ht n)

theorem freedman_norm_fixed (hd : 0 < d) (h : Differences μ F X)
    (hr : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R)
    (hR : 0 ≤ R) (hv : 0 < v) (ht : 0 ≤ t)
    (hc : ∀ᵐ ω ∂μ, total (variance μ F X) n ω ≤ v • (1 : Mat d)) :
    μ.real {ω | t ≤ ‖total X n ω‖} ≤ 2*d*bernstein v R t :=
  (fixed_of_norm hd h.hermV hc).trans (freedman_norm_maximal hd h hr hR hv ht n)

/-! ## Matrix Azuma -/

/-- B is a predictable bound on the square, so it can in particular be A². -/
structure SquareBound (μ : Measure Ω) (F : Filtration ℕ m₀) (X B : ℕ → Ω → Mat d) : Prop where
  predictable : ∀ i, StronglyMeasurable[F i] (B i)
  bound : ∀ i, ∀ᵐ ω ∂μ, (X i ω)^2 ≤ B i ω

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] in
lemma SquareBound.neg (a : SquareBound μ F X B) : SquareBound μ F (-X) B :=
  ⟨a.predictable, by simpa using a.bound⟩

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] in
lemma SquareBound.psd (a : SquareBound μ F X B) (h : Differences μ F X) (i : ℕ) :
    ∀ᵐ ω ∂μ, (B i ω).PosSemidef := by
  filter_upwards [a.bound i, h.herm i] with ω hl hs
  exact Matrix.nonneg_iff_posSemidef.mp ((square_psd hs).nonneg.trans hl)

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] in
lemma SquareBound.herm (a : SquareBound μ F X B) (h : Differences μ F X) (i : ℕ) :
    ∀ᵐ ω ∂μ, (B i ω).IsHermitian := (a.psd h i).mono fun _ b => b.isHermitian

lemma SquareBound.variance_le (a : SquareBound μ F X B) (h : Differences μ F X) (i : ℕ) :
    ∀ᵐ ω ∂μ, variance μ F X i ω ≤ B i ω := by
  filter_upwards [condExp_ae_eq_integral_condExpKernel (F.le i) (h.intSq i),
    (h.intSq i).condExpKernel_ae (m := F i), ae_fiber (F.le i) (a.bound i),
    freeze (μ := μ) (F.le i) (a.predictable i)] with ω he hi hb hf
  refine he.le.trans ?_
  have hle := integral_matrix_le_of_ae_le hi (integrable_const (B i ω))
    ((hb.and hf).mono fun _ p => p.1.trans_eq p.2)
  simpa using hle

def gaussian (v t : ℝ) := Real.exp (-(t^2)/(8*v))

/-- Subtracting the observed square makes the conditional exponential
bounded by the exponential of the predictable square. -/
lemma azuma_majorant (h : Differences μ F X) (θ : ℝ) :
    Majorant μ F (adjusted θ (θ^2) X) (scaled (θ^2) (variance μ F X)) := by
  apply quadratic_majorant h (sq_nonneg _)
  exact fun _ => Filter.Eventually.of_forall fun _ x _ => by
    simpa only [mul_pow] using azuma_envelope (θ*x)

/-- Tropp's matrix Azuma exponent, with a predictable budget at the crossing.
The observed and conditional squares each cost at most θ² times the budget. -/
theorem azuma_maximal (hd : 0 < d) (h : Differences μ F X) (a : SquareBound μ F X B)
    (hv : 0 < v) (ht : 0 ≤ t) (n : ℕ) :
    μ.real (upperEvent hd X B n t v) ≤ d * gaussian v t := by
  let θ := t / (4*v)
  have hθ : 0 ≤ θ := by unfold θ; positivity
  let S := fun i ω => (X i ω)^2
  have he : -(t^2)/(8*v) = -(θ*t) + (2*θ^2)*v := by
    unfold θ
    field_simp
    ring
  unfold gaussian
  rw [he]
  apply master_crossing hd (azuma_majorant h θ) hθ (n := n)
  filter_upwards [ae_all_iff.2 a.bound, ae_all_iff.2 (a.variance_le h),
    ae_all_iff.2 (herm_total h.herm), ae_all_iff.2 (herm_total (a.herm h))] with ω hx hw hX hB hω
  obtain ⟨k, hk, htk, hvk⟩ := hω
  refine ⟨k, hk, total X k ω, hX k, htk, ?_⟩
  have hb := (top_le_iff hd (hB k)).mp hvk
  have hs : total S k ω ≤ total B k ω := Finset.sum_le_sum fun i _ => hx i
  have hp : total (variance μ F X) k ω ≤ total B k ω := Finset.sum_le_sum fun i _ => hw i
  have hz : total (adjusted θ (θ^2) X) k ω =
      θ • total X k ω - θ^2 • total S k ω := by
    simp only [total, adjusted, S, Finset.sum_sub_distrib, Finset.smul_sum]
  rw [potential, zero_add, hz, total_scaled, sub_sub]
  apply sub_le_sub_left
  refine (add_le_add (scale_le (sq_nonneg θ) (hs.trans hb))
    (scale_le (sq_nonneg θ) (hp.trans hb))).trans_eq ?_
  rw [smul_smul, ← add_smul, two_mul, add_mul]

theorem azuma_norm_maximal (hd : 0 < d) (h : Differences μ F X) (a : SquareBound μ F X B)
    (hv : 0 < v) (ht : 0 ≤ t) (n : ℕ) :
    μ.real (normEvent hd X B n t v) ≤ 2*d*gaussian v t := by
  rw [mul_assoc]
  exact norm_union hd h (azuma_maximal hd h a hv ht n) (azuma_maximal hd h.neg a.neg hv ht n)

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] in
lemma SquareBound.cap (a : SquareBound μ F X B) (h : Differences μ F X)
    (hc : ∀ᵐ ω ∂μ, ‖total B n ω‖ ≤ v) :
    ∀ᵐ ω ∂μ, total B n ω ≤ v • (1 : Mat d) :=
  ((herm_total (a.herm h) n).and hc).mono fun _ p => cap_of_norm p.1 p.2

theorem azuma_fixed (hd : 0 < d) (h : Differences μ F X) (a : SquareBound μ F X B)
    (hv : 0 < v) (ht : 0 ≤ t) (hc : ∀ᵐ ω ∂μ, ‖total B n ω‖ ≤ v) :
    μ.real {ω | t ≤ matrixLargestEigenvalue hd (total X n ω)} ≤ d * gaussian v t :=
  (fixed_of_upper hd (a.herm h) (a.cap h hc)).trans (azuma_maximal hd h a hv ht n)

theorem azuma_norm_fixed (hd : 0 < d) (h : Differences μ F X) (a : SquareBound μ F X B)
    (hv : 0 < v) (ht : 0 ≤ t) (hc : ∀ᵐ ω ∂μ, ‖total B n ω‖ ≤ v) :
    μ.real {ω | t ≤ ‖total X n ω‖} ≤ 2*d*gaussian v t :=
  (fixed_of_norm hd (a.herm h) (a.cap h hc)).trans (azuma_norm_maximal hd h a hv ht n)

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] in
lemma SquareBound.cap_all (a : SquareBound μ F X B) (h : Differences μ F X)
    (hc : ∀ᵐ ω ∂μ, ‖total B n ω‖ ≤ v) :
    ∀ᵐ ω ∂μ, ∀ k ≤ n, total B k ω ≤ v • (1 : Mat d) := by
  filter_upwards [a.cap h hc, ae_all_iff.2 (a.psd h)] with ω hw hp k hk
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    (fun i _ _ => (hp i).nonneg)).trans hw

/-- A bound at the terminal time controls every earlier partial sum. -/
theorem azuma_uniform (hd : 0 < d) (h : Differences μ F X) (a : SquareBound μ F X B)
    (hv : 0 < v) (ht : 0 ≤ t) (hc : ∀ᵐ ω ∂μ, ‖total B n ω‖ ≤ v) :
    μ.real {ω | ∃ k ≤ n, t ≤ matrixLargestEigenvalue hd (total X k ω)} ≤ d * gaussian v t := by
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (azuma_maximal hd h a hv ht n)
  filter_upwards [a.cap_all h hc, ae_all_iff.2 (herm_total (a.herm h))] with ω hw hh he
  obtain ⟨k,hk,ha⟩ := he
  exact ⟨k,hk,ha,(top_le_iff hd (hh k)).mpr (hw k hk)⟩

theorem azuma_norm_uniform (hd : 0 < d) (h : Differences μ F X) (a : SquareBound μ F X B)
    (hv : 0 < v) (ht : 0 ≤ t) (hc : ∀ᵐ ω ∂μ, ‖total B n ω‖ ≤ v) :
    μ.real {ω | ∃ k ≤ n, t ≤ ‖total X k ω‖} ≤ 2*d*gaussian v t := by
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (azuma_norm_maximal hd h a hv ht n)
  filter_upwards [a.cap_all h hc, ae_all_iff.2 (herm_total (a.herm h))] with ω hw hh he
  obtain ⟨k,hk,ha⟩ := he
  exact ⟨k,hk,ha,(top_le_iff hd (hh k)).mpr (hw k hk)⟩

/-! ## Intrinsic dimension -/

/-- Interpolate the exponential between zero and the specified budget v.
This permits v strictly above the norm of V, even when V is zero. -/
theorem trace_exp_sub_le_budget {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef) (g : ℝ)
    (hv : 0 < v) (hcap : ‖V‖ ≤ v) :
    trace (NormedSpace.exp (g • V)) - d ≤ trace V / v * (Real.exp (g * v) - 1) := by
  rw [trace_exp_smul_eq_spectral hV.isHermitian, trace_eq_spectral hV.isHermitian]
  unfold spectralTrace
  have hcard : (d : ℝ) = ∑ _i : Fin (Fintype.card (Fin d)), (1 : ℝ) := by simp
  rw [hcard, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  set l := hV.isHermitian.eigenvaluesToEuclideanLin i
  have hl0 : 0 ≤ l := eig_nonneg hV i
  have hlv : l ≤ v := (eigenvaluesToEuclideanLin_le_norm hV.isHermitian i).trans hcap
  set θ := l / v
  have hθ0 : 0 ≤ θ := div_nonneg hl0 hv.le
  have hθ1 : θ ≤ 1 := (div_le_one hv).mpr hlv
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (g * v))
    (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
  have e : (1 - θ) • (0 : ℝ) + θ • (g * v) = g * l := by
    simp only [smul_eq_mul, mul_zero, zero_add, θ]; field_simp
  rw [e] at hconv
  simp only [smul_eq_mul, Real.exp_zero, mul_one, id] at hconv ⊢
  linarith

/-- A deterministic upper bound on the predictable quadratic variation
permits the intrinsic factor 4 tr(V)/v in the one-sided bound. -/
theorem intrinsic_freedman (hdim : 0 < d) (h : Differences μ F X)
    (hr : ∀ i, ∀ᵐ ω ∂μ, matrixLargestEigenvalue hdim (X i ω) ≤ R)
    {N : ℕ} {V : Mat d} (hV : V.PosSemidef)
    (hle : ∀ᵐ ω ∂μ, total (variance μ F X) N ω ≤ V)
    (hcap : ‖V‖ ≤ v) (hv : 0 < v) (hR : 0 ≤ R) (ht : Real.sqrt v + R / 3 ≤ t) :
    μ.real {ω | t ≤ matrixLargestEigenvalue hdim (total X N ω)} ≤
      4 * (trace V / v) * bernstein v R t := by
  set l := matrixBernsteinOptimizingLambda v R t
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hl0 : 0 ≤ l := matrixBernsteinOptimizingLambda_nonneg hv.le hR ht0
  set g := matrixBernsteinMgfRate R l
  have hg : 0 ≤ g := matrixBernsteinMgfRate_nonneg
    (matrixBernsteinMgfRate_den_optimizingLambda_pos hv hR ht0).le
  have hm := optimized_majorant hdim h hr hR hv ht0
  have hc : ∀ᵐ ω ∂μ, total (scaled g (variance μ F X)) N ω ≤ g • V := by
    filter_upwards [hle] with ω hw
    rw [total_scaled]
    exact scale_le hg hw
  have htrace := master_fixed hm (hV.isHermitian.smul (self g)) hc
  simp only [total_scaled, trExp] at htrace
  obtain ⟨htrace_int, hmgf⟩ := htrace
  have h_mean_zero (i : ℕ) : ∫ ω, X i ω ∂μ = 0 := by
    rw [← integral_condExp (F.le i), integral_congr_ae (h.centered i)]
    simp
  have hd : 0 < v + R * t / 3 := by positivity
  have hlt : l * t = t ^ 2 / (v + R * t / 3) := by
    simp only [l, matrixBernsteinOptimizingLambda]; ring
  have hlt1 : 1 ≤ l * t := by
    rw [hlt, le_div_iff₀ hd, one_mul]
    have hsv := Real.sq_sqrt hv.le
    have h1 : Real.sqrt v ≤ t := le_trans (by linarith [div_nonneg hR (by norm_num : (0:ℝ) ≤ 3)]) ht
    nlinarith [Real.sqrt_nonneg v]
  set f : Ω → ℝ := fun ω => trace (NormedSpace.exp (l • total X N ω)) -
    l * trace (total X N ω) - d
  have hS := herm_total h.herm N
  have hl_self : IsSelfAdjoint l := by rw [isSelfAdjoint_iff]; simp
  have hf0 : 0 ≤ᵐ[μ] f := hS.mono fun ω h => by
    show (0 : ℝ) ≤ f ω
    have := trace_psi_nonneg (h.smul hl_self)
    simpa only [f, trace_smul, smul_eq_mul] using this
  have hSint : Integrable (fun ω => total X N ω) μ := by
    exact integrable_finsetSum (Finset.range N) fun i _ => h.intX i
  have htrS_int : Integrable (fun ω => trace (total X N ω)) μ := by
    exact trace_integrable hSint
  have hfint : Integrable f μ := (htrace_int.sub (htrS_int.const_mul l)).sub (integrable_const _)
  have htrS0 : ∫ ω, trace (total X N ω) ∂μ = 0 := by
    have h1 := (Matrix.traceRightMulContinuousLinearMap (1 : Matrix (Fin d) (Fin d) ℝ)).integral_comp_comm hSint
    simp only [Matrix.traceRightMulContinuousLinearMap_apply, Matrix.mul_one] at h1
    rw [h1]
    unfold total
    rw [integral_finsetSum _ fun i _ => h.intX i]
    simp [h_mean_zero]
  have hfI : ∫ ω, f ω ∂μ ≤ trace (NormedSpace.exp (g • V)) - d := by
    simp only [f]
    rw [integral_sub (f := fun ω => trace (NormedSpace.exp (l • total X N ω)) -
        l * trace (total X N ω)) (g := fun _ => (d : ℝ))
        (htrace_int.sub (htrS_int.const_mul l)) (integrable_const _),
      integral_sub (f := fun ω => trace (NormedSpace.exp (l • total X N ω)))
        (g := fun ω => l * trace (total X N ω)) htrace_int (htrS_int.const_mul l),
      integral_const_mul, htrS0, integral_const]
    simp only [mul_zero, sub_zero, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact sub_le_sub_right hmgf _
  have hψ0 : 0 < Real.exp (l * t) - l * t - 1 := by
    have := exp_le_four_psi hlt1; linarith [Real.exp_pos (l * t)]
  have hE : ∀ᵐ ω ∂μ, ω ∈ {ω | t ≤ matrixLargestEigenvalue hdim (total X N ω)} →
      Real.exp (l * t) - l * t - 1 ≤ f ω := hS.mono fun ω h hω => by
    have hB := h.smul hl_self
    have hle : l * t ≤ matrixLargestEigenvalue hdim (l • total X N ω) :=
      (mul_le_mul_of_nonneg_left hω hl0).trans (mul_largestEigenvalue_le_largestEigenvalue_smul hdim h l)
    have := psi_le_trace hdim hB (mul_nonneg hl0 ht0) hle
    simpa only [f, trace_smul, smul_eq_mul] using this
  have hmk := mul_meas_ge_le_integral_of_nonneg hf0 hfint (Real.exp (l * t) - l * t - 1)
  have hsub : (μ ({ω | t ≤ matrixLargestEigenvalue hdim (total X N ω)})).toReal ≤
      μ.real {ω | Real.exp (l * t) - l * t - 1 ≤ f ω} := by
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hE.mono fun ω h hω => h hω))
  have hint := trace_exp_sub_le_budget hV g hv hcap
  have hgv : g * v - l * t = -(t ^ 2 / 2) / (v + R * t / 3) := by
    have := matrixBernstein_chernoffExponent_optimizingLambda (σ_sq := v) hv hR ht0
    linarith
  have hfour := exp_le_four_psi hlt1
  have hdim0 : 0 ≤ trace V / v := div_nonneg (by
    rw [trace_eq_spectral hV.isHermitian]; unfold spectralTrace
    exact Finset.sum_nonneg fun i _ => eig_nonneg hV i) hv.le
  calc (μ ({ω | t ≤ matrixLargestEigenvalue hdim (total X N ω)})).toReal
      ≤ μ.real {ω | Real.exp (l * t) - l * t - 1 ≤ f ω} := hsub
    _ ≤ (trace V / v * (Real.exp (g * v) - 1)) / (Real.exp (l * t) - l * t - 1) := by
        rw [le_div_iff₀ hψ0, mul_comm]
        exact hmk.trans (hfI.trans hint)
    _ ≤ (trace V / v * Real.exp (g * v)) / (Real.exp (l * t) / 4) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hdim0)
          (by positivity) (by linarith)
    _ = 4 * (trace V / v) * Real.exp (g * v - l * t) := by
        rw [Real.exp_sub]; field_simp
    _ = _ := by rw [hgv]; rfl

/-- Two-sided intrinsic bound in the Euclidean operator norm. -/
theorem intrinsic_freedman_norm (hd : 0 < d) (h : Differences μ F X)
    (hr : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R)
    {V : Mat d} (hV : V.PosSemidef) (hle : ∀ᵐ ω ∂μ, total (variance μ F X) n ω ≤ V)
    (hcap : ‖V‖ ≤ v) (hv : 0 < v) (hR : 0 ≤ R) (ht : Real.sqrt v + R / 3 ≤ t) :
    μ.real {ω | t ≤ ‖total X n ω‖} ≤ 8 * (trace V / v) * bernstein v R t := by
  have hu := intrinsic_freedman hd h (upper_of_norm hd h hr) hV hle hcap hv hR ht
  have hl := intrinsic_freedman hd h.neg (upper_of_norm hd h.neg (neg_bound hr)) (N := n)
    hV (by simpa only [variance_neg] using hle) hcap hv hR ht
  refine (probability_real_le_of_ae_subset_union ?_ hu hl).trans_eq (by ring)
  filter_upwards [herm_total h.herm n] with ω hw hω
  simpa only [Set.mem_union, Set.mem_ofPred_eq, total_neg] using
    matrix_norm_ge_imp_largestEigenvalue_or_neg hd hw (t := t) hω

/-! ## Rectangular matrices

The block identities use the same real Jordan–Wielandt construction as
the rectangular Bernstein inequality. Symmetry of the dilation spectrum
allows us to use just one upper tail.
-/

namespace JordanWielandt

variable {m n : ℕ}

section Blocks

variable {a b c d e f : ℕ}

/-- Four real blocks in the order of the two finite sums. -/
def blocks (A : Matrix (Fin a) (Fin c) ℝ) (B : Matrix (Fin a) (Fin d) ℝ)
    (C : Matrix (Fin b) (Fin c) ℝ) (D : Matrix (Fin b) (Fin d) ℝ) :
    Matrix (Fin (a + b)) (Fin (c + d)) ℝ :=
  (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

variable (A : Matrix (Fin a) (Fin c) ℝ) (B : Matrix (Fin a) (Fin d) ℝ)
  (C : Matrix (Fin b) (Fin c) ℝ) (D : Matrix (Fin b) (Fin d) ℝ)

theorem blocks_mul (E : Matrix (Fin c) (Fin e) ℝ) (F : Matrix (Fin c) (Fin f) ℝ)
    (G : Matrix (Fin d) (Fin e) ℝ) (H : Matrix (Fin d) (Fin f) ℝ) :
    blocks A B C D * blocks E F G H =
      blocks (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  unfold blocks
  rw [submatrix_mul_equiv, fromBlocks_multiply]

theorem blocks_transpose : (blocks A B C D)ᵀ = blocks Aᵀ Cᵀ Bᵀ Dᵀ := by
  simp only [blocks, transpose_submatrix, fromBlocks_transpose]

theorem blocks_add (E : Matrix (Fin a) (Fin c) ℝ) (F : Matrix (Fin a) (Fin d) ℝ)
    (G : Matrix (Fin b) (Fin c) ℝ) (H : Matrix (Fin b) (Fin d) ℝ) :
    blocks A B C D + blocks E F G H = blocks (A + E) (B + F) (C + G) (D + H) := by
  unfold blocks
  rw [← fromBlocks_add]
  rfl

theorem blocks_smul (r : ℝ) :
    r • blocks A B C D = blocks (r • A) (r • B) (r • C) (r • D) := by
  unfold blocks
  rw [← fromBlocks_smul]
  rfl

def joinVec (x : Fin a → ℝ) (y : Fin b → ℝ) : Fin (a+b) → ℝ :=
  Sum.elim x y ∘ finSumFinEquiv.symm

theorem join_surj (z : Fin (a+b) → ℝ) :
    ∃ x y, z = joinVec (a := a) (b := b) x y := by
  refine ⟨fun i => z (finSumFinEquiv (.inl i)), fun i => z (finSumFinEquiv (.inr i)), ?_⟩
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [joinVec]

theorem blocks_apply (x : Fin c → ℝ) (y : Fin d → ℝ) :
    blocks A B C D *ᵥ joinVec x y =
      joinVec (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  unfold blocks joinVec
  rw [submatrix_mulVec_equiv, fromBlocks_mulVec]
  simp [Function.comp_def]

def size₂ {𝕜 : Type} [RCLike 𝕜] (x : Fin n → 𝕜) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 (Fin n))‖

theorem size_sq {𝕜 : Type} [RCLike 𝕜] (x : Fin n → 𝕜) :
    size₂ x ^ 2 = ∑ i, ‖x i‖ ^ 2 := EuclideanSpace.norm_sq_eq _

theorem size_nn {𝕜 : Type} [RCLike 𝕜] (x : Fin n → 𝕜) :
    0 ≤ size₂ x := norm_nonneg _

theorem size_join (x : Fin a → ℝ) (y : Fin b → ℝ) :
    size₂ (joinVec x y) ^ 2 = size₂ x ^ 2 + size₂ y ^ 2 := by
  simp only [size_sq, joinVec, Function.comp_apply]
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)), Fintype.sum_sum_type]
  simp

theorem size_mv {𝕜 : Type} [RCLike 𝕜] (M : Matrix (Fin m) (Fin n) 𝕜)
    (x : Fin n → 𝕜) : size₂ (M *ᵥ x) ≤ ‖M‖ * size₂ x :=
  M.l2_opNorm_mulVec (WithLp.toLp 2 x)

theorem op_le {𝕜 : Type} [RCLike 𝕜] (M : Matrix (Fin m) (Fin n) 𝕜)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, size₂ (M *ᵥ x) ≤ r * size₂ x) : ‖M‖ ≤ r := by
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hr fun x => h x.ofLp

theorem size_join_zero (x : Fin a → ℝ) :
    size₂ (joinVec x (0 : Fin b → ℝ)) = size₂ x := by
  apply (sq_eq_sq₀ (size_nn _) (size_nn _)).mp
  rw [size_join]
  simp [size₂]

theorem size_zero_join (y : Fin b → ℝ) :
    size₂ (joinVec (0 : Fin a → ℝ) y) = size₂ y := by
  apply (sq_eq_sq₀ (size_nn _) (size_nn _)).mp
  rw [size_join]
  simp [size₂]

theorem norm_blocks_diag : ‖blocks A 0 0 D‖ = max ‖A‖ ‖D‖ := by
  apply le_antisymm
  · apply op_le _ (le_max_of_le_left (norm_nonneg _))
    intro z
    obtain ⟨x,y,rfl⟩ := join_surj (a := c) (b := d) z
    rw [blocks_apply, zero_mulVec, zero_mulVec, zero_add, add_zero]
    apply (sq_le_sq₀ (size_nn _) (mul_nonneg (le_max_of_le_left (norm_nonneg _)) (size_nn _))).mp
    rw [size_join, mul_pow, size_join, mul_add, ← mul_pow, ← mul_pow]
    exact add_le_add
      (pow_le_pow_left₀ (size_nn _) ((size_mv A x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (size_nn _))) _)
      (pow_le_pow_left₀ (size_nn _) ((size_mv D y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (size_nn _))) _)
  · apply max_le
    · apply op_le _ (norm_nonneg _)
      intro x
      simpa only [blocks_apply, zero_mulVec, mulVec_zero, zero_add, add_zero, size_join_zero]
        using size_mv (blocks A 0 0 D) (joinVec x 0)
    · apply op_le _ (norm_nonneg _)
      intro y
      simpa only [blocks_apply, zero_mulVec, mulVec_zero, zero_add, add_zero, size_zero_join]
        using size_mv (blocks A 0 0 D) (joinVec 0 y)

end Blocks

section Dilation

/-- The block diagonal matrix with blocks U and V. -/
def diagBlocks : (Matrix (Fin m) (Fin m) ℝ × Matrix (Fin n) (Fin n) ℝ) →L[ℝ]
    Matrix (Fin (m+n)) (Fin (m+n)) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P => blocks P.1 0 0 P.2
      map_add' := by intros; simp [blocks_add]
      map_smul' := by intros; simp [blocks_smul] }

theorem diagBlocks_apply (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    diagBlocks (U, V) = blocks U 0 0 V := rfl

theorem diagBlocks_psd {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) : (diagBlocks (U,V)).PosSemidef := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hU.nonneg
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hV.nonneg
  simpa [diagBlocks_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    blocks_transpose, blocks_mul] using posSemidef_conjTranspose_mul_self (blocks A 0 0 B)

theorem diagBlocks_mono {U U' : Matrix (Fin m) (Fin m) ℝ} {V V' : Matrix (Fin n) (Fin n) ℝ}
    (hu : U ≤ U') (hv : V ≤ V') : diagBlocks (U,V) ≤ diagBlocks (U',V') := by
  rw [Matrix.le_iff, ← map_sub]
  exact diagBlocks_psd (Matrix.le_iff.mp hu) (Matrix.le_iff.mp hv)

/-- The real-linear Jordan–Wielandt symmetric dilation. -/
def dilation : Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin (m+n)) (Fin (m+n)) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => blocks 0 A Aᵀ 0
      map_add' := by intros; simp [blocks_add]
      map_smul' := by intros; simp [blocks_smul] }

variable (A : Matrix (Fin m) (Fin n) ℝ)

theorem dilation_apply : dilation A = blocks 0 A Aᵀ 0 := rfl

theorem dilation_hermitian : (dilation A).IsHermitian := by
  simp [IsHermitian, dilation_apply, conjTranspose_eq_transpose_of_trivial, blocks_transpose]

theorem dilation_sq : dilation A * dilation A = diagBlocks (A * Aᵀ, Aᵀ * A) := by
  simp [dilation_apply, diagBlocks_apply, blocks_mul]

@[simp] theorem norm_dilation : ‖dilation A‖ = ‖A‖ := by
  have h := l2_opNorm_conjTranspose_mul_self (dilation A)
  rw [(dilation_hermitian A).eq, dilation_sq, diagBlocks_apply, norm_blocks_diag] at h
  have hA := l2_opNorm_conjTranspose_mul_self A
  have ht := l2_opNorm_conjTranspose_mul_self Aᴴ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at ht
  rw [conjTranspose_eq_transpose_of_trivial] at ht hA
  rw [ht, hA, max_self] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [sq] using h.symm)

/-- Changing the sign on one summand conjugates the dilation to its negative. -/
theorem charpoly_neg_dilation : (-dilation A).charpoly = (dilation A).charpoly := by
  let J := blocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (-1 : Matrix (Fin n) (Fin n) ℝ)
  have h₁ : J * (dilation A * J) = -dilation A := by
    rw [← map_neg]
    simp [J, dilation_apply, blocks_mul]
  have h₂ : dilation A * J * J = dilation A := by
    simp [J, dilation_apply, blocks_mul]
  simpa only [h₁, h₂] using charpoly_mul_comm J (dilation A * J)

theorem norm_le_top_dilation (h : 0 < m+n) :
    ‖A‖ ≤ matrixLargestEigenvalue h (dilation A) := by
  have hD := dilation_hermitian A
  have he := (hD.neg.eigenvalues_eq_eigenvalues_iff hD).mpr (charpoly_neg_dilation A)
  have htop : matrixLargestEigenvalue h (-dilation A) = matrixLargestEigenvalue h (dilation A) := by
    rw [matrixLargestEigenvalue_of_isHermitian h hD.neg, matrixLargestEigenvalue_of_isHermitian h hD]
    let i : Fin (Fintype.card (Fin (m+n))) := ⟨0, by simpa using h⟩
    have he' := congrFun he (Fintype.equivOfCardEq (Fintype.card_fin _) i)
    simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply] at he'
    exact he'
  simpa only [htop, max_self, norm_dilation] using matrix_norm_le_max_largestEigenvalue_neg h hD

end Dilation


end JordanWielandt

open JordanWielandt

variable {p q : ℕ}

abbrev Rect (p q : ℕ) := Matrix (Fin p) (Fin q) ℝ

def rowGram (U : ℕ → Ω → Rect p q) := fun i ω => U i ω * (U i ω)ᵀ
def colGram (U : ℕ → Ω → Rect p q) := fun i ω => (U i ω)ᵀ * U i ω
def dilate (U : ℕ → Ω → Rect p q) := fun i ω => dilation (U i ω)
def diagonal (P : ℕ → Ω → Mat p) (Q : ℕ → Ω → Mat q) :=
  fun i ω => diagBlocks (P i ω, Q i ω)

def rowVariance (μ : Measure Ω) (F : Filtration ℕ m₀) (U : ℕ → Ω → Rect p q) :=
  fun i => μ[rowGram U i | F i]

def colVariance (μ : Measure Ω) (F : Filtration ℕ m₀) (U : ℕ → Ω → Rect p q) :=
  fun i => μ[colGram U i | F i]

variable {U : ℕ → Ω → Rect p q} {P : ℕ → Ω → Mat p} {Q : ℕ → Ω → Mat q}

omit m₀ [StandardBorelSpace Ω] in
lemma total_dilate (U : ℕ → Ω → Rect p q) (k : ℕ) (ω : Ω) :
    total (dilate U) k ω = dilation (total U k ω) := by simp [total, dilate, map_sum]

omit m₀ [StandardBorelSpace Ω] in
lemma total_diagonal (P : ℕ → Ω → Mat p) (Q : ℕ → Ω → Mat q) (k : ℕ) (ω : Ω) :
    total (diagonal P Q) k ω = diagBlocks (total P k ω, total Q k ω) := by
  unfold total diagonal
  rw [prod_mk_sum, map_sum]

omit m₀ [StandardBorelSpace Ω] in
lemma norm_total_diagonal (P : ℕ → Ω → Mat p) (Q : ℕ → Ω → Mat q) (k : ℕ) (ω : Ω) :
    ‖total (diagonal P Q) k ω‖ = max ‖total P k ω‖ ‖total Q k ω‖ := by
  rw [total_diagonal, diagBlocks_apply, norm_blocks_diag]

/-- The two Gram matrices specify the row and column second moments. -/
structure RectDifferences (μ : Measure Ω) (F : Filtration ℕ m₀) (U : ℕ → Ω → Rect p q) : Prop where
  adapted : ∀ i, StronglyMeasurable[F (i+1)] (U i)
  intX : ∀ i, Integrable (U i) μ
  intRow : ∀ i, Integrable (rowGram U i) μ
  intCol : ∀ i, Integrable (colGram U i) μ
  centered : ∀ i, μ[U i | F i] =ᵐ[μ] 0

omit [StandardBorelSpace Ω] in
lemma RectDifferences.of_bound (hm : ∀ i, StronglyMeasurable[F (i+1)] (U i))
    (hz : ∀ i, μ[U i | F i] =ᵐ[μ] 0) (hr : ∀ i, ∀ᵐ ω ∂μ, ‖U i ω‖ ≤ R) :
    RectDifferences μ F U := by
  have ha (i : ℕ) := ((hm i).mono (F.le _)).aestronglyMeasurable (μ := μ)
  have hc : Continuous (fun A : Rect p q => A) := continuous_id
  refine ⟨hm, fun i => Integrable.of_bound (ha i) R (hr i), ?_, ?_, hz⟩
  · intro i
    refine Integrable.of_bound ((hc.matrix_mul hc.matrix_transpose).comp_aestronglyMeasurable
      (ha i)) (R * R) ?_
    filter_upwards [hr i] with ω hω
    unfold rowGram
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (l2_opNorm_mul _ _).trans (by
      rw [l2_opNorm_conjTranspose]; exact mul_self_le_mul_self (norm_nonneg _) hω)
  · intro i
    refine Integrable.of_bound ((hc.matrix_transpose.matrix_mul hc).comp_aestronglyMeasurable
      (ha i)) (R * R) ?_
    filter_upwards [hr i] with ω hω
    unfold colGram
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose_mul_self]
    exact mul_self_le_mul_self (norm_nonneg _) hω

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] in
lemma RectDifferences.differences (h : RectDifferences μ F U) : Differences μ F (dilate U) := by
  refine ⟨fun i => dilation.continuous.comp_stronglyMeasurable (h.adapted i),
    fun i => Filter.Eventually.of_forall fun ω => dilation_hermitian (U i ω),
    fun i => dilation.integrable_comp (h.intX i), ?_, ?_⟩
  · intro i
    simp only [dilate, pow_two, dilation_sq]
    exact diagBlocks.integrable_comp ((h.intRow i).prodMk (h.intCol i))
  · intro i
    filter_upwards [dilation.comp_condExp_comm (m := F i) (h.intX i), h.centered i] with ω he hz
    rw [Function.comp_apply, hz, Pi.zero_apply, map_zero] at he
    exact he.symm

lemma RectDifferences.variance_eq (h : RectDifferences μ F U) (i : ℕ) :
    variance μ F (dilate U) i =ᵐ[μ] diagonal (rowVariance μ F U) (colVariance μ F U) i := by
  filter_upwards [condExp_ae_eq_integral_condExpKernel (F.le i) (h.differences.intSq i),
    condExp_ae_eq_integral_condExpKernel (F.le i) (h.intRow i),
    condExp_ae_eq_integral_condExpKernel (F.le i) (h.intCol i),
    (h.intRow i).condExpKernel_ae (m := F i), (h.intCol i).condExpKernel_ae (m := F i)]
    with ω he hr hc ir ic
  unfold variance diagonal rowVariance colVariance
  rw [he, hr, hc]
  simp only [dilate, pow_two, dilation_sq]
  change (∫ y, diagBlocks (rowGram U i y, colGram U i y) ∂condExpKernel μ (F i) ω) = _
  rw [diagBlocks.integral_comp_comm (ir.prodMk ic), integral_pair ir ic]

def rectEvent (U : ℕ → Ω → Rect p q) (P : ℕ → Ω → Mat p) (Q : ℕ → Ω → Mat q)
    (n : ℕ) (t v : ℝ) :=
  {ω | ∃ k ≤ n, t ≤ ‖total U k ω‖ ∧ max ‖total P k ω‖ ‖total Q k ω‖ ≤ v}

omit [StandardBorelSpace Ω] in
lemma rect_reduction (hd : 0 < p+q) {D : ℕ → Ω → Mat (p+q)}
    (he : ∀ i, D i =ᵐ[μ] diagonal P Q i) (hh : ∀ i, ∀ᵐ ω ∂μ, (D i ω).IsHermitian) :
    μ.real (rectEvent U P Q n t v) ≤ μ.real (upperEvent hd (dilate U) D n t v) := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_all_iff.2 he, ae_all_iff.2 (herm_total hh)] with ω hw hs hω
  obtain ⟨k, hk, ha, hb⟩ := hω
  refine ⟨k, hk, ?_, (top_le_norm hd (hs k)).trans ?_⟩
  · rw [total_dilate]
    exact ha.trans (norm_le_top_dilation _ hd)
  · have heq : total D k ω = total (diagonal P Q) k ω :=
      Finset.sum_congr rfl fun i _ => hw i
    rwa [heq, norm_total_diagonal]

/-- Tropp (2011), Corollary 1.3, with both predictable Gram sums. -/
theorem rectangular_freedman (hd : 0 < p+q)
    (hm : ∀ i, StronglyMeasurable[F (i+1)] (U i))
    (hz : ∀ i, μ[U i | F i] =ᵐ[μ] 0) (hr : ∀ i, ∀ᵐ ω ∂μ, ‖U i ω‖ ≤ R)
    (hR : 0 ≤ R) (hv : 0 < v) (ht : 0 ≤ t) (n : ℕ) :
    μ.real (rectEvent U (rowVariance μ F U) (colVariance μ F U) n t v) ≤
      ((p : ℝ) + q) * bernstein v R t := by
  have h := RectDifferences.of_bound hm hz hr
  have hb : ∀ i, ∀ᵐ ω ∂μ, ‖dilate U i ω‖ ≤ R := by simpa only [dilate, norm_dilation] using hr
  rw [← Nat.cast_add]
  exact (rect_reduction hd h.variance_eq h.differences.hermV).trans
    (freedman_maximal hd h.differences (upper_of_norm hd h.differences hb) hR hv ht n)

theorem rectangular_freedman_fixed (hd : 0 < p+q)
    (hm : ∀ i, StronglyMeasurable[F (i+1)] (U i))
    (hz : ∀ i, μ[U i | F i] =ᵐ[μ] 0) (hr : ∀ i, ∀ᵐ ω ∂μ, ‖U i ω‖ ≤ R)
    (hR : 0 ≤ R) (hv : 0 < v) (ht : 0 ≤ t)
    (hb : ∀ᵐ ω ∂μ, max ‖total (rowVariance μ F U) n ω‖ ‖total (colVariance μ F U) n ω‖ ≤ v) :
    μ.real {ω | t ≤ ‖total U n ω‖} ≤ ((p : ℝ) + q) * bernstein v R t := by
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (rectangular_freedman hd hm hz hr hR hv ht n)
  filter_upwards [hb] with ω hw hω
  exact ⟨n, le_rfl, hω, hw⟩

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] in
lemma rect_square_bound (hp : ∀ i, StronglyMeasurable[F i] (P i))
    (hq : ∀ i, StronglyMeasurable[F i] (Q i))
    (hr : ∀ i, ∀ᵐ ω ∂μ, rowGram U i ω ≤ P i ω) (hc : ∀ i, ∀ᵐ ω ∂μ, colGram U i ω ≤ Q i ω) :
    SquareBound μ F (dilate U) (diagonal P Q) := by
  refine ⟨fun i => diagBlocks.continuous.comp_stronglyMeasurable ((hp i).prodMk (hq i)), ?_⟩
  intro i
  filter_upwards [hr i, hc i] with ω a b
  rw [dilate, pow_two, dilation_sq]
  exact diagBlocks_mono a b

theorem rectangular_azuma (hd : 0 < p+q) (h : RectDifferences μ F U)
    (hp : ∀ i, StronglyMeasurable[F i] (P i)) (hq : ∀ i, StronglyMeasurable[F i] (Q i))
    (hr : ∀ i, ∀ᵐ ω ∂μ, rowGram U i ω ≤ P i ω) (hc : ∀ i, ∀ᵐ ω ∂μ, colGram U i ω ≤ Q i ω)
    (hv : 0 < v) (ht : 0 ≤ t) (n : ℕ) :
    μ.real (rectEvent U P Q n t v) ≤ ((p : ℝ) + q) * gaussian v t := by
  have a := rect_square_bound hp hq hr hc
  rw [← Nat.cast_add]
  exact (rect_reduction hd (fun _ => Filter.EventuallyEq.rfl) (a.herm h.differences)).trans
    (azuma_maximal hd h.differences a hv ht n)

theorem rectangular_azuma_uniform (hd : 0 < p+q) (h : RectDifferences μ F U)
    (hp : ∀ i, StronglyMeasurable[F i] (P i)) (hq : ∀ i, StronglyMeasurable[F i] (Q i))
    (hr : ∀ i, ∀ᵐ ω ∂μ, rowGram U i ω ≤ P i ω) (hc : ∀ i, ∀ᵐ ω ∂μ, colGram U i ω ≤ Q i ω)
    (hv : 0 < v) (ht : 0 ≤ t)
    (hb : ∀ᵐ ω ∂μ, max ‖total P n ω‖ ‖total Q n ω‖ ≤ v) :
    μ.real {ω | ∃ k ≤ n, t ≤ ‖total U k ω‖} ≤ ((p : ℝ) + q) * gaussian v t := by
  have a := rect_square_bound hp hq hr hc
  rw [← Nat.cast_add]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    (azuma_uniform hd h.differences a hv ht (n := n) (by simpa only [norm_total_diagonal] using hb))
  rintro ω ⟨k, hk, hω⟩
  exact ⟨k, hk, by rw [total_dilate]; exact hω.trans (norm_le_top_dilation _ hd)⟩

theorem rectangular_azuma_fixed (hd : 0 < p+q) (h : RectDifferences μ F U)
    (hp : ∀ i, StronglyMeasurable[F i] (P i)) (hq : ∀ i, StronglyMeasurable[F i] (Q i))
    (hr : ∀ i, ∀ᵐ ω ∂μ, rowGram U i ω ≤ P i ω) (hc : ∀ i, ∀ᵐ ω ∂μ, colGram U i ω ≤ Q i ω)
    (hv : 0 < v) (ht : 0 ≤ t)
    (hb : ∀ᵐ ω ∂μ, max ‖total P n ω‖ ‖total Q n ω‖ ≤ v) :
    μ.real {ω | t ≤ ‖total U n ω‖} ≤ ((p : ℝ) + q) * gaussian v t := by
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    (rectangular_azuma_uniform hd h hp hq hr hc hv ht hb)
  exact fun _ hw => ⟨n, le_rfl, hw⟩

end MatrixFreedman
