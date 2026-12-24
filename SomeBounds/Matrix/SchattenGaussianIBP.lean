import SomeBounds.Vendor.FoML.ToMathlib.GaussianIntegrationByParts

/-!
# Noncommutative Khintchine / Schatten-$2p$ Trace Moment Inequality via Gaussian IBP

This file formalizes the Schatten-$2p$ trace moment inequality for Gaussian matrix series
(Lust-Piquard / Mackey–Jordan–Chen–Farrell–Tropp / Bandeira–Boedihardjo–van Handel)
on real symmetric matrices `Matrix (Fin d) (Fin d) ℝ` using Gaussian integration by parts
(`FoML.ToMathlib.integral_mul_gaussianReal_eq_integral_deriv`) and orthogonal spectral
diagonalization (`Matrix.IsHermitian.eigenvectorBasis`).

## Main Results

1. `trace_pow_two_mul_gaussianIBP`: For symmetric $A_1, \dots, A_n \in M_d(\mathbb{R})$,
   $Y(g) = \sum_{k=1}^n g_k A_k$ with $g \sim \mathcal{N}(0, I_n)$, and $p \ge 1$,
   $$\mathbb{E}[\mathrm{Tr}(Y^{2p})] = \sum_{k=1}^n \sum_{j=0}^{2p-2}
     \mathbb{E}[\mathrm{Tr}(A_k Y^j A_k Y^{2p-2-j})].$$
2. `sum_trace_mul_pow_le`: Spectral trace inequality for symmetric $Y, A_1, \dots, A_n$
   with $\sum_k A_k^2 \preceq \sigma^2 I_d$ and $0 \le j \le 2p - 2$,
   $$\sum_{k=1}^n \mathrm{Tr}(A_k Y^j A_k Y^{2p-2-j}) \le \sigma^2 \mathrm{Tr}(Y^{2p-2}).$$
3. `trace_pow_two_mul_le_rec`, `trace_pow_two_mul_le`, `trace_pow_two_mul_rpow_le`:
   $$\mathbb{E}[\mathrm{Tr}(Y^{2p})] \le (2p - 1)\sigma^2 \mathbb{E}[\mathrm{Tr}(Y^{2p-2})]
     \implies \mathbb{E}[\mathrm{Tr}(Y^{2p})] \le (2p - 1)!!\,\sigma^{2p}\,d$$
   and $(\mathbb{E}[\mathrm{Tr}(Y^{2p})])^{1/(2p)} \le \sqrt{2p - 1}\,\sigma\,d^{1/(2p)}$.
4. `rect_trace_pow_le`: Rectangular / non-symmetric dilation corollary via Hermitian
   dilation $\begin{pmatrix} 0 & B_k \\ B_k^\top & 0 \end{pmatrix}$:
   $$\mathbb{E}[\mathrm{Tr}((Z^\top Z)^p)] \le \frac{1}{2}(2p - 1)!!\,\sigma_{\mathrm{rect}}^{2p}\,(d_1 + d_2).$$
5. `expected_symOpNorm_le`: Expected spectral/operator-norm bound for $d \ge 1$:
   $$\mathbb{E}[\|Y\|_{\mathrm{op}}] \le 3\sqrt{\log(2d)}\,\sigma.$$
-/

open MeasureTheory ProbabilityTheory Real Matrix Finset
open scoped BigOperators Matrix

noncomputable section

namespace SchattenGaussianIBP

section Setup

/-- Gaussian matrix series $Y(g) = \sum_{k : \mathrm{Fin}\, n} g_k A_k$. -/
def gaussMatrixSeries {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin n → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k : Fin n, g k • A k

/-- Matrix variance proxy $V = \sum_{k : \mathrm{Fin}\, n} A_k^2$. -/
def matrixVar {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ k : Fin n, A k * A k

/-- Quadratic-form upper bound $V \preceq s I_d$:
for all $v \in \mathbb{R}^d$, $v^\top V v \le s \|v\|_2^2$. -/
def MatrixLeScalar {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) : Prop :=
  ∀ v : Fin d → ℝ, dotProduct v (V.mulVec v) ≤ s * dotProduct v v

/-- If every $A_k$ is symmetric (`IsHermitian`), then `gaussMatrixSeries A g` is symmetric. -/
lemma isHermitian_gaussMatrixSeries {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ k, (A k).IsHermitian) (g : Fin n → ℝ) :
    (gaussMatrixSeries A g).IsHermitian := by
  unfold gaussMatrixSeries Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_smul, star_trivial, (hA k).eq]

end Setup

section IntegrabilityAndDeriv

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_sum_finset μ s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Every power $|t|^m$ is integrable under `gaussianReal 0 1`. -/
private lemma integrable_abs_pow_gaussianReal (m : ℕ) :
    Integrable (fun t : ℝ => |t| ^ m) (gaussianReal 0 1) := by
  have hmem : MemLp (id : ℝ → ℝ) m (gaussianReal 0 1) :=
    ProbabilityTheory.memLp_id_gaussianReal m
  by_cases hm : m = 0
  · subst hm; simp
  · have h := hmem.integrable_norm_pow (by positivity)
    simpa only [id_eq, Real.norm_eq_abs] using h

/-- For every $m \in \mathbb{N}$, `g ↦ ‖g‖ ^ m` is integrable under `stdGaussianPi n`. -/
private lemma integrable_norm_pow_stdGaussianPi (n m : ℕ) :
    Integrable (fun g : Fin n → ℝ => ‖g‖ ^ m) (FoML.ToMathlib.stdGaussianPi n) := by
  have hmeas : Measurable (fun g : Fin n → ℝ => ‖g‖ ^ m) :=
    continuous_norm.measurable.pow_const m
  have hsum_int : Integrable (fun g : Fin n → ℝ => (1 : ℝ) + ∑ k : Fin n, |g k| ^ m)
      (FoML.ToMathlib.stdGaussianPi n) := by
    refine (integrable_const (1 : ℝ)).add ?_
    refine integrable_sum_finset (FoML.ToMathlib.stdGaussianPi n) Finset.univ (fun k g => |g k| ^ m) fun k _ => ?_
    have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) k
    have h1 := integrable_abs_pow_gaussianReal m
    exact ((memLp_one_iff_integrable.mpr h1).comp_measurePreserving hmp).integrable le_rfl
  refine hsum_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg g) m)]
  by_cases hn : n = 0
  · subst hn
    have hg0 : ‖g‖ = 0 := by simp [Pi.norm_def]
    rw [hg0]
    cases m with
    | zero => simp
    | succ m => simp
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n => ‖g i‖₊)
    have hnorm : ‖g‖ = |g k| := by
      rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hk]
      simp [Real.norm_eq_abs]
    rw [hnorm]
    have hle : |g k| ^ m ≤ ∑ i : Fin n, |g i| ^ m :=
      Finset.single_le_sum (fun i _ => pow_nonneg (abs_nonneg (g i)) m) (Finset.mem_univ k)
    linarith

/-- Any continuous function on `Fin n → ℝ` with polynomial growth `|F g| ≤ C * (1 + ‖g‖ ^ m)`
is integrable under `stdGaussianPi n`. -/
private lemma integrable_of_poly_bound {n m : ℕ} {F : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hC : Continuous F) (hF : ∀ g, |F g| ≤ C * (1 + ‖g‖ ^ m)) :
    Integrable F (FoML.ToMathlib.stdGaussianPi n) := by
  have hint : Integrable (fun g : Fin n → ℝ => C * (1 + ‖g‖ ^ m))
      (FoML.ToMathlib.stdGaussianPi n) :=
    ((integrable_const (1 : ℝ)).add (integrable_norm_pow_stdGaussianPi n m)).const_mul C
  exact hint.mono' hC.aestronglyMeasurable (ae_of_all _ fun g => by
    rw [Real.norm_eq_abs]; exact hF g)

/-- Continuity of each entry of `gaussMatrixSeries A`. -/
private lemma continuous_gaussMatrixSeries_entry {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    Continuous (fun g : Fin n → ℝ => gaussMatrixSeries A g a b) := by
  have h : (fun g : Fin n → ℝ => gaussMatrixSeries A g a b) =
      fun g => ∑ k : Fin n, g k * A k a b := by
    ext g; simp [gaussMatrixSeries, Matrix.sum_apply, smul_eq_mul]
  rw [h]
  exact continuous_sum_finset Finset.univ _ fun k _ => (continuous_apply k).mul continuous_const

/-- Continuity of each entry of a matrix product of continuous matrix-valued functions. -/
private lemma continuous_matrix_mul_entry {α : Type*} [TopologicalSpace α] {d : ℕ}
    {M N : α → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ a b, Continuous (fun x => M x a b))
    (hN : ∀ a b, Continuous (fun x => N x a b)) (a b : Fin d) :
    Continuous (fun x => (M x * N x) a b) := by
  simp_rw [Matrix.mul_apply]
  exact continuous_sum_finset Finset.univ _ fun c _ => (hM a c).mul (hN c b)

/-- Continuity of each entry of `M(x)^m`. -/
private lemma continuous_matrix_pow_entry {α : Type*} [TopologicalSpace α] {d : ℕ}
    {M : α → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ a b, Continuous (fun x => M x a b)) :
    ∀ m a b, Continuous (fun x => (M x ^ m) a b)
  | 0, a, b => by
      simp only [pow_zero]; exact continuous_const
  | m + 1, a, b => by
      simp only [pow_succ]
      exact continuous_matrix_mul_entry (continuous_matrix_pow_entry hM m) hM a b

/-- Entrywise polynomial bound for `gaussMatrixSeries A g`. -/
private lemma abs_gaussMatrixSeries_entry_le {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ (g : Fin n → ℝ) (a b : Fin d), |gaussMatrixSeries A g a b| ≤ C * (1 + ‖g‖) := by
  let C : ℝ := ∑ k : Fin n, ∑ a : Fin d, ∑ b : Fin d, |A k a b|
  refine ⟨C, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun g a b => ?_⟩
  have h1 : gaussMatrixSeries A g a b = ∑ k : Fin n, g k * A k a b := by
    simp [gaussMatrixSeries, Matrix.sum_apply, smul_eq_mul]
  rw [h1]
  calc |∑ k : Fin n, g k * A k a b|
      ≤ ∑ k : Fin n, |g k * A k a b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n, |g k| * |A k a b| := Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ ≤ ∑ k : Fin n, ‖g‖ * |A k a b| := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm g k) (abs_nonneg _)
    _ = ‖g‖ * ∑ k : Fin n, |A k a b| := by rw [← Finset.mul_sum]
    _ ≤ ‖g‖ * C := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg g)
        refine Finset.sum_le_sum fun k _ => ?_
        have hb : |A k a b| ≤ ∑ b' : Fin d, |A k a b'| :=
          Finset.single_le_sum (f := fun b' => |A k a b'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
        exact hb.trans (Finset.single_le_sum (f := fun a' => ∑ b' : Fin d, |A k a' b'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
    _ ≤ C * (1 + ‖g‖) := by
        have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        nlinarith

/-- Entrywise polynomial bound for `(gaussMatrixSeries A g)^m`. -/
private lemma abs_gaussMatrixSeries_pow_entry_le {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    ∀ m : ℕ, ∃ C ≥ 0, ∀ (g : Fin n → ℝ) (a b : Fin d),
      |(gaussMatrixSeries A g ^ m) a b| ≤ C * (1 + ‖g‖) ^ m
  | 0 => ⟨1, zero_le_one, fun g a b => by
      simp only [pow_zero, one_mul, Matrix.one_apply]
      split_ifs <;> norm_num⟩
  | m + 1 => by
      obtain ⟨C1, hC1, h1⟩ := abs_gaussMatrixSeries_pow_entry_le A m
      obtain ⟨C2, hC2, h2⟩ := abs_gaussMatrixSeries_entry_le A
      refine ⟨d * C1 * C2, by positivity, fun g a b => ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      calc |∑ c : Fin d, (gaussMatrixSeries A g ^ m) a c * gaussMatrixSeries A g c b|
          ≤ ∑ c : Fin d, |(gaussMatrixSeries A g ^ m) a c * gaussMatrixSeries A g c b| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ c : Fin d, |(gaussMatrixSeries A g ^ m) a c| * |gaussMatrixSeries A g c b| :=
            Finset.sum_congr rfl fun c _ => abs_mul _ _
        _ ≤ ∑ _c : Fin d, (C1 * (1 + ‖g‖) ^ m) * (C2 * (1 + ‖g‖)) :=
            Finset.sum_le_sum fun c _ => mul_le_mul (h1 g a c) (h2 g c b) (abs_nonneg _)
              (mul_nonneg hC1 (pow_nonneg (by linarith [norm_nonneg g]) m))
        _ = d * C1 * C2 * (1 + ‖g‖) ^ (m + 1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
            ring

/-- Elementary bound `(1 + x)^m ≤ 2^m * (1 + x^m)` for `x ≥ 0`. -/
private lemma one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (1 + x) ^ m ≤ 2 ^ m * (1 + x ^ m) := by
  by_cases hx1 : x ≤ 1
  · calc (1 + x) ^ m ≤ (1 + 1) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * 1 := by ring
      _ ≤ 2 ^ m * (1 + x ^ m) := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hx m]) (by positivity)
  · push Not at hx1
    calc (1 + x) ^ m ≤ (x + x) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * x ^ m := by rw [← two_mul, mul_pow]
      _ ≤ 2 ^ m * (1 + x ^ m) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Entrywise derivative of `t ↦ gaussMatrixSeries A (Function.update g k t)` is `A k`. -/
private lemma hasDerivAt_gaussMatrixSeries_update {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (g : Fin n → ℝ) (k : Fin n) (a b : Fin d) (t : ℝ) :
    HasDerivAt (fun s => gaussMatrixSeries A (Function.update g k s) a b) (A k a b) t := by
  have hfun : (fun s => gaussMatrixSeries A (Function.update g k s) a b) =
      fun s => ∑ i : Fin n, Function.update g k s i * A i a b := by
    ext s; simp [gaussMatrixSeries, Matrix.sum_apply, smul_eq_mul]
  rw [hfun]
  have hterm : ∀ i : Fin n, HasDerivAt (fun s => Function.update g k s i * A i a b)
      (if i = k then A k a b else 0) t := by
    intro i
    by_cases hi : i = k
    · subst hi
      simp only [Function.update_self, ↓reduceIte]
      simpa using (hasDerivAt_id t).mul_const (A i a b)
    · simp only [Function.update_of_ne hi, hi, ↓reduceIte]
      exact hasDerivAt_const t _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  simpa using hsum

/-- Entrywise derivative of a matrix power `t ↦ (φ t)^m`:
$$\frac{d}{dt} (\varphi(t)^m) = \sum_{j=0}^{m-1} \varphi(t)^j \varphi'(t) \varphi(t)^{m-1-j}.$$ -/
private lemma hasDerivAt_matrix_pow_entry {d : ℕ}
    {φ : ℝ → Matrix (Fin d) (Fin d) ℝ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hφ : ∀ a b t, HasDerivAt (fun s => φ s a b) (D a b) t) :
    ∀ (m : ℕ) (a b : Fin d) (t : ℝ),
      HasDerivAt (fun s => (φ s ^ m) a b)
        ((∑ j ∈ Finset.range m, φ t ^ j * D * φ t ^ (m - 1 - j)) a b) t
  | 0, a, b, t => by
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, Matrix.zero_apply]
      exact hasDerivAt_const t _
  | m + 1, a, b, t => by
      simp_rw [pow_succ, Matrix.mul_apply]
      have hterm : ∀ c : Fin d, HasDerivAt (fun s => (φ s ^ m) a c * φ s c b)
          (((∑ j ∈ Finset.range m, φ t ^ j * D * φ t ^ (m - 1 - j)) a c) * φ t c b +
            (φ t ^ m) a c * D c b) t :=
        fun c => (hasDerivAt_matrix_pow_entry hφ m a c t).mul (hφ c b t)
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => hterm c)
      refine hsum.congr_deriv ?_
      rw [Finset.sum_add_distrib, Finset.sum_range_succ, Matrix.add_apply]
      congr 1
      · simp_rw [← Matrix.mul_apply, Matrix.sum_mul, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hexp : m - j = (m - 1 - j) + 1 := by omega
        have hsub : m + 1 - 1 - j = m - j := by omega
        rw [hsub, hexp, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc]
      · rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one, Matrix.mul_apply]

/-- Derivative of `t ↦ (A k * Y(update g k t)^m).trace`. -/
private lemma hasDerivAt_trace_mul_pow {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (g : Fin n → ℝ) (k : Fin n) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (A k * gaussMatrixSeries A (Function.update g k s) ^ m).trace)
      (∑ j ∈ Finset.range m,
        (A k * gaussMatrixSeries A (Function.update g k t) ^ j * A k *
          gaussMatrixSeries A (Function.update g k t) ^ (m - 1 - j)).trace) t := by
  let φ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s => gaussMatrixSeries A (Function.update g k s)
  have hφ : ∀ a b s, HasDerivAt (fun u => φ u a b) (A k a b) s :=
    fun a b s => hasDerivAt_gaussMatrixSeries_update A g k a b s
  have htr : (fun s => (A k * φ s ^ m).trace) =
      fun s => ∑ a : Fin d, ∑ b : Fin d, A k a b * (φ s ^ m) b a := by
    ext s; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr]
  have hd : HasDerivAt (fun s => ∑ a : Fin d, ∑ b : Fin d, A k a b * (φ s ^ m) b a)
      (∑ a : Fin d, ∑ b : Fin d, A k a b *
        ((∑ j ∈ Finset.range m, φ t ^ j * A k * φ t ^ (m - 1 - j)) b a)) t :=
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      (hasDerivAt_matrix_pow_entry hφ m b a t).const_mul (A k a b)
  refine hd.congr_deriv ?_
  calc ∑ a : Fin d, ∑ b : Fin d, A k a b *
          ((∑ j ∈ Finset.range m, φ t ^ j * A k * φ t ^ (m - 1 - j)) b a)
      = (A k * ∑ j ∈ Finset.range m, φ t ^ j * A k * φ t ^ (m - 1 - j)).trace := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    _ = (∑ j ∈ Finset.range m, A k * (φ t ^ j * A k * φ t ^ (m - 1 - j))).trace := by
          rw [Matrix.mul_sum]
    _ = ∑ j ∈ Finset.range m, (A k * φ t ^ j * A k * φ t ^ (m - 1 - j)).trace := by
          rw [Matrix.trace_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Matrix.mul_assoc]

/-- **Gaussian IBP trace identity** for Gaussian matrix series $Y(g) = \sum_{k=1}^n g_k A_k$:
for every $p \ge 1$,
$$\mathbb{E}[\mathrm{Tr}(Y^{2p})] = \sum_{k=1}^n \sum_{j=0}^{2p-2}
  \mathbb{E}[\mathrm{Tr}(A_k Y^j A_k Y^{2p-2-j})].$$ -/
theorem trace_pow_two_mul_gaussianIBP {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) {p : ℕ} (hp : 1 ≤ p) :
    (∫ g, (gaussMatrixSeries A g ^ (2 * p)).trace ∂FoML.ToMathlib.stdGaussianPi n) =
      ∑ k : Fin n, ∑ j ∈ Finset.range (2 * p - 1),
        ∫ g, (A k * gaussMatrixSeries A g ^ j * A k *
          gaussMatrixSeries A g ^ (2 * p - 2 - j)).trace ∂FoML.ToMathlib.stdGaussianPi n := by
  let γ := FoML.ToMathlib.stdGaussianPi n
  let Y := gaussMatrixSeries A
  have hm : 2 * p = (2 * p - 1) + 1 := by omega
  -- Helper: integrability of `g ↦ (M * Y g ^ r).trace` and `g ↦ g k * (M * Y g ^ r).trace`
  have hint_tr_mul : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (r : ℕ),
      Integrable (fun g => (M * Y g ^ r).trace) γ := by
    intro M r
    obtain ⟨C, hC, hbound⟩ := abs_gaussMatrixSeries_pow_entry_le A r
    let CM : ℝ := ∑ a : Fin d, ∑ b : Fin d, |M a b|
    have hcont : Continuous (fun g => (M * Y g ^ r).trace) := by
      simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact continuous_sum_finset Finset.univ _ fun a _ =>
        continuous_sum_finset Finset.univ _ fun b _ =>
          continuous_const.mul (continuous_matrix_pow_entry (continuous_gaussMatrixSeries_entry A) r b a)
    refine integrable_of_poly_bound (m := r) (C := CM * C * 2 ^ r) hcont fun g => ?_
    simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    calc |∑ a : Fin d, ∑ b : Fin d, M a b * (Y g ^ r) b a|
        ≤ ∑ a : Fin d, ∑ b : Fin d, |M a b| * |(Y g ^ r) b a| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b _ => (abs_mul _ _).le)
      _ ≤ ∑ a : Fin d, ∑ b : Fin d, |M a b| * (C * (1 + ‖g‖) ^ r) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hbound g b a) (abs_nonneg _)
      _ = CM * (C * (1 + ‖g‖) ^ r) := by
          dsimp only [CM]
          simp_rw [← Finset.sum_mul]
      _ ≤ CM * (C * (2 ^ r * (1 + ‖g‖ ^ r))) := by
          have hCM : 0 ≤ CM := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (one_add_pow_le (norm_nonneg g) r) hC) hCM
      _ = CM * C * 2 ^ r * (1 + ‖g‖ ^ r) := by ring
  have hint_gk_tr : ∀ (k : Fin n) (r : ℕ),
      Integrable (fun g => g k * (A k * Y g ^ r).trace) γ := by
    intro k r
    obtain ⟨C, hC, hbound⟩ := abs_gaussMatrixSeries_pow_entry_le A r
    let CM : ℝ := ∑ a : Fin d, ∑ b : Fin d, |A k a b|
    have hcont : Continuous (fun g => g k * (A k * Y g ^ r).trace) := by
      refine (continuous_apply k).mul ?_
      simp only [Matrix.diag, Matrix.mul_apply]
      exact continuous_sum_finset Finset.univ _ fun a _ =>
        continuous_sum_finset Finset.univ _ fun b _ =>
          continuous_const.mul (continuous_matrix_pow_entry (continuous_gaussMatrixSeries_entry A) r b a)
    refine integrable_of_poly_bound (m := r + 1) (C := CM * C * 2 ^ (r + 1)) hcont fun g => ?_
    have hgk : |g k| ≤ 1 + ‖g‖ := by
      have : |g k| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm g k
      linarith
    rw [abs_mul]
    have htr_le : |(A k * Y g ^ r).trace| ≤ CM * (C * (1 + ‖g‖) ^ r) := by
      simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      calc |∑ a : Fin d, ∑ b : Fin d, A k a b * (Y g ^ r) b a|
          ≤ ∑ a : Fin d, ∑ b : Fin d, |A k a b| * |(Y g ^ r) b a| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun b _ => (abs_mul _ _).le)
        _ ≤ ∑ a : Fin d, ∑ b : Fin d, |A k a b| * (C * (1 + ‖g‖) ^ r) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left (hbound g b a) (abs_nonneg _)
        _ = CM * (C * (1 + ‖g‖) ^ r) := by
            dsimp only [CM]
            simp_rw [← Finset.sum_mul]
    have hCM : 0 ≤ CM := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc |g k| * |(A k * Y g ^ r).trace|
        ≤ (1 + ‖g‖) * (CM * (C * (1 + ‖g‖) ^ r)) :=
          mul_le_mul hgk htr_le (abs_nonneg _) (by linarith [norm_nonneg g])
      _ = CM * C * (1 + ‖g‖) ^ (r + 1) := by rw [pow_succ]; ring
      _ ≤ CM * C * (2 ^ (r + 1) * (1 + ‖g‖ ^ (r + 1))) :=
          mul_le_mul_of_nonneg_left (one_add_pow_le (norm_nonneg g) (r + 1)) (mul_nonneg hCM hC)
      _ = CM * C * 2 ^ (r + 1) * (1 + ‖g‖ ^ (r + 1)) := by ring
  have hint_term : ∀ (k : Fin n) (j : ℕ),
      Integrable (fun g => (A k * Y g ^ j * A k * Y g ^ (2 * p - 2 - j)).trace) γ := by
    intro k j
    obtain ⟨C1, hC1, h1⟩ := abs_gaussMatrixSeries_pow_entry_le A j
    obtain ⟨C2, hC2, h2⟩ := abs_gaussMatrixSeries_pow_entry_le A (2 * p - 2 - j)
    let CM : ℝ := ∑ a : Fin d, ∑ b : Fin d, |A k a b|
    have hcont : Continuous (fun g => (A k * Y g ^ j * A k * Y g ^ (2 * p - 2 - j)).trace) := by
      simp_rw [Matrix.trace, Matrix.diag]
      refine continuous_sum_finset Finset.univ _ fun a _ => ?_
      refine continuous_matrix_mul_entry ?_
        (continuous_matrix_pow_entry (continuous_gaussMatrixSeries_entry A) (2 * p - 2 - j)) a a
      refine continuous_matrix_mul_entry ?_ (fun _ _ => continuous_const)
      exact continuous_matrix_mul_entry (fun _ _ => continuous_const)
        (continuous_matrix_pow_entry (continuous_gaussMatrixSeries_entry A) j)
    refine integrable_of_poly_bound (m := j + (2 * p - 2 - j))
      (C := CM * CM * C1 * C2 * 2 ^ (j + (2 * p - 2 - j))) hcont fun g => ?_
    have hCM : 0 ≤ CM := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have htr : |(A k * Y g ^ j * A k * Y g ^ (2 * p - 2 - j)).trace| ≤
        CM * CM * C1 * C2 * (1 + ‖g‖) ^ (j + (2 * p - 2 - j)) := by
      simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      calc |∑ a : Fin d, ∑ b : Fin d,
              (∑ c : Fin d, (∑ e : Fin d, A k a e * (Y g ^ j) e c) * A k c b) *
                (Y g ^ (2 * p - 2 - j)) b a|
          ≤ ∑ a : Fin d, ∑ b : Fin d,
              (∑ c : Fin d, (∑ e : Fin d, |A k a e| * |(Y g ^ j) e c|) * |A k c b|) *
                |(Y g ^ (2 * p - 2 - j)) b a| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun e _ => (abs_mul _ _).le)
        _ ≤ ∑ a : Fin d, ∑ b : Fin d,
              (∑ c : Fin d, (∑ e : Fin d, |A k a e| * (C1 * (1 + ‖g‖) ^ j)) * |A k c b|) *
                (C2 * (1 + ‖g‖) ^ (2 * p - 2 - j)) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            refine mul_le_mul ?_ (h2 g b a) (abs_nonneg _) ?_
            · refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h1 g e c) (abs_nonneg _)
            · exact Finset.sum_nonneg fun c _ => mul_nonneg
                (Finset.sum_nonneg fun e _ => mul_nonneg (abs_nonneg _)
                  (mul_nonneg hC1 (pow_nonneg (by linarith [norm_nonneg g]) j))) (abs_nonneg _)
        _ = (∑ a : Fin d, ∑ e : Fin d, |A k a e|) * (∑ c : Fin d, ∑ b : Fin d, |A k c b|) *
              C1 * C2 * (1 + ‖g‖) ^ (j + (2 * p - 2 - j)) := by
            rw [pow_add]
            simp only [← Finset.sum_mul, ← Finset.mul_sum]
            rw [Finset.sum_comm (f := fun b c => |A k c b|)]
            ring
        _ = CM * CM * C1 * C2 * (1 + ‖g‖) ^ (j + (2 * p - 2 - j)) := rfl
    calc |(A k * Y g ^ j * A k * Y g ^ (2 * p - 2 - j)).trace|
        ≤ CM * CM * C1 * C2 * (1 + ‖g‖) ^ (j + (2 * p - 2 - j)) := htr
      _ ≤ CM * CM * C1 * C2 * (2 ^ (j + (2 * p - 2 - j)) * (1 + ‖g‖ ^ (j + (2 * p - 2 - j)))) :=
          mul_le_mul_of_nonneg_left (one_add_pow_le (norm_nonneg g) _) (by positivity)
      _ = CM * CM * C1 * C2 * 2 ^ (j + (2 * p - 2 - j)) * (1 + ‖g‖ ^ (j + (2 * p - 2 - j))) := by ring
  -- Expand `Tr(Y^{2p}) = ∑_k g_k Tr(A_k Y^{2p-1})`
  have hexpand : ∀ g : Fin n → ℝ,
      (Y g ^ (2 * p)).trace = ∑ k : Fin n, g k * (A k * Y g ^ (2 * p - 1)).trace := by
    intro g
    conv_lhs => rw [hm, pow_succ']
    rw [show Y g = ∑ k : Fin n, g k • A k from rfl, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  change (∫ g, (Y g ^ (2 * p)).trace ∂γ) = _
  simp_rw [hexpand]
  rw [integral_sum_finset γ Finset.univ _ fun k _ => hint_gk_tr k (2 * p - 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- Apply 1D Gaussian IBP to coordinate `k` via `measurePreserving_piFinSuccAbove`
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    let split := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) k
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm
    have he_mp : MeasurePreserving e
        ((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin m => gaussianReal 0 1))) γ :=
      split.symm
    let F : (Fin (m + 1) → ℝ) → ℝ := fun g => (A k * Y g ^ (2 * p - 1)).trace
    let F' : (Fin (m + 1) → ℝ) → ℝ := fun g =>
      ∑ j ∈ Finset.range (2 * p - 1), (A k * Y g ^ j * A k * Y g ^ (2 * p - 2 - j)).trace
    have hF_int : Integrable F γ := hint_tr_mul (A k) (2 * p - 1)
    have hF'_int : Integrable F' γ :=
      integrable_sum_finset γ _ _ fun j _ => hint_term k j
    have hgF_int : Integrable (fun g => g k * F g) γ := hint_gk_tr k (2 * p - 1)
    have hF_prod : Integrable (fun q : ℝ × (Fin m → ℝ) => F (e q))
        ((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin m => gaussianReal 0 1))) :=
      ((memLp_one_iff_integrable.mpr hF_int).comp_measurePreserving he_mp).integrable le_rfl
    have hF'_prod : Integrable (fun q : ℝ × (Fin m → ℝ) => F' (e q))
        ((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin m => gaussianReal 0 1))) :=
      ((memLp_one_iff_integrable.mpr hF'_int).comp_measurePreserving he_mp).integrable le_rfl
    have hgF_prod : Integrable (fun q : ℝ × (Fin m → ℝ) => q.1 * F (e q))
        ((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin m => gaussianReal 0 1))) := by
      have h1 := ((memLp_one_iff_integrable.mpr hgF_int).comp_measurePreserving he_mp).integrable le_rfl
      refine h1.congr (ae_of_all _ fun q => ?_)
      have hqk : e q k = q.1 := by
        change k.insertNth (α := fun _ => ℝ) q.1 q.2 k = q.1
        exact Fin.insertNth_apply_same (α := fun _ => ℝ) k q.1 q.2
      simp [hqk]
    have h1d : ∫ g, g k * F g ∂γ = ∫ g, F' g ∂γ := by
      rw [← he_mp.integral_comp' (g := fun g => g k * F g), ← he_mp.integral_comp' (g := F')]
      have hlhs : (∫ q : ℝ × (Fin m → ℝ), e q k * F (e q) ∂((gaussianReal 0 1).prod
            (Measure.pi (fun _ : Fin m => gaussianReal 0 1)))) =
          ∫ r : Fin m → ℝ, (∫ t : ℝ, t * F (e (t, r)) ∂gaussianReal 0 1)
            ∂Measure.pi (fun _ : Fin m => gaussianReal 0 1) := by
        rw [← integral_prod_symm _ hgF_prod]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        have hqk : e q k = q.1 := by
          change k.insertNth (α := fun _ => ℝ) q.1 q.2 k = q.1
          exact Fin.insertNth_apply_same (α := fun _ => ℝ) k q.1 q.2
        simp [hqk]
      rw [hlhs, integral_prod_symm _ hF'_prod]
      refine integral_congr_ae ?_
      filter_upwards [hF_prod.prod_left_ae, hF'_prod.prod_left_ae, hgF_prod.prod_left_ae]
        with r hrF hrF' hrgF
      refine FoML.ToMathlib.integral_mul_gaussianReal_eq_integral_deriv
        (h := fun t => F (e (t, r))) (h' := fun t => F' (e (t, r))) ?_ hrF hrF' hrgF
      intro t
      have hupd : ∀ s : ℝ, e (s, r) = Function.update (e (t, r)) k s := by
        intro s; ext i
        change k.insertNth (α := fun _ => ℝ) s r i =
          Function.update (k.insertNth (α := fun _ => ℝ) t r) k s i
        by_cases hi : i = k
        · subst hi; simp [Fin.insertNth_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          rw [Fin.insertNth_apply_succAbove, Function.update_of_ne hi, Fin.insertNth_apply_succAbove]
      have hd := hasDerivAt_trace_mul_pow A (e (t, r)) k (2 * p - 1) t
      have hF_eq : (fun s => F (e (s, r))) =
          fun s => (A k * gaussMatrixSeries A (Function.update (e (t, r)) k s) ^ (2 * p - 1)).trace := by
        ext s; dsimp only [F, Y]; rw [hupd s]
      rw [hF_eq]
      refine hd.congr_deriv ?_
      dsimp only [F', Y]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq : 2 * p - 1 - 1 - j = 2 * p - 2 - j := by omega
      rw [heq, ← hupd t]
    rw [h1d]
    exact integral_sum_finset γ (Finset.range (2 * p - 1)) _ fun j _ => hint_term k j

end IntegrabilityAndDeriv

section SpectralTraceBound

/-- Spectral expansion of $\mathrm{Tr}(A Y^j A Y^l)$ in the orthonormal eigenbasis of a
symmetric matrix $Y$:
$$\mathrm{Tr}(A Y^j A Y^l) = \sum_{a, b} B_{a b}^2 \lambda_a^j \lambda_b^l,$$
where $B_{a b} = \langle u_a, A u_b \rangle$. -/
private lemma trace_mul_pow_mul_pow_spectral {d : ℕ}
    {Y A : Matrix (Fin d) (Fin d) ℝ} (hY : Y.IsHermitian) (hA : A.IsHermitian) (j l : ℕ) :
    let u := hY.eigenvectorBasis
    let lam := hY.eigenvalues
    let B : Fin d → Fin d → ℝ := fun a b => dotProduct (u a) (A.mulVec (u b))
    (A * Y ^ j * A * Y ^ l).trace =
      ∑ a : Fin d, ∑ b : Fin d, (B a b) ^ 2 * (lam a) ^ j * (lam b) ^ l := by
  intro u lam B
  let U : Matrix (Fin d) (Fin d) ℝ := hY.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin d) ℝ := hY.eigenvectorUnitary.2
  have hU_mul_t : U * Uᵀ = 1 := by
    simpa [U, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hU_mem.2
  have ht_mul_U : Uᵀ * U = 1 := by
    simpa [U, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hU_mem.1
  have hspec : Y = U * diagonal lam * Uᵀ := by
    have h := hY.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  have hYpow : ∀ r : ℕ, Y ^ r = U * diagonal (fun a => (lam a) ^ r) * Uᵀ := by
    intro r
    induction r with
    | zero => simp [hU_mul_t]
    | succ r ih =>
      rw [pow_succ, ih, hspec]
      calc U * diagonal (fun a => lam a ^ r) * Uᵀ * (U * diagonal lam * Uᵀ)
          = U * diagonal (fun a => lam a ^ r) * (Uᵀ * U) * diagonal lam * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun a => lam a ^ r) * diagonal lam) * Uᵀ := by
              rw [ht_mul_U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun a => lam a ^ (r + 1)) * Uᵀ := by
              rw [diagonal_mul_diagonal]; simp only [← pow_succ]
  let M : Matrix (Fin d) (Fin d) ℝ := Uᵀ * A * U
  have hM_eq : ∀ a b : Fin d, M a b = B a b := by
    intro a b
    dsimp [M, B, U, u]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    have hcol : ∀ x y : Fin d, (hY.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) x y = u y x := by
      intro x y
      simp [u, Matrix.IsHermitian.eigenvectorUnitary_apply]
    simp_rw [hcol, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have hM_symm : ∀ a b : Fin d, M b a = M a b := by
    intro a b
    have hMt : Mᵀ = M := by
      dsimp [M]
      rw [transpose_mul, transpose_mul, transpose_transpose,
        show Aᵀ = A from by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.eq,
        Matrix.mul_assoc]
    have := congrArg (fun X => X a b) hMt
    simpa [Matrix.transpose_apply] using this
  have htr_conj : (A * Y ^ j * A * Y ^ l).trace =
      (M * diagonal (fun a => (lam a) ^ j) * M * diagonal (fun b => (lam b) ^ l)).trace := by
    rw [hYpow j, hYpow l]
    calc (A * (U * diagonal (fun a => lam a ^ j) * Uᵀ) * A *
            (U * diagonal (fun b => lam b ^ l) * Uᵀ)).trace
        = ((A * (U * diagonal (fun a => lam a ^ j) * Uᵀ) * A *
            (U * diagonal (fun b => lam b ^ l))) * Uᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Uᵀ * (A * (U * diagonal (fun a => lam a ^ j) * Uᵀ) * A *
            (U * diagonal (fun b => lam b ^ l)))).trace := by
          rw [Matrix.trace_mul_comm _ Uᵀ]
      _ = (M * diagonal (fun a => lam a ^ j) * M * diagonal (fun b => lam b ^ l)).trace := by
          simp only [M, Matrix.mul_assoc]
  rw [htr_conj]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hM_symm a b, hM_eq a b, sq]
  ring

/-- Spectral trace of $Y^m$: $\mathrm{Tr}(Y^m) = \sum_a \lambda_a^m$. -/
private lemma trace_pow_spectral {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y.IsHermitian) (m : ℕ) :
    (Y ^ m).trace = ∑ a : Fin d, (hY.eigenvalues a) ^ m := by
  let U : Matrix (Fin d) (Fin d) ℝ := hY.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin d) ℝ := hY.eigenvectorUnitary.2
  have hU_mul_t : U * Uᵀ = 1 := by
    simpa [U, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hU_mem.2
  have ht_mul_U : Uᵀ * U = 1 := by
    simpa [U, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hU_mem.1
  have hspec : Y = U * diagonal hY.eigenvalues * Uᵀ := by
    have h := hY.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  have hYpow : ∀ r : ℕ, Y ^ r = U * diagonal (fun a => (hY.eigenvalues a) ^ r) * Uᵀ := by
    intro r
    induction r with
    | zero => simp [hU_mul_t]
    | succ r ih =>
      have hmul : Y ^ r * Y =
          (U * diagonal (fun a => hY.eigenvalues a ^ r) * Uᵀ) * (U * diagonal hY.eigenvalues * Uᵀ) :=
        congrArg₂ (· * ·) ih hspec
      rw [pow_succ, hmul]
      calc U * diagonal (fun a => hY.eigenvalues a ^ r) * Uᵀ * (U * diagonal hY.eigenvalues * Uᵀ)
          = U * diagonal (fun a => hY.eigenvalues a ^ r) * (Uᵀ * U) * diagonal hY.eigenvalues * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun a => hY.eigenvalues a ^ r) * diagonal hY.eigenvalues) * Uᵀ := by
              rw [ht_mul_U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun a => hY.eigenvalues a ^ (r + 1)) * Uᵀ := by
              rw [diagonal_mul_diagonal]; simp only [← pow_succ]
  rw [hYpow m]
  calc (U * diagonal (fun a => hY.eigenvalues a ^ m) * Uᵀ).trace
      = (Uᵀ * (U * diagonal (fun a => hY.eigenvalues a ^ m))).trace := by
        rw [Matrix.trace_mul_comm _ Uᵀ]
    _ = (Uᵀ * U * diagonal (fun a => hY.eigenvalues a ^ m)).trace := by rw [Matrix.mul_assoc]
    _ = (diagonal (fun a => hY.eigenvalues a ^ m)).trace := by rw [ht_mul_U, Matrix.one_mul]
    _ = ∑ a : Fin d, (hY.eigenvalues a) ^ m := by simp [Matrix.trace_diagonal]

/-- **Spectral trace inequality**: for symmetric $Y, A_1, \dots, A_n \in M_d(\mathbb{R})$
with $\sum_{k=1}^n A_k^2 \preceq \sigma^2 I_d$ ($\sigma \ge 0$), $p \ge 1$, and $0 \le j \le 2p - 2$,
$$\sum_{k=1}^n \mathrm{Tr}(A_k Y^j A_k Y^{2p-2-j}) \le \sigma^2 \mathrm{Tr}(Y^{2p-2}).$$ -/
theorem sum_trace_mul_pow_le {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ k, (A k).IsHermitian) (hY : Y.IsHermitian)
    {σ : ℝ} (hV : MatrixLeScalar (matrixVar A) (σ ^ 2))
    {p j : ℕ} (hp : 1 ≤ p) (hj : j ≤ 2 * p - 2) :
    ∑ k : Fin n, (A k * Y ^ j * A k * Y ^ (2 * p - 2 - j)).trace ≤
      σ ^ 2 * (Y ^ (2 * p - 2)).trace := by
  let u := hY.eigenvectorBasis
  let lam := hY.eigenvalues
  let B : Fin n → Fin d → Fin d → ℝ := fun k a b => dotProduct (u a) ((A k).mulVec (u b))
  have hB_symm : ∀ k a b, B k b a = B k a b := by
    intro k a b
    dsimp [B]
    have hAt : ∀ x y, A k x y = A k y x := fun x y => by
      have h := congrArg (fun M => M x y)
        (show (A k)ᵀ = A k by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using (hA k).eq)
      simpa [Matrix.transpose_apply] using h.symm
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hAt x y]; ring
  -- Step 1: Spectral expansion of each term
  have hexp : ∑ k : Fin n, (A k * Y ^ j * A k * Y ^ (2 * p - 2 - j)).trace =
      ∑ k : Fin n, ∑ a : Fin d, ∑ b : Fin d,
        (B k a b) ^ 2 * (lam a) ^ j * (lam b) ^ (2 * p - 2 - j) :=
    Finset.sum_congr rfl fun k _ => trace_mul_pow_mul_pow_spectral hY (hA k) j (2 * p - 2 - j)
  rw [hexp, trace_pow_spectral hY (2 * p - 2)]
  -- Step 2: Weighted AM-GM on `(lam a)^j * (lam b)^(m - j)` where `m = 2 * p - 2` is even
  set m := 2 * p - 2
  have hm_even : Even m := ⟨p - 1, by omega⟩
  have hlam_nn : ∀ a : Fin d, 0 ≤ (lam a) ^ m := fun a => hm_even.pow_nonneg (lam a)
  have hyoung : ∀ a b : Fin d,
      (lam a) ^ j * (lam b) ^ (m - j) ≤
        if m = 0 then 1 else ((j : ℝ) / m) * (lam a) ^ m + (((m - j : ℕ) : ℝ) / m) * (lam b) ^ m := by
    intro a b
    split_ifs with hm0
    · have hj0 : j = 0 := by omega
      simp [hm0, hj0]
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hw1 : 0 ≤ (j : ℝ) / m := by positivity
      have hw2 : 0 ≤ ((m - j : ℕ) : ℝ) / m := by positivity
      have hwsum : (j : ℝ) / m + ((m - j : ℕ) : ℝ) / m = 1 := by
        rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hj, div_self hm_pos.ne']
      have hge := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (hlam_nn a) (hlam_nn b) hwsum
      have hpow_a : ((lam a) ^ m) ^ ((j : ℝ) / m) = |lam a| ^ j := by
        rw [show (lam a) ^ m = |lam a| ^ m from (hm_even.pow_abs (lam a)).symm,
          ← rpow_natCast |lam a| m, ← rpow_mul (abs_nonneg _),
          mul_div_cancel₀ _ hm_pos.ne', rpow_natCast]
      have hpow_b : ((lam b) ^ m) ^ (((m - j : ℕ) : ℝ) / m) = |lam b| ^ (m - j) := by
        rw [show (lam b) ^ m = |lam b| ^ m from (hm_even.pow_abs (lam b)).symm,
          ← rpow_natCast |lam b| m, ← rpow_mul (abs_nonneg _),
          mul_div_cancel₀ _ hm_pos.ne', rpow_natCast]
      rw [hpow_a, hpow_b] at hge
      calc (lam a) ^ j * (lam b) ^ (m - j)
          ≤ |(lam a) ^ j * (lam b) ^ (m - j)| := le_abs_self _
        _ = |lam a| ^ j * |lam b| ^ (m - j) := by rw [abs_mul, abs_pow, abs_pow]
        _ ≤ _ := hge
  -- Step 3: Parseval + `hV`: for each `a`, `∑_k ∑_b (B k a b)^2 ≤ σ^2`
  have hparseval : ∀ a : Fin d, ∑ k : Fin n, ∑ b : Fin d, (B k a b) ^ 2 ≤ σ ^ 2 := by
    intro a
    have hnorm_u : dotProduct (u a) (u a) = 1 := by
      have h1 := hY.eigenvectorBasis.orthonormal.1 a
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : ∑ i : Fin d, ‖u a i‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) h1
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
        simpa using this
      simpa [dotProduct, sq] using hsq
    have hrow : ∀ k : Fin n, ∑ b : Fin d, (B k a b) ^ 2 =
        dotProduct (u a) ((A k * A k).mulVec (u a)) := by
      intro k
      let U : Matrix (Fin d) (Fin d) ℝ := hY.eigenvectorUnitary
      have hU_mem : U ∈ Matrix.unitaryGroup (Fin d) ℝ := hY.eigenvectorUnitary.2
      have hU_mul_t : U * Uᵀ = 1 := by
        simpa [U, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hU_mem.2
      have hAt : (A k)ᵀ = A k := by
        simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using (hA k).eq
      have hB_col : ∀ b : Fin d, B k a b = (Uᵀ * A k * U) a b := by
        intro b
        dsimp [B, U, u]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        have hc : ∀ x y : Fin d, (hY.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) x y = u y x :=
          fun x y => by simp [u, Matrix.IsHermitian.eigenvectorUnitary_apply]
        simp_rw [hc, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
        ring
      have h1 : ∑ b : Fin d, (B k a b) ^ 2 = ((Uᵀ * A k * U) * (Uᵀ * A k * U)ᵀ) a a := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hB_col, sq]
      rw [h1]
      have h2 : (Uᵀ * A k * U) * (Uᵀ * A k * U)ᵀ = Uᵀ * (A k * A k) * U := by
        rw [transpose_mul, transpose_mul, transpose_transpose, hAt]
        calc Uᵀ * A k * U * (Uᵀ * (A k * U))
            = Uᵀ * A k * (U * Uᵀ) * A k * U := by simp only [Matrix.mul_assoc]
          _ = Uᵀ * (A k * A k) * U := by rw [hU_mul_t, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [h2]
      dsimp [U, u]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      have hc : ∀ x y : Fin d, (hY.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) x y = u y x :=
        fun x y => by simp [u, Matrix.IsHermitian.eigenvectorUnitary_apply]
      simp_rw [hc, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [u]
      ring
    simp_rw [hrow]
    have hsum_v : ∑ k : Fin n, dotProduct (u a) ((A k * A k).mulVec (u a)) =
        dotProduct (u a) ((matrixVar A).mulVec (u a)) := by
      unfold matrixVar
      simp only [Matrix.sum_mulVec, dotProduct_sum]
    rw [hsum_v]
    have hle := hV (u a)
    rw [hnorm_u, mul_one] at hle
    exact hle
  -- Step 4: Combine Young's inequality + symmetry of `B k` + Parseval
  by_cases hm0 : m = 0
  · have hj0 : j = 0 := by omega
    simp only [hm0, hj0, pow_zero, mul_one, Nat.sub_zero]
    calc ∑ k : Fin n, ∑ a : Fin d, ∑ b : Fin d, (B k a b) ^ 2
        = ∑ a : Fin d, ∑ k : Fin n, ∑ b : Fin d, (B k a b) ^ 2 := Finset.sum_comm
      _ ≤ ∑ _a : Fin d, σ ^ 2 := Finset.sum_le_sum fun a _ => hparseval a
      _ = σ ^ 2 * ∑ _a : Fin d, (1 : ℝ) := by simp [mul_comm]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hwsum : (j : ℝ) / m + ((m - j : ℕ) : ℝ) / m = 1 := by
      rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hj, div_self hm_pos.ne']
    calc ∑ k : Fin n, ∑ a : Fin d, ∑ b : Fin d, (B k a b) ^ 2 * (lam a) ^ j * (lam b) ^ (m - j)
        ≤ ∑ k : Fin n, ∑ a : Fin d, ∑ b : Fin d,
            (B k a b) ^ 2 * (((j : ℝ) / m) * (lam a) ^ m + (((m - j : ℕ) : ℝ) / m) * (lam b) ^ m) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by simpa [hm0] using hyoung a b) (sq_nonneg _)
      _ = ∑ k : Fin n, ∑ a : Fin d, (lam a) ^ m * (∑ b : Fin d, (B k a b) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hsplit : ∑ a : Fin d, ∑ b : Fin d,
                (B k a b) ^ 2 * (((j : ℝ) / m) * (lam a) ^ m + (((m - j : ℕ) : ℝ) / m) * (lam b) ^ m) =
              ((j : ℝ) / m) * (∑ a : Fin d, (lam a) ^ m * (∑ b : Fin d, (B k a b) ^ 2)) +
              (((m - j : ℕ) : ℝ) / m) * (∑ b : Fin d, (lam b) ^ m * (∑ a : Fin d, (B k a b) ^ 2)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
            · rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
          rw [hsplit]
          have hsym_sum : (∑ b : Fin d, (lam b) ^ m * (∑ a : Fin d, (B k a b) ^ 2)) =
              ∑ a : Fin d, (lam a) ^ m * (∑ b : Fin d, (B k a b) ^ 2) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1
            exact Finset.sum_congr rfl fun b _ => by rw [hB_symm k a b]
          rw [hsym_sum, ← add_mul, hwsum, one_mul]
      _ = ∑ a : Fin d, (lam a) ^ m * (∑ k : Fin n, ∑ b : Fin d, (B k a b) ^ 2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
      _ ≤ ∑ a : Fin d, (lam a) ^ m * σ ^ 2 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hparseval a) (hlam_nn a)
      _ = σ ^ 2 * ∑ a : Fin d, (lam a) ^ m := by rw [← Finset.sum_mul, mul_comm]

end SpectralTraceBound

section MainTheorems

/-- **Schatten-$2p$ trace moment recursion** ($p \ge 1$):
$$\mathbb{E}[\mathrm{Tr}(Y^{2p})] \le (2p - 1)\,\sigma^2\,\mathbb{E}[\mathrm{Tr}(Y^{2p-2})].$$ -/
theorem trace_pow_two_mul_le_rec {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).IsHermitian)
    {σ : ℝ} (hV : MatrixLeScalar (matrixVar A) (σ ^ 2)) {p : ℕ} (hp : 1 ≤ p) :
    (∫ g, (gaussMatrixSeries A g ^ (2 * p)).trace ∂FoML.ToMathlib.stdGaussianPi n) ≤
      (2 * p - 1 : ℝ) * σ ^ 2 *
        (∫ g, (gaussMatrixSeries A g ^ (2 * p - 2)).trace ∂FoML.ToMathlib.stdGaussianPi n) := by
  let γ := FoML.ToMathlib.stdGaussianPi n
  let Y := gaussMatrixSeries A
  rw [trace_pow_two_mul_gaussianIBP A hp]
  rw [Finset.sum_comm]
  have htr_int : Integrable (fun g => (Y g ^ (2 * p - 2)).trace) γ := by
    obtain ⟨C, hC, hbound⟩ := abs_gaussMatrixSeries_pow_entry_le A (2 * p - 2)
    have hcont : Continuous (fun g => (Y g ^ (2 * p - 2)).trace) := by
      simp_rw [Matrix.trace, Matrix.diag]
      exact continuous_sum_finset Finset.univ _ fun a _ =>
        continuous_matrix_pow_entry (continuous_gaussMatrixSeries_entry A) (2 * p - 2) a a
    refine integrable_of_poly_bound (m := 2 * p - 2) (C := d * C * 2 ^ (2 * p - 2)) hcont fun g => ?_
    simp_rw [Matrix.trace, Matrix.diag]
    calc |∑ a : Fin d, (Y g ^ (2 * p - 2)) a a|
        ≤ ∑ a : Fin d, |(Y g ^ (2 * p - 2)) a a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin d, C * (1 + ‖g‖) ^ (2 * p - 2) :=
          Finset.sum_le_sum fun a _ => hbound g a a
      _ = d * (C * (1 + ‖g‖) ^ (2 * p - 2)) := by simp
      _ ≤ d * (C * (2 ^ (2 * p - 2) * (1 + ‖g‖ ^ (2 * p - 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one_add_pow_le (norm_nonneg g) _) hC)
            (Nat.cast_nonneg d)
      _ = d * C * 2 ^ (2 * p - 2) * (1 + ‖g‖ ^ (2 * p - 2)) := by ring
  have hterm_le : ∀ j ∈ Finset.range (2 * p - 1),
      (∑ k : Fin n, ∫ g, (A k * Y g ^ j * A k * Y g ^ (2 * p - 2 - j)).trace ∂γ) ≤
        σ ^ 2 * ∫ g, (Y g ^ (2 * p - 2)).trace ∂γ := by
    intro j hj
    have hjle : j ≤ 2 * p - 2 := by
      have := Finset.mem_range.mp hj; omega
    have hint_k : ∀ k : Fin n, Integrable (fun g => (A k * Y g ^ j * A k * Y g ^ (2 * p - 2 - j)).trace) γ := by
      intro k
      obtain ⟨C1, hC1, h1⟩ := abs_gaussMatrixSeries_pow_entry_le A j
      obtain ⟨C2, hC2, h2⟩ := abs_gaussMatrixSeries_pow_entry_le A (2 * p - 2 - j)
      let CM : ℝ := ∑ a : Fin d, ∑ b : Fin d, |A k a b|
      have hcont : Continuous (fun g => (A k * Y g ^ j * A k * Y g ^ (2 * p - 2 - j)).trace) := by
        simp_rw [Matrix.trace, Matrix.diag]
        refine continuous_sum_finset Finset.univ _ fun a _ => ?_
        refine continuous_matrix_mul_entry ?_
          (continuous_matrix_pow_entry (continuous_gaussMatrixSeries_entry A) (2 * p - 2 - j)) a a
        refine continuous_matrix_mul_entry ?_ (fun _ _ => continuous_const)
        exact continuous_matrix_mul_entry (fun _ _ => continuous_const)
          (continuous_matrix_pow_entry (continuous_gaussMatrixSeries_entry A) j)
      refine integrable_of_poly_bound (m := j + (2 * p - 2 - j))
        (C := CM * CM * C1 * C2 * 2 ^ (j + (2 * p - 2 - j))) hcont fun g => ?_
      have hCM : 0 ≤ CM := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have htr : |(A k * Y g ^ j * A k * Y g ^ (2 * p - 2 - j)).trace| ≤
          CM * CM * C1 * C2 * (1 + ‖g‖) ^ (j + (2 * p - 2 - j)) := by
        simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        calc |∑ a : Fin d, ∑ b : Fin d,
                (∑ c : Fin d, (∑ e : Fin d, A k a e * (Y g ^ j) e c) * A k c b) *
                  (Y g ^ (2 * p - 2 - j)) b a|
            ≤ ∑ a : Fin d, ∑ b : Fin d,
                (∑ c : Fin d, (∑ e : Fin d, |A k a e| * |(Y g ^ j) e c|) * |A k c b|) *
                  |(Y g ^ (2 * p - 2 - j)) b a| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun e _ => (abs_mul _ _).le)
          _ ≤ ∑ a : Fin d, ∑ b : Fin d,
                (∑ c : Fin d, (∑ e : Fin d, |A k a e| * (C1 * (1 + ‖g‖) ^ j)) * |A k c b|) *
                  (C2 * (1 + ‖g‖) ^ (2 * p - 2 - j)) := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
              refine mul_le_mul ?_ (h2 g b a) (abs_nonneg _) ?_
              · refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h1 g e c) (abs_nonneg _)
              · exact Finset.sum_nonneg fun c _ => mul_nonneg
                  (Finset.sum_nonneg fun e _ => mul_nonneg (abs_nonneg _)
                    (mul_nonneg hC1 (pow_nonneg (by linarith [norm_nonneg g]) j))) (abs_nonneg _)
          _ = CM * CM * C1 * C2 * (1 + ‖g‖) ^ (j + (2 * p - 2 - j)) := by
              rw [pow_add]
              simp only [CM, ← Finset.sum_mul, ← Finset.mul_sum]
              rw [Finset.sum_comm (f := fun b c => |A k c b|)]
              ring
      calc |(A k * Y g ^ j * A k * Y g ^ (2 * p - 2 - j)).trace|
          ≤ CM * CM * C1 * C2 * (1 + ‖g‖) ^ (j + (2 * p - 2 - j)) := htr
        _ ≤ CM * CM * C1 * C2 * (2 ^ (j + (2 * p - 2 - j)) * (1 + ‖g‖ ^ (j + (2 * p - 2 - j)))) :=
            mul_le_mul_of_nonneg_left (one_add_pow_le (norm_nonneg g) _) (by positivity)
        _ = CM * CM * C1 * C2 * 2 ^ (j + (2 * p - 2 - j)) * (1 + ‖g‖ ^ (j + (2 * p - 2 - j))) := by ring
    rw [← integral_sum_finset γ Finset.univ _ fun k _ => hint_k k, ← integral_const_mul]
    refine integral_mono (integrable_sum_finset γ Finset.univ _ fun k _ => hint_k k)
      (htr_int.const_mul (σ ^ 2)) fun g => ?_
    exact sum_trace_mul_pow_le hA (isHermitian_gaussMatrixSeries hA g) hV hp hjle
  calc ∑ j ∈ Finset.range (2 * p - 1),
          ∑ k : Fin n, ∫ g, (A k * Y g ^ j * A k * Y g ^ (2 * p - 2 - j)).trace ∂γ
      ≤ ∑ _j ∈ Finset.range (2 * p - 1), (σ ^ 2 * ∫ g, (Y g ^ (2 * p - 2)).trace ∂γ) :=
        Finset.sum_le_sum hterm_le
    _ = ((2 * p - 1 : ℕ) : ℝ) * (σ ^ 2 * ∫ g, (Y g ^ (2 * p - 2)).trace ∂γ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * p - 1 : ℝ) * σ ^ 2 * ∫ g, (Y g ^ (2 * p - 2)).trace ∂γ := by
        have hp1 : 1 ≤ 2 * p := by omega
        rw [Nat.cast_sub hp1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_assoc]

/-- **Schatten-$2p$ trace moment closed form** (for all $p \ge 1$):
$$\mathbb{E}[\mathrm{Tr}(Y^{2p})] \le (2p - 1)!!\,\sigma^{2p}\,d.$$ -/
theorem trace_pow_two_mul_le {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).IsHermitian)
    {σ : ℝ} (hV : MatrixLeScalar (matrixVar A) (σ ^ 2)) :
    ∀ p : ℕ, 1 ≤ p →
      (∫ g, (gaussMatrixSeries A g ^ (2 * p)).trace ∂FoML.ToMathlib.stdGaussianPi n) ≤
        ((Nat.doubleFactorial (2 * p - 1) : ℕ) : ℝ) * σ ^ (2 * p) * d
  | 0, hp => by omega
  | 1, _ => by
      have hrec := trace_pow_two_mul_le_rec hA hV (p := 1) le_rfl
      have hbase : (∫ g, (gaussMatrixSeries A g ^ 0).trace ∂FoML.ToMathlib.stdGaussianPi n) = d := by
        simp [pow_zero, Matrix.trace_one, integral_const, probReal_univ]
      rw [show 2 * 1 - 2 = 0 by rfl, hbase] at hrec
      have h1 : (2 * ((1 : ℕ) : ℝ) - 1) = 1 := by norm_num
      rw [h1, one_mul] at hrec
      simpa [Nat.doubleFactorial] using hrec
  | p + 2, _ => by
      have hrec := trace_pow_two_mul_le_rec hA hV (p := p + 2) (by omega)
      have hih := trace_pow_two_mul_le hA hV (p + 1) (by omega)
      have hsub : 2 * (p + 2) - 2 = 2 * (p + 1) := by omega
      rw [hsub] at hrec
      have hcoeff : 0 ≤ (2 * ((p + 2 : ℕ) : ℝ) - 1) * σ ^ 2 :=
        mul_nonneg (by push_cast; linarith) (sq_nonneg σ)
      refine hrec.trans ((mul_le_mul_of_nonneg_left hih hcoeff).trans_eq ?_)
      have hdf : Nat.doubleFactorial (2 * (p + 2) - 1) =
          (2 * (p + 2) - 1) * Nat.doubleFactorial (2 * (p + 1) - 1) := by
        have h1 : 2 * (p + 2) - 1 = (2 * (p + 1) - 1) + 2 := by omega
        rw [h1, Nat.doubleFactorial_add_two]
      rw [hdf, Nat.cast_mul]
      have hsub1 : ((2 * (p + 2) - 1 : ℕ) : ℝ) = 2 * ((p + 2 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * (p + 2))]; push_cast; ring
      rw [hsub1]
      have hpow : σ ^ (2 * (p + 2)) = σ ^ 2 * σ ^ (2 * (p + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; ring

/-- Elementary bound $(2p - 1)!! \le (2p - 1)^p$ for all $p \ge 1$. -/
private lemma doubleFactorial_two_mul_sub_one_le (p : ℕ) (hp : 1 ≤ p) :
    Nat.doubleFactorial (2 * p - 1) ≤ (2 * p - 1) ^ p := by
  induction p with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [Nat.doubleFactorial]
    | succ m =>
      have h1 : 2 * (m + 2) - 1 = (2 * (m + 1) - 1) + 2 := by omega
      rw [h1, Nat.doubleFactorial_add_two]
      have hih := ih (by omega)
      have hmono : (2 * (m + 1) - 1) ^ (m + 1) ≤ (2 * (m + 2) - 1) ^ (m + 1) :=
        Nat.pow_le_pow_left (by omega) (m + 1)
      calc (2 * (m + 1) - 1 + 2) * Nat.doubleFactorial (2 * (m + 1) - 1)
          ≤ (2 * (m + 2) - 1) * (2 * (m + 2) - 1) ^ (m + 1) :=
            Nat.mul_le_mul (by omega) (hih.trans hmono)
        _ = (2 * (m + 2) - 1) ^ (m + 2) := by rw [← pow_succ']

/-- **Schatten-$2p$ root form** (for all $p \ge 1$ and $\sigma \ge 0$):
$$\big(\mathbb{E}[\mathrm{Tr}(Y^{2p})]\big)^{1/(2p)} \le \sqrt{2p - 1}\,\sigma\,d^{1/(2p)}.$$ -/
theorem trace_pow_two_mul_rpow_le {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).IsHermitian)
    {σ : ℝ} (hσ : 0 ≤ σ) (hV : MatrixLeScalar (matrixVar A) (σ ^ 2))
    {p : ℕ} (hp : 1 ≤ p) :
    (∫ g, (gaussMatrixSeries A g ^ (2 * p)).trace ∂FoML.ToMathlib.stdGaussianPi n) ^
        (1 / (2 * (p : ℝ))) ≤
      Real.sqrt (2 * (p : ℝ) - 1) * σ * (d : ℝ) ^ (1 / (2 * (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < 2 * p := by positivity
  have htr_nn : 0 ≤ ∫ g, (gaussMatrixSeries A g ^ (2 * p)).trace ∂FoML.ToMathlib.stdGaussianPi n := by
    refine integral_nonneg fun g => ?_
    rw [trace_pow_spectral (isHermitian_gaussMatrixSeries hA g) (2 * p)]
    exact Finset.sum_nonneg fun a _ => (even_two_mul p).pow_nonneg _
  have h1 := trace_pow_two_mul_le hA hV p hp
  have hdf : ((Nat.doubleFactorial (2 * p - 1) : ℕ) : ℝ) ≤ (2 * (p : ℝ) - 1) ^ p := by
    have hnat := doubleFactorial_two_mul_sub_one_le p hp
    have hcast : ((Nat.doubleFactorial (2 * p - 1) : ℕ) : ℝ) ≤ (((2 * p - 1) ^ p : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    refine hcast.trans_eq ?_
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * p), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have h2 : (∫ g, (gaussMatrixSeries A g ^ (2 * p)).trace ∂FoML.ToMathlib.stdGaussianPi n) ≤
      (2 * (p : ℝ) - 1) ^ p * σ ^ (2 * p) * d :=
    h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdf (pow_nonneg hσ _))
      (Nat.cast_nonneg d))
  have hpow := rpow_le_rpow htr_nn h2 (by positivity : (0 : ℝ) ≤ 1 / (2 * p))
  refine hpow.trans_eq ?_
  have h2p1_nn : 0 ≤ 2 * (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
    linarith
  rw [mul_rpow (mul_nonneg (pow_nonneg h2p1_nn p) (pow_nonneg hσ (2 * p))) (Nat.cast_nonneg d),
    mul_rpow (pow_nonneg h2p1_nn p) (pow_nonneg hσ (2 * p))]
  congr 1
  congr 1
  · rw [← rpow_natCast, ← rpow_mul h2p1_nn, Real.sqrt_eq_rpow]
    congr 1; field_simp [hp_pos.ne']
  · rw [← rpow_natCast, ← rpow_mul hσ]
    have hexp : ((2 * p : ℕ) : ℝ) * (1 / (2 * (p : ℝ))) = 1 := by
      push_cast; field_simp [hp_pos.ne']
    rw [hexp, rpow_one]

end MainTheorems

section Corollaries

/-- Hermitian dilation of a $d_1 \times d_2$ matrix $B$ into a $(d_1 + d_2) \times (d_1 + d_2)$
symmetric matrix $\begin{pmatrix} 0 & B \\ B^\top & 0 \end{pmatrix}$. -/
def hermitianDilation {d₁ d₂ : ℕ} (B : Matrix (Fin d₁) (Fin d₂) ℝ) :
    Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 B Bᵀ 0)

lemma isHermitian_hermitianDilation {d₁ d₂ : ℕ} (B : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (hermitianDilation B).IsHermitian := by
  unfold hermitianDilation Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, transpose_reindex, fromBlocks_transpose]
  simp [transpose_zero, transpose_transpose]

/-- **Rectangular / non-symmetric dilation corollary**:
for arbitrary deterministic $d_1 \times d_2$ real matrices $B_1, \dots, B_n$ with
$\sum_k B_k B_k^\top \preceq \sigma_{\mathrm{rect}}^2 I_{d_1}$ and
$\sum_k B_k^\top B_k \preceq \sigma_{\mathrm{rect}}^2 I_{d_2}$,
and $Z(g) = \sum_{k=1}^n g_k B_k$,
$$\mathbb{E}[\mathrm{Tr}((Z^\top Z)^p)] \le \frac{1}{2}(2p - 1)!!\,\sigma_{\mathrm{rect}}^{2p}\,(d_1 + d_2).$$ -/
theorem rect_trace_pow_le {n d₁ d₂ : ℕ}
    (B : Fin n → Matrix (Fin d₁) (Fin d₂) ℝ) {σ : ℝ}
    (hV₁ : MatrixLeScalar (∑ k : Fin n, B k * (B k)ᵀ) (σ ^ 2))
    (hV₂ : MatrixLeScalar (∑ k : Fin n, (B k)ᵀ * B k) (σ ^ 2))
    {p : ℕ} (hp : 1 ≤ p) :
    let Z : (Fin n → ℝ) → Matrix (Fin d₁) (Fin d₂) ℝ := fun g => ∑ k : Fin n, g k • B k
    (∫ g, (((Z g)ᵀ * Z g) ^ p).trace ∂FoML.ToMathlib.stdGaussianPi n) ≤
      (1 / 2 : ℝ) * ((Nat.doubleFactorial (2 * p - 1) : ℕ) : ℝ) * σ ^ (2 * p) * (d₁ + d₂) := by
  intro Z
  let A : Fin n → Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ := fun k => hermitianDilation (B k)
  have hA : ∀ k, (A k).IsHermitian := fun k => isHermitian_hermitianDilation (B k)
  have hreindex_mul : ∀ (M N : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ),
      Matrix.reindex finSumFinEquiv finSumFinEquiv M * Matrix.reindex finSumFinEquiv finSumFinEquiv N =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (M * N) := fun M N => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← finSumFinEquiv.sum_comp]
    simp
  have htrace_reindex : ∀ (M : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ),
      (Matrix.reindex finSumFinEquiv finSumFinEquiv M).trace = M.trace := fun M => by
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← finSumFinEquiv.sum_comp]
    simp
  have htrace_fromBlocks : ∀ (P : Matrix (Fin d₁) (Fin d₁) ℝ) (Q : Matrix (Fin d₂) (Fin d₂) ℝ),
      (Matrix.fromBlocks P 0 0 Q).trace = P.trace + Q.trace := fun P Q => by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  -- Variance of dilation is block-diagonal `diag(∑ B_k B_kᵀ, ∑ B_kᵀ B_k)`
  have hV_dil : MatrixLeScalar (matrixVar A) (σ ^ 2) := by
    intro v
    let e := finSumFinEquiv (m := d₁) (n := d₂)
    let v₁ : Fin d₁ → ℝ := fun i => v (e (Sum.inl i))
    let v₂ : Fin d₂ → ℝ := fun j => v (e (Sum.inr j))
    have hA2 : ∀ k, A k * A k = Matrix.reindex e e
        (Matrix.fromBlocks (B k * (B k)ᵀ) 0 0 ((B k)ᵀ * B k)) := by
      intro k
      dsimp only [A, hermitianDilation, e]
      rw [hreindex_mul, fromBlocks_multiply]
      simp
    have hV_eq : matrixVar A = Matrix.reindex e e
        (Matrix.fromBlocks (∑ k, B k * (B k)ᵀ) 0 0 (∑ k, (B k)ᵀ * B k)) := by
      unfold matrixVar
      simp_rw [hA2]
      ext i j
      obtain ⟨a, rfl⟩ := e.surjective i
      obtain ⟨b, rfl⟩ := e.surjective j
      cases a <;> cases b <;> simp [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hV_eq]
    have hquad : dotProduct v ((Matrix.reindex e e
          (Matrix.fromBlocks (∑ k, B k * (B k)ᵀ) 0 0 (∑ k, (B k)ᵀ * B k))).mulVec v) =
        dotProduct v₁ ((∑ k, B k * (B k)ᵀ).mulVec v₁) +
        dotProduct v₂ ((∑ k, (B k)ᵀ * B k).mulVec v₂) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← e.sum_comp, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [← e.sum_comp, Fintype.sum_sum_type]
        simp [v₁]
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [← e.sum_comp, Fintype.sum_sum_type]
        simp [v₂]
    have hnorm : dotProduct v v = dotProduct v₁ v₁ + dotProduct v₂ v₂ := by
      simp only [dotProduct]
      rw [← e.sum_comp, Fintype.sum_sum_type]
    rw [hquad, hnorm, mul_add]
    exact add_le_add (hV₁ v₁) (hV₂ v₂)
  -- `Tr((Y g)^(2p)) = 2 * Tr(((Z g)ᵀ * Z g)^p)`
  have htr_dil : ∀ g : Fin n → ℝ,
      (gaussMatrixSeries A g ^ (2 * p)).trace = 2 * (((Z g)ᵀ * Z g) ^ p).trace := by
    intro g
    have hY_eq : gaussMatrixSeries A g =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 (Z g) (Z g)ᵀ 0) := by
      unfold gaussMatrixSeries
      dsimp [A, hermitianDilation, Z]
      ext i j
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
      cases a <;> cases b <;>
        simp [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.transpose_sum]
    have hY2 : gaussMatrixSeries A g ^ 2 =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (Z g * (Z g)ᵀ) 0 0 ((Z g)ᵀ * Z g)) := by
      rw [sq, hY_eq, hreindex_mul, fromBlocks_multiply]
      simp
    have hY2p : gaussMatrixSeries A g ^ (2 * p) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks ((Z g * (Z g)ᵀ) ^ p) 0 0 (((Z g)ᵀ * Z g) ^ p)) := by
      rw [pow_mul, hY2]
      clear hp
      induction p with
      | zero =>
        simp only [pow_zero]
        ext i j
        obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
        obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
        cases a <;> cases b <;>
          simp [Matrix.reindex_apply, Matrix.one_apply, Fin.ext_iff] <;>
          omega
      | succ k ih =>
        rw [pow_succ, ih, hreindex_mul, fromBlocks_multiply]
        simp [pow_succ]
    rw [hY2p, htrace_reindex, htrace_fromBlocks]
    have htr_eq : ((Z g * (Z g)ᵀ) ^ p).trace = (((Z g)ᵀ * Z g) ^ p).trace := by
      cases p with
      | zero => omega
      | succ k =>
        have hshift : ∀ m : ℕ, (Z g * (Z g)ᵀ) ^ (m + 1) = Z g * ((Z g)ᵀ * Z g) ^ m * (Z g)ᵀ := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, ihm, pow_succ]
            simp only [Matrix.mul_assoc]
        rw [hshift k, Matrix.trace_mul_comm (Z g * ((Z g)ᵀ * Z g) ^ k) (Z g)ᵀ, ← Matrix.mul_assoc, pow_succ']
    rw [htr_eq]; ring
  have hmain := trace_pow_two_mul_le hA hV_dil p hp
  simp_rw [htr_dil, integral_const_mul] at hmain
  rw [Nat.cast_add] at hmain
  linarith

/-- Spectral / operator norm of a symmetric matrix $M$: $\max_a |\lambda_a|$ (0 when $d = 0$). -/
def symOpNorm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) : ℝ :=
  if h : 0 < d then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun a : Fin d => |hM.eigenvalues a|)
  else 0

lemma symOpNorm_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    0 ≤ symOpNorm hM := by
  unfold symOpNorm
  split_ifs with h
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun a : Fin d => |hM.eigenvalues a|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- For every $p \ge 1$, `symOpNorm hM ^ (2 * p) ≤ (M ^ (2 * p)).trace`. -/
lemma symOpNorm_pow_two_mul_le_trace {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {p : ℕ} (hp : 1 ≤ p) :
    (symOpNorm hM) ^ (2 * p) ≤ (M ^ (2 * p)).trace := by
  unfold symOpNorm
  split_ifs with h
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun i : Fin d => |hM.eigenvalues i|)
    rw [ha, trace_pow_spectral hM (2 * p), (even_two_mul p).pow_abs]
    exact Finset.single_le_sum (fun i _ => (even_two_mul p).pow_nonneg _) (Finset.mem_univ a)
  · rw [zero_pow (by omega), trace_pow_spectral hM (2 * p)]
    exact Finset.sum_nonneg fun i _ => (even_two_mul p).pow_nonneg _

/-- Upper bound `(M ^ (2 * p)).trace ≤ d * (symOpNorm hM) ^ (2 * p)`. -/
private lemma trace_le_mul_symOpNorm_pow {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (p : ℕ) :
    (M ^ (2 * p)).trace ≤ d * (symOpNorm hM) ^ (2 * p) := by
  rw [trace_pow_spectral hM (2 * p)]
  by_cases hd : 0 < d
  · calc ∑ a : Fin d, (hM.eigenvalues a) ^ (2 * p)
        ≤ ∑ _a : Fin d, (symOpNorm hM) ^ (2 * p) := Finset.sum_le_sum fun a _ => by
          rw [← (even_two_mul p).pow_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ (2 * p)
          simp only [symOpNorm, hd, ↓reduceDIte]
          exact Finset.le_sup' (f := fun i : Fin d => |hM.eigenvalues i|) (Finset.mem_univ a)
      _ = d * (symOpNorm hM) ^ (2 * p) := by simp
  · have hd0 : d = 0 := by omega
    subst hd0; simp

/-- **Expected operator-norm bound** for Gaussian matrix series ($d \ge 1$):
for symmetric $A_1, \dots, A_n \in M_d(\mathbb{R})$ with $\sum_k A_k^2 \preceq \sigma^2 I_d$
($\sigma \ge 0$),
$$\mathbb{E}[\|Y\|_{\mathrm{op}}] \le 3\sqrt{\log(2d)}\,\sigma.$$ -/
theorem expected_symOpNorm_le {n d : ℕ} (hd : 1 ≤ d)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).IsHermitian)
    {σ : ℝ} (hσ : 0 ≤ σ) (hV : MatrixLeScalar (matrixVar A) (σ ^ 2)) :
    (∫ g, symOpNorm (isHermitian_gaussMatrixSeries hA g) ∂FoML.ToMathlib.stdGaussianPi n) ≤
      3 * Real.sqrt (Real.log (2 * d)) * σ := by
  let γ := FoML.ToMathlib.stdGaussianPi n
  let Y := gaussMatrixSeries A
  let f : (Fin n → ℝ) → ℝ := fun g => symOpNorm (isHermitian_gaussMatrixSeries hA g)
  have hf_nn : ∀ g, 0 ≤ f g := fun g => symOpNorm_nonneg _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  -- Measurability of `f` as the pointwise limit of `(Tr(Y g ^ (2 * (k + 1)))) ^ (1 / (2 * (k + 1)))`
  have mf : Measurable f := by
    let fk : ℕ → (Fin n → ℝ) → ℝ := fun k g =>
      ((Y g ^ (2 * (k + 1))).trace) ^ (1 / (2 * ((k + 1 : ℕ) : ℝ)))
    have mfk : ∀ k, Measurable (fk k) := fun k => by
      refine Continuous.measurable ?_
      have htr_cont : Continuous (fun g => (Y g ^ (2 * (k + 1))).trace) := by
        simp_rw [Matrix.trace, Matrix.diag]
        exact continuous_sum_finset Finset.univ _ fun a _ =>
          continuous_matrix_pow_entry (continuous_gaussMatrixSeries_entry A) (2 * (k + 1)) a a
      exact htr_cont.rpow_const fun _ => Or.inr (by positivity)
    refine measurable_of_tendsto_metrizable mfk (tendsto_pi_nhds.mpr fun g => ?_)
    have hlow : ∀ k : ℕ, f g ≤ fk k g := fun k => by
      have h1 := symOpNorm_pow_two_mul_le_trace (isHermitian_gaussMatrixSeries hA g) (p := k + 1) (by omega)
      have h2 := rpow_le_rpow (pow_nonneg (hf_nn g) _) h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)))
      refine Eq.trans_le ?_ h2
      rw [← rpow_natCast, ← rpow_mul (hf_nn g)]
      have hexp : ((2 * (k + 1) : ℕ) : ℝ) * (1 / (2 * ((k + 1 : ℕ) : ℝ))) = 1 := by
        push_cast; field_simp
      rw [hexp, rpow_one]
    have hhigh : ∀ k : ℕ, fk k g ≤ (d : ℝ) ^ (1 / (2 * ((k + 1 : ℕ) : ℝ))) * f g := fun k => by
      have h1 := trace_le_mul_symOpNorm_pow (isHermitian_gaussMatrixSeries hA g) (k + 1)
      have htr_nn : 0 ≤ (Y g ^ (2 * (k + 1))).trace := by
        rw [trace_pow_spectral (isHermitian_gaussMatrixSeries hA g) (2 * (k + 1))]
        exact Finset.sum_nonneg fun a _ => (even_two_mul (k + 1)).pow_nonneg _
      have h2 := rpow_le_rpow htr_nn h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)))
      refine h2.trans_eq ?_
      rw [mul_rpow hd_pos.le (pow_nonneg (hf_nn g) _), ← rpow_natCast, ← rpow_mul (hf_nn g)]
      have hexp : ((2 * (k + 1) : ℕ) : ℝ) * (1 / (2 * ((k + 1 : ℕ) : ℝ))) = 1 := by
        push_cast; field_simp
      rw [hexp, rpow_one]
    have hlim_d : Filter.Tendsto (fun k : ℕ => (d : ℝ) ^ (1 / (2 * ((k + 1 : ℕ) : ℝ))) * f g)
        Filter.atTop (nhds (f g)) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun k : ℕ => (2 : ℝ) * ((k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num)
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
        exact tendsto_const_nhds.div_atTop h1
      have hrpow : Filter.Tendsto (fun k : ℕ => (d : ℝ) ^ (1 / (2 * ((k + 1 : ℕ) : ℝ))))
          Filter.atTop (nhds ((d : ℝ) ^ (0 : ℝ))) :=
        (continuousAt_const_rpow hd_pos.ne').tendsto.comp h0
      simpa [rpow_zero] using hrpow.mul_const (f g)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_d hlow hhigh
  -- Choose `p = max 1 ⌈log (2 * d)⌉₊`
  let p : ℕ := max 1 ⌈Real.log (2 * d)⌉₊
  have hp : 1 ≤ p := le_max_left 1 _
  have hp_pos : (0 : ℝ) < 2 * p := by positivity
  -- Integrability of `g ↦ (Y g ^ (2 * p)).trace`, `f ^ (2 * p)`, and `f`
  have htr_int : ∀ m : ℕ, Integrable (fun g => (Y g ^ (2 * m)).trace) γ := fun m => by
    obtain ⟨C, hC, hbound⟩ := abs_gaussMatrixSeries_pow_entry_le A (2 * m)
    have hcont : Continuous (fun g => (Y g ^ (2 * m)).trace) := by
      simp_rw [Matrix.trace, Matrix.diag]
      exact continuous_sum_finset Finset.univ _ fun a _ =>
        continuous_matrix_pow_entry (continuous_gaussMatrixSeries_entry A) (2 * m) a a
    refine integrable_of_poly_bound (m := 2 * m) (C := d * C * 2 ^ (2 * m)) hcont fun g => ?_
    simp_rw [Matrix.trace, Matrix.diag]
    calc |∑ a : Fin d, (Y g ^ (2 * m)) a a|
        ≤ ∑ a : Fin d, |(Y g ^ (2 * m)) a a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin d, C * (1 + ‖g‖) ^ (2 * m) := Finset.sum_le_sum fun a _ => hbound g a a
      _ = d * (C * (1 + ‖g‖) ^ (2 * m)) := by simp
      _ ≤ d * (C * (2 ^ (2 * m) * (1 + ‖g‖ ^ (2 * m)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one_add_pow_le (norm_nonneg g) _) hC) hd_pos.le
      _ = d * C * 2 ^ (2 * m) * (1 + ‖g‖ ^ (2 * m)) := by ring
  have hfp_int : Integrable (fun g => (f g) ^ (2 * p)) γ := by
    refine (htr_int p).mono' (mf.pow_const (2 * p)).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hf_nn g) _)]
    exact symOpNorm_pow_two_mul_le_trace (isHermitian_gaussMatrixSeries hA g) hp
  have hf_int : Integrable f γ := by
    refine ((integrable_const (1 : ℝ)).add (htr_int 1)).mono' mf.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (hf_nn g)]
    have hsq : (f g) ^ 2 ≤ (Y g ^ 2).trace :=
      symOpNorm_pow_two_mul_le_trace (isHermitian_gaussMatrixSeries hA g) (p := 1) le_rfl
    have h1 : f g ≤ 1 + (f g) ^ 2 := by nlinarith [sq_nonneg (f g - 1)]
    show f g ≤ 1 + (Y g ^ (2 * 1)).trace
    rw [mul_one]
    linarith
  -- Jensen: `(∫ f dγ) ^ (2 * p) ≤ ∫ f ^ (2 * p) dγ ≤ ∫ Tr(Y ^ (2 * p)) dγ`
  have hjensen : (∫ g, f g ∂γ) ^ (2 * p) ≤ ∫ g, (Y g ^ (2 * p)).trace ∂γ := by
    have hj := ConvexOn.map_integral_le (f := f) (convexOn_pow (2 * p))
      (continuous_pow (2 * p)).continuousOn isClosed_Ici
      (ae_of_all _ hf_nn) hf_int hfp_int
    exact hj.trans (integral_mono hfp_int (htr_int p) fun g =>
      symOpNorm_pow_two_mul_le_trace (isHermitian_gaussMatrixSeries hA g) hp)
  have hf_le_rpow : (∫ g, f g ∂γ) ≤
      (∫ g, (Y g ^ (2 * p)).trace ∂γ) ^ (1 / (2 * (p : ℝ))) := by
    have h1 := rpow_le_rpow (pow_nonneg (integral_nonneg hf_nn) (2 * p)) hjensen
      (by positivity : (0 : ℝ) ≤ 1 / (2 * (p : ℝ)))
    refine Eq.trans_le ?_ h1
    rw [← rpow_natCast, ← rpow_mul (integral_nonneg hf_nn)]
    have hexp : ((2 * p : ℕ) : ℝ) * (1 / (2 * (p : ℝ))) = 1 := by
      push_cast; field_simp
    rw [hexp, rpow_one]
  -- Apply `trace_pow_two_mul_rpow_le`
  have hrpow := trace_pow_two_mul_rpow_le hA hσ hV hp
  -- Bound `sqrt (2 * p - 1) * d ^ (1 / (2 * p)) ≤ 3 * sqrt (log (2 * d))`
  have hlog_pos : 0 < Real.log (2 * d) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    linarith
  have hconst : Real.sqrt (2 * (p : ℝ) - 1) * (d : ℝ) ^ (1 / (2 * (p : ℝ))) ≤
      3 * Real.sqrt (Real.log (2 * d)) := by
    by_cases hp1 : p = 1
    · -- `p = 1` implies `log (2 * d) ≤ 1`, hence `d = 1`
      have hd1 : d = 1 := by
        by_contra hne
        have hd2 : 2 ≤ d := by omega
        have hlog_gt1 : 1 < Real.log (2 * d) := by
          rw [Real.lt_log_iff_exp_lt (by positivity)]
          have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd2
          linarith [Real.exp_one_lt_d9]
        have hceil2 : 2 ≤ ⌈Real.log (2 * d)⌉₊ := by
          have : (1 : ℕ) < ⌈Real.log (2 * d)⌉₊ := Nat.lt_ceil.mpr (by simpa using hlog_gt1)
          omega
        have : 2 ≤ p := hceil2.trans (le_max_right 1 _)
        omega
      subst hd1
      rw [hp1]
      simp only [Nat.cast_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one, one_rpow, mul_one]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have hsq : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          linarith [Real.exp_one_lt_d9]
        exact le_of_sq_le_sq hsq (by norm_num)
      have hsq : (1 : ℝ) ^ 2 ≤ (3 * Real.sqrt (Real.log 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    · have hp2 : 2 ≤ p := by omega
      have hceil_eq : p = ⌈Real.log (2 * d)⌉₊ := by
        have hlt : 1 < ⌈Real.log (2 * d)⌉₊ := by
          by_contra hle
          have : max 1 ⌈Real.log (2 * d)⌉₊ = 1 := max_eq_left (by omega)
          omega
        exact max_eq_right (by omega)
      have hlog_gt1 : 1 < Real.log (2 * d) := by
        have : (1 : ℕ) < ⌈Real.log (2 * d)⌉₊ := by omega
        exact by simpa using Nat.lt_ceil.mp this
      have hp_lt : (p : ℝ) < Real.log (2 * d) + 1 := by
        rw [hceil_eq]
        exact Nat.ceil_lt_add_one hlog_pos.le
      have h2p1_le : 2 * (p : ℝ) - 1 ≤ 3 * Real.log (2 * d) := by linarith
      have hd_le_exp : (d : ℝ) ^ (1 / (2 * (p : ℝ))) ≤ Real.exp (1 / 2) := by
        rw [rpow_def_of_pos hd_pos, Real.exp_le_exp]
        have hlog_le : Real.log d ≤ Real.log (2 * d) := Real.log_le_log hd_pos (by linarith)
        have hceil_le : Real.log (2 * d) ≤ p := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
        rw [mul_one_div, div_le_iff₀ hp_pos]
        linarith
      have hexp_le : Real.exp (1 / 2) ≤ Real.sqrt 3 := by
        have hsq : (Real.exp (1 / 2)) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
          rw [← Real.exp_nat_mul, Real.sq_sqrt (by norm_num)]
          norm_num
          linarith [Real.exp_one_lt_d9]
        exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
      calc Real.sqrt (2 * (p : ℝ) - 1) * (d : ℝ) ^ (1 / (2 * (p : ℝ)))
          ≤ Real.sqrt (3 * Real.log (2 * d)) * Real.exp (1 / 2) :=
            mul_le_mul (Real.sqrt_le_sqrt h2p1_le) hd_le_exp (rpow_nonneg hd_pos.le _) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (3 * Real.log (2 * d)) * Real.sqrt 3 :=
            mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)
        _ = 3 * Real.sqrt (Real.log (2 * d)) := by
            rw [Real.sqrt_mul (by norm_num), mul_comm (Real.sqrt 3), mul_assoc,
              Real.mul_self_sqrt (by norm_num), mul_comm]
  calc (∫ g, f g ∂γ)
      ≤ (∫ g, (Y g ^ (2 * p)).trace ∂γ) ^ (1 / (2 * (p : ℝ))) := hf_le_rpow
    _ ≤ Real.sqrt (2 * (p : ℝ) - 1) * σ * (d : ℝ) ^ (1 / (2 * (p : ℝ))) := hrpow
    _ = (Real.sqrt (2 * (p : ℝ) - 1) * (d : ℝ) ^ (1 / (2 * (p : ℝ)))) * σ := by ring
    _ ≤ 3 * Real.sqrt (Real.log (2 * d)) * σ := mul_le_mul_of_nonneg_right hconst hσ

end Corollaries

end SchattenGaussianIBP
