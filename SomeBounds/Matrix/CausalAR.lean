import Mathlib

/-!
# Finite covariance matrices of a stationary causal AR(d)

The companion matrix controls the decay of the moving-average coefficients.
The covariance quadratic form is the squared norm of convolution with those
coefficients, scaled by the innovation variance. The finite AR filter inverts
that convolution. Applying the same filter to covariance columns gives the
Yule–Walker equations used for precision and prediction.
-/

open Matrix Finset
open scoped RealInnerProductSpace

noncomputable section

namespace CausalAR

variable {d n : ℕ}

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

def op (M : Matrix (Fin n) (Fin n) ℝ) : V n →L[ℝ] V n :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) M

def idist (a b : ℕ) := (a - b) + (b - a)

def VanishFar (x : Fin n → ℝ) (c : ℕ) : Prop :=
  ∀ k : Fin n, k.val + c < n → x k = 0

def Banded (M : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) : Prop :=
  ∀ i k : Fin n, d < idist i.val k.val → M i k = 0

-- Keep the name of the causality predicate in the original AR statements.
set_option linter.dupNamespace false in
/-- The lag polynomial has no zero in the closed unit disk. -/
def CausalAR (φ : Fin d → ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - ∑ k : Fin d, (φ k : ℂ) * z ^ (k.val + 1) ≠ 0

/-- Maximum reciprocal root modulus, with value zero for a constant polynomial. -/
def recipRootMax (φ : Fin d → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ z : ℂ, 1 - ∑ k : Fin d, (φ k : ℂ) * z ^ (k.val + 1) = 0 ∧ r = ‖z‖⁻¹}

private lemma root_lt_one {φ : Fin d → ℝ} (hc : CausalAR φ) {z : ℂ}
    (hz : 1 - ∑ k : Fin d, (φ k : ℂ) * z ^ (k.val + 1) = 0) : ‖z‖⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (lt_of_not_ge fun h ↦ hc z h hz)

/-- Causality puts the largest reciprocal root modulus strictly below one. -/
theorem recipRootMax_bounds {φ : Fin d → ℝ} (hc : CausalAR φ) :
    0 ≤ recipRootMax φ ∧ recipRootMax φ < 1 := by
  let q : Polynomial ℂ := 1 - ∑ k : Fin d, Polynomial.C (φ k : ℂ) * Polynomial.X ^ (k.val + 1)
  have heval (z : ℂ) : q.eval z = 1 - ∑ k : Fin d, (φ k : ℂ) * z ^ (k.val + 1) := by
    simp [q, Polynomial.eval_finsetSum]
  have hq : q ≠ 0 := by
    intro h
    exact hc 0 (by simp) (by rw [← heval, h, Polynomial.eval_zero])
  unfold recipRootMax
  set T := {r : ℝ | ∃ z : ℂ, 1 - ∑ k : Fin d, (φ k : ℂ) * z ^ (k.val + 1) = 0 ∧ r = ‖z‖⁻¹}
  have ht : T.Finite := by
    refine ((Polynomial.finite_setOfPred_isRoot hq).image (fun z ↦ ‖z‖⁻¹)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, show q.IsRoot z from (heval z).trans hz, rfl⟩
  rcases T.eq_empty_or_nonempty with he | hn
  · rw [he, Real.sSup_empty]
    exact ⟨le_rfl, one_pos⟩
  obtain ⟨z, hz, hsup⟩ := hn.csSup_mem ht
  rw [hsup]
  exact ⟨by positivity, root_lt_one hc hz⟩

variable [NeZero d]

def companion (φ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i k ↦ if i = 0 then φ k else if i.val = k.val + 1 then 1 else 0

/-- Impulse response at lag `k`. -/
def maCoef (φ : Fin d → ℝ) (k : ℕ) : ℝ := (companion φ ^ k) 0 0

/-- Stationary autocovariance at lag `h` for innovation variance `σξ2`. -/
def arAutocov (φ : Fin d → ℝ) (σξ2 : ℝ) (h : ℕ) : ℝ :=
  σξ2 * ∑' k, maCoef φ k * maCoef φ (k + h)

/-- Covariance matrix of `n` consecutive observations. -/
def arCov (φ : Fin d → ℝ) (σξ2 : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ arAutocov φ σξ2 (idist i.val k.val)

/-- Covariances of those observations with the average over the next `ne` periods. -/
def arCross (φ : Fin d → ℝ) (σξ2 : ℝ) (ne n : ℕ) : V n :=
  WithLp.toLp 2 fun i : Fin n ↦ (ne : ℝ)⁻¹ * ∑ s : Fin ne, arAutocov φ σξ2 (n + s.val - i.val)

variable {φ : Fin d → ℝ} {σξ2 : ℝ}

/-! ## Decay from the companion matrix -/

private def complexCompanion (φ : Fin d → ℝ) :=
  (companion φ).map Complex.ofRealHom

/-- Below the first row the eigenvector equation fixes every entry from its
predecessor. The first row then gives the lag polynomial at the reciprocal. -/
private lemma eigen_root {z : ℂ} (hz : z ∈ spectrum ℂ (complexCompanion φ)) (hne : z ≠ 0) :
    1 - ∑ j : Fin d, (φ j : ℂ) * (z⁻¹) ^ (j.val + 1) = 0 := by
  rw [← AlgEquiv.spectrum_eq (R := ℂ) (Matrix.toLinAlgEquiv' (n := Fin d) (R := ℂ)),
      ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have row (i : Fin d) : ∑ j, (companion φ i j : ℂ) * v j = z * v i :=
    congrFun hv.apply_eq_smul i
  have coord (i : Fin d) : v i = (z⁻¹) ^ i.val * v 0 := by
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => simp
    | succ i ih =>
      let k : Fin d := ⟨i, by omega⟩
      have hr := row ⟨i + 1, hi⟩
      have hn : (⟨i + 1, hi⟩ : Fin d) ≠ 0 := by simp
      have hk (j : Fin d) : i + 1 = j.val + 1 ↔ k = j := by simp [k, Fin.ext_iff]
      simp only [companion, ite_eq_right hn, hk, apply_ite Complex.ofReal, Complex.ofReal_one,
        Complex.ofReal_zero, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at hr
      change v k = z * v ⟨i + 1, hi⟩ at hr
      rw [← inv_mul_cancel_left₀ hne (v ⟨i + 1, hi⟩), ← hr, show v k = _ from ih k.isLt,
        pow_succ', mul_assoc]
  have hv0 : v 0 ≠ 0 := by
    intro h
    exact hv.2 (funext fun i ↦ by rw [coord, h, mul_zero]; rfl)
  have h0 := row 0
  simp only [companion, ite_true] at h0
  apply mul_right_cancel₀ hv0
  rw [zero_mul, sub_mul, one_mul, sum_mul]
  apply sub_eq_zero.mpr
  calc
    v 0 = z⁻¹ * ∑ j, (φ j : ℂ) * v j := by rw [h0, inv_mul_cancel_left₀ hne]
    _ = _ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun j _ ↦ by rw [coord j, pow_succ]; ring

open scoped Matrix.Norms.Operator in
/-- Gelfand's formula gives a bound at every rate above the reciprocal root
maximum, including when roots are repeated. -/
theorem maCoef_decay (hc : CausalAR φ) {ρ : ℝ} (hr : recipRootMax φ < ρ) :
    ∃ C > 0, ∀ k, |maCoef φ k| ≤ C * ρ ^ k := by
  let A := complexCompanion φ
  obtain ⟨z, hz, he⟩ := spectrum.exists_nnNorm_eq_spectralRadius A
  have hrad : gelfandRadius A = ‖z‖ := by
    rw [spectrum.spectralRadius_eq_gelfandRadius] at he
    simpa [ENNReal.toReal_ofReal (gelfandRadius_nonneg A)] using (congrArg ENNReal.toReal he).symm
  have hle : ‖z‖ ≤ recipRootMax φ := by
    by_cases h : z = 0
    · simpa [h] using (recipRootMax_bounds hc).1
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact (root_lt_one hc hw).le
    · exact ⟨z⁻¹, eigen_root hz h, by simp⟩
  have hlt : gelfandRadius A < ρ := hrad.trans_lt (hle.trans_lt hr)
  obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hlt
  refine ⟨C, hC, fun k ↦ le_trans ?_ (hpow k)⟩
  have hentry := Matrix.norm_apply_le_linfty_opNorm (A ^ k) 0 0
  simpa only [A, complexCompanion, ← Matrix.map_pow, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.norm_real, Real.norm_eq_abs, maCoef] using hentry

/-- Causality makes the moving-average coefficients absolutely summable. -/
theorem maCoef_summable (hc : CausalAR φ) : Summable (fun k ↦ |maCoef φ k|) := by
  obtain ⟨ρ, hr, h1⟩ := exists_between (recipRootMax_bounds hc).2
  obtain ⟨C, _, hC⟩ := maCoef_decay hc hr
  have h0 := (recipRootMax_bounds hc).1.trans hr.le
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hC
    ((summable_geometric_of_lt_one h0 h1).mul_left C)

private lemma product_bound {C ρ : ℝ} (hC : 0 < C) (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hb : ∀ k, |maCoef φ k| ≤ C * ρ ^ k) (h k : ℕ) :
    ‖maCoef φ k * maCoef φ (k + h)‖ ≤ |maCoef φ k| * (C * ρ ^ h) := by
  rw [Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (hb _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h0 h1.le (Nat.le_add_left _ _)) hC.le)

private lemma product_summable (hc : CausalAR φ) (h : ℕ) :
    Summable (fun k ↦ maCoef φ k * maCoef φ (k + h)) := by
  obtain ⟨ρ, hr, h1⟩ := exists_between (recipRootMax_bounds hc).2
  obtain ⟨C, hC, hb⟩ := maCoef_decay hc hr
  exact .of_norm_bounded ((maCoef_summable hc).mul_right (C * ρ ^ h))
    (product_bound hC ((recipRootMax_bounds hc).1.trans hr.le) h1 hb h)

/-- Geometric autocovariance decay at every rate strictly between the
reciprocal root maximum and one. -/
theorem decay (hc : CausalAR φ) (hs : 0 < σξ2) (ρ : ℝ)
    (hr : recipRootMax φ < ρ) (h1 : ρ < 1) :
    ∃ C₀ : ℝ, ∀ h : ℕ, |arAutocov φ σξ2 h| ≤ σξ2 * C₀ * ρ ^ h := by
  obtain ⟨C, hC, hb⟩ := maCoef_decay hc hr
  refine ⟨(∑' k, |maCoef φ k|) * C, fun h ↦ ?_⟩
  rw [arAutocov, abs_mul, abs_of_pos hs, mul_assoc σξ2, mul_assoc _ C, ← tsum_mul_right]
  apply mul_le_mul_of_nonneg_left _ hs.le
  have hp := (product_summable hc h).norm
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hp).trans (hp.tsum_le_tsum
    (product_bound hC ((recipRootMax_bounds hc).1.trans hr.le) h1 hb h)
    ((maCoef_summable hc).mul_right _))

/-! ## The moving-average recursion and the Yule–Walker equations -/

/-- Delay a one-sided sequence by `i`, filling the initial entries with zero. -/
private def delay (a : ℕ → ℝ) (i m : ℕ) : ℝ :=
  if i ≤ m then a (m - i) else 0

private lemma first_column (φ : Fin d → ℝ) (m : ℕ) (i : Fin d) :
    (companion φ ^ m) i 0 = delay (maCoef φ) i.val m := by
  induction m generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    have h : i.val ≤ 0 ↔ i = 0 := by rw [Fin.ext_iff, Fin.val_zero, Nat.le_zero]
    simp [delay, h, maCoef]
  | succ m ih =>
    by_cases h : i = 0
    · subst i
      simp [delay, maCoef]
    obtain ⟨a, ha⟩ := i
    cases a with
    | zero => exact (h rfl).elim
    | succ a =>
      let k : Fin d := ⟨a, by omega⟩
      have hk (j : Fin d) : a + 1 = j.val + 1 ↔ k = j := by simp [k, Fin.ext_iff]
      rw [pow_succ', Matrix.mul_apply]
      simp only [companion, ite_eq_right h, hk, ite_mul, one_mul, zero_mul,
        sum_ite_eq, mem_univ, ite_true]
      exact (ih k).trans (by simp [delay, k])

private lemma ma_zero (φ : Fin d → ℝ) : maCoef φ 0 = 1 := by simp [maCoef]

private lemma ma_rec (φ : Fin d → ℝ) (m : ℕ) :
    maCoef φ m = (if m = 0 then 1 else 0) +
      ∑ j, φ j * delay (maCoef φ) (j.val + 1) m := by
  cases m with
  | zero => simp [ma_zero, delay]
  | succ m =>
    rw [maCoef, pow_succ', Matrix.mul_apply]
    simp only [first_column, Nat.succ_ne_zero, ite_false, zero_add]
    exact sum_congr rfl fun j _ ↦ by simp [companion, delay]

private lemma hasSum_delay {a : ℕ → ℝ} {s : ℝ} (ha : HasSum a s) (i : ℕ) :
    HasSum (delay a i) s := by
  rw [← hasSum_nat_add_iff' i, sum_eq_zero (fun j hj ↦
    show delay a i j = 0 by simp [delay, not_le.mpr (mem_range.mp hj)]), sub_zero]
  simpa [delay] using ha

private lemma idist_comm (i j : ℕ) : idist i j = idist j i := Nat.add_comm _ _

/-- Autocovariances are the inner products of delayed impulse responses
multiplied by the innovation variance. -/
private lemma cov_hasSum (hc : CausalAR φ) (σξ2 : ℝ) (i j : ℕ) :
    HasSum (fun m ↦ σξ2 * (delay (maCoef φ) i m * delay (maCoef φ) j m))
      (arAutocov φ σξ2 (idist i j)) := by
  wlog h : j ≤ i generalizing i j
  · rw [idist_comm]
    simpa only [mul_comm (delay (maCoef φ) j _)] using this j i (le_of_not_ge h)
  have e : idist i j = i - j := by unfold idist; omega
  rw [e, arAutocov]
  apply HasSum.mul_left
  have hd := hasSum_delay (product_summable hc (i - j)).hasSum i
  refine hd.congr_fun fun m ↦ ?_
  by_cases hi : i ≤ m
  · simp [delay, hi, h.trans hi, show m - i + (i - j) = m - j by omega]
  · simp [delay, hi]

/-- The innovation contributes only at lag zero. -/
theorem yuleWalker (hc : CausalAR φ) (σξ2 : ℝ) (h : ℕ) :
    arAutocov φ σξ2 h = (if h = 0 then σξ2 else 0) +
      ∑ j, φ j * arAutocov φ σξ2 (idist h (j.val + 1)) := by
  have lhs := cov_hasSum hc σξ2 h 0
  rw [show idist h 0 = h by simp [idist]] at lhs
  have rhs := (hasSum_ite_eq (0 : ℕ) (if h = 0 then σξ2 else 0)).add
    (hasSum_sum (s := univ) fun j _ ↦ (cov_hasSum hc σξ2 h (j.val + 1)).mul_left (φ j))
  refine lhs.unique (rhs.congr_fun fun m ↦ ?_)
  have e : delay (maCoef φ) 0 m = maCoef φ m := by simp [delay]
  rw [e, ma_rec φ m, mul_add, mul_add]
  congr 1
  · by_cases hm : m = 0
    · subst m
      simp [delay, ma_zero]
    · simp [hm]
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring

/-! ## Uniform bounds for the covariance quadratic form -/

private def response (φ : Fin d → ℝ) (x : V n) (m : ℕ) :=
  ∑ i : Fin n, x i * delay (maCoef φ) i.val m

private lemma quadratic (M : Matrix (Fin n) (Fin n) ℝ) (x : V n) :
    ⟪x, op M x⟫ = ∑ i, x i * ∑ j, M i j * x j := by
  simp only [PiLp.inner_apply, Real.inner_apply]
  rfl

/-- Expanding a finite linear combination of the impulse responses gives
exactly the covariance quadratic form, including the infinite tail. -/
private lemma energy (hc : CausalAR φ) (σξ2 : ℝ) (x : V n) :
    HasSum (fun m ↦ σξ2 * response φ x m ^ 2) ⟪x, op (arCov φ σξ2 n) x⟫ := by
  rw [quadratic]
  have ht := hasSum_sum (s := univ) fun i : Fin n ↦ fun _ ↦
    (hasSum_sum (s := univ) fun j : Fin n ↦ fun _ ↦
      (cov_hasSum hc σξ2 i.val j.val).mul_right (x j)).mul_left (x i)
  refine ht.congr_fun fun m ↦ ?_
  rw [response, sq, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- Cauchy–Schwarz with the absolute filter coefficients as weights. -/
private lemma filter_sq {ι : Type*} [Fintype ι] (w f : ι → ℝ) :
    (∑ i, w i * f i) ^ 2 ≤ (∑ i, |w i|) * ∑ i, |w i| * f i ^ 2 := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ ↦ abs_nonneg _)
    (fun i _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun i _ ↦ ?_
  rw [mul_pow, ← mul_assoc, ← sq, sq_abs]

private lemma delay_sum_le (hc : CausalAR φ) (n m : ℕ) :
    ∑ i : Fin n, |delay (maCoef φ) i.val m| ≤ ∑' k, |maCoef φ k| := by
  let s := univ.filter (fun i : Fin n ↦ i.val ≤ m)
  have hi : Set.InjOn (fun i : Fin n ↦ m - i.val) s := by
    intro i hi j hj he
    have hi' := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    exact Fin.ext (by dsimp at he; omega)
  refine le_trans (b := ∑ k ∈ s.image (fun i ↦ m - i.val), |maCoef φ k|) ?_
    ((maCoef_summable hc).sum_le_tsum _ (fun _ _ ↦ abs_nonneg _))
  rw [sum_image hi]
  unfold s
  rw [sum_filter]
  exact le_of_eq (sum_congr rfl fun i _ ↦ by simp [delay, apply_ite abs])

/-- At each time, the coefficients of the contributing inputs form a subset
of the MA sequence. Summing the weighted Cauchy–Schwarz bound over time
counts each input with total weight equal to the absolute sum of that sequence. -/
private lemma energy_upper (hc : CausalAR φ) (x : V n) :
    ⟪x, op (arCov φ 1 n) x⟫ ≤ (∑' k, |maCoef φ k|) ^ 2 * ‖x‖ ^ 2 := by
  let L := ∑' k, |maCoef φ k|
  have hs (i : Fin n) : HasSum (fun m ↦ |delay (maCoef φ) i.val m|) L := by
    refine (hasSum_delay (maCoef_summable hc).hasSum i.val).congr_fun fun m ↦ ?_
    simp [delay, apply_ite abs]
  have ht := (hasSum_sum (s := univ) fun i _ ↦ (hs i).mul_right (x i ^ 2)).mul_left L
  rw [← Finset.mul_sum, ← mul_assoc, ← sq, ← EuclideanSpace.real_norm_sq_eq] at ht
  refine hasSum_le (fun m ↦ ?_) (energy hc 1 x) ht
  rw [one_mul, response]
  simp_rw [mul_comm (x _) (delay _ _ _)]
  exact (filter_sq (fun i : Fin n ↦ delay (maCoef φ) i.val m) x.ofLp).trans
    (mul_le_mul_of_nonneg_right (delay_sum_le hc n m)
      (sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))

/-- Extend a finite input by zero. -/
private def input (x : V n) (m : ℕ) := if h : m < n then x ⟨m, h⟩ else 0

private lemma input_energy (x : V n) : HasSum (fun m ↦ input x m ^ 2) (‖x‖ ^ 2) := by
  have h : ∑ m ∈ range n, input x m ^ 2 = ‖x‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ input x m ^ 2), EuclideanSpace.real_norm_sq_eq]
    simp [input]
  rw [← h]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by simp [input, mem_range.not.mp hm]

private lemma delay_response (φ : Fin d → ℝ) (x : V n) (k m : ℕ) :
    delay (response φ x) k m = ∑ i, x i * delay (maCoef φ) (i.val + k) m := by
  by_cases h : k ≤ m
  · rw [delay, ite_eq_left h, response]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [delay, show i.val ≤ m - k ↔ i.val + k ≤ m by omega,
      show m - k - i.val = m - (i.val + k) by omega]
  · rw [delay, ite_eq_right h]
    exact (sum_eq_zero fun i _ ↦ by simp [delay, show ¬ i.val + k ≤ m by omega]).symm

private lemma delay_rec (φ : Fin d → ℝ) (i m : ℕ) :
    delay (maCoef φ) i m - ∑ j, φ j * delay (maCoef φ) (i + (j.val + 1)) m =
      if m = i then 1 else 0 := by
  by_cases hi : i ≤ m
  · rw [delay, ite_eq_left hi, ma_rec]
    simp only [show m - i = 0 ↔ m = i by omega]
    apply sub_eq_iff_eq_add.mpr
    congr 1
    exact sum_congr rfl fun j _ ↦ by
      simp only [delay, show j.val + 1 ≤ m - i ↔ i + (j.val + 1) ≤ m by omega, Nat.sub_sub]
  · rw [delay, ite_eq_right hi, sum_eq_zero, sub_zero, ite_eq_right (by omega : m ≠ i)]
    exact fun j _ ↦ by simp [delay, show ¬ i + (j.val + 1) ≤ m by omega]

/-- Applying the AR filter to the response recovers the input at every time. -/
private lemma recover (φ : Fin d → ℝ) (x : V n) (m : ℕ) :
    response φ x m - ∑ j, φ j * delay (response φ x) (j.val + 1) m = input x m := by
  simp_rw [delay_response, Finset.mul_sum]
  rw [response, sum_comm (f := fun j i ↦ φ j * (x i *
    delay (maCoef φ) (i.val + (j.val + 1)) m)), ← sum_sub_distrib]
  calc
    _ = ∑ i : Fin n, x i * (if m = i.val then 1 else 0) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← delay_rec φ, mul_sub, Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
    _ = input x m := by
      by_cases hm : m < n
      · rw [sum_eq_single (⟨m, hm⟩ : Fin n)]
        · simp [input, hm]
        · intro j _ hj
          simp [show m ≠ j.val from fun e ↦ hj (Fin.ext e.symm)]
        · simp
      · rw [sum_eq_zero, input, dite_eq_right hm]
        exact fun i _ ↦ by simp [show m ≠ i.val by omega]

/-- Use the same inequality for the inverse filter. Its coefficient at lag
zero is one and its remaining coefficients are the negatives of the AR coefficients. -/
private lemma energy_lower (hc : CausalAR φ) (x : V n) :
    ‖x‖ ^ 2 ≤ (1 + ∑ j, |φ j|) ^ 2 * ⟪x, op (arCov φ 1 n) x⟫ := by
  let a := response φ x
  let E := ⟪x, op (arCov φ 1 n) x⟫
  have ha : HasSum (fun m ↦ a m ^ 2) E := by simpa only [one_mul] using energy hc 1 x
  have hd (j : Fin d) : HasSum (fun m ↦ delay a (j.val + 1) m ^ 2) E := by
    refine (hasSum_delay ha (j.val + 1)).congr_fun fun m ↦ ?_
    simp [delay, ite_pow]
  have ht := (ha.add (hasSum_sum (s := univ) fun j _ ↦ (hd j).mul_left |φ j|)).mul_left
    (1 + ∑ j, |φ j|)
  rw [← Finset.sum_mul, ← one_add_mul, ← mul_assoc, ← sq] at ht
  refine hasSum_le (fun m ↦ ?_) (input_energy x) ht
  rw [← recover φ]
  simpa [Fintype.sum_option, sub_eq_add_neg, a] using
    filter_sq (fun j : Option (Fin d) ↦ j.elim 1 fun k ↦ -φ k)
      (fun j ↦ j.elim (a m) fun k ↦ delay a (k.val + 1) m)

/-- Uniform lower and upper eigenvalue bounds from the absolute sums of
the AR and MA coefficients, respectively. -/
theorem spectral (hc : CausalAR φ) (hs : 0 < σξ2) :
    ∃ fmin fmax : ℝ, 0 < fmin ∧ fmin ≤ fmax ∧ ∀ (n : ℕ) (x : V n),
      2 * Real.pi * fmin * ‖x‖ ^ 2 ≤ ⟪x, op (arCov φ σξ2 n) x⟫ ∧
      ⟪x, op (arCov φ σξ2 n) x⟫ ≤ 2 * Real.pi * fmax * ‖x‖ ^ 2 := by
  let K := (1 + ∑ j, |φ j|) ^ 2
  let L := (∑' k, |maCoef φ k|) ^ 2
  have hK : 1 ≤ K := one_le_pow₀ (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hL : 1 ≤ L := by
    apply one_le_pow₀
    simpa only [ma_zero, abs_one] using (maCoef_summable hc).le_tsum 0 (fun _ _ ↦ abs_nonneg _)
  have hK0 : 0 < K := one_pos.trans_le hK
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨σξ2 / K / (2 * Real.pi), σξ2 * L / (2 * Real.pi), by positivity,
    div_le_div_of_nonneg_right ((div_le_self hs.le hK).trans (le_mul_of_one_le_right hs.le hL))
      hp.le, fun n x ↦ ?_⟩
  have hE : ⟪x, op (arCov φ σξ2 n) x⟫ = σξ2 * ⟪x, op (arCov φ 1 n) x⟫ := by
    apply (energy hc σξ2 x).unique
    simpa only [one_mul] using (energy hc 1 x).mul_left σξ2
  rw [mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne', hE]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hK0, mul_assoc, mul_comm _ K]
    exact mul_le_mul_of_nonneg_left (energy_lower hc x) hs.le
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (energy_upper hc x) hs.le

private lemma cov_symm (φ : Fin d → ℝ) (σξ2 : ℝ) (n : ℕ) : (arCov φ σξ2 n).IsSymm := by
  ext i j
  exact congrArg (arAutocov φ σξ2) (idist_comm j.val i.val)

/-- Every finite covariance matrix is positive definite. -/
theorem arCov_posDef (hc : CausalAR φ) (hs : 0 < σξ2) (n : ℕ) :
    (arCov φ σξ2 n).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (cov_symm _ _ _)) ?_
  intro v hv
  let x : V n := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  obtain ⟨c, _, hc0, _, hb⟩ := spectral hc hs
  have hp := (show 0 < 2 * Real.pi * c * ‖x‖ ^ 2 by positivity).trans_le (hb n x).1
  rw [quadratic] at hp
  rw [star_trivial]
  exact hp

/-- The average of any positive number of consecutive observations has
positive variance. -/
theorem σe2_pos (hc : CausalAR φ) (hs : 0 < σξ2) {ne : ℕ} (hne : 1 ≤ ne) :
    0 < ((ne : ℝ) ^ 2)⁻¹ * ∑ i : Fin ne, ∑ j : Fin ne,
      arAutocov φ σξ2 ((i.val - j.val) + (j.val - i.val)) := by
  have hu : (fun _ : Fin ne ↦ (1 : ℝ)) ≠ 0 := fun h ↦
    one_ne_zero (congrFun h ⟨0, hne⟩)
  have hp := (arCov_posDef hc hs ne).dotProduct_mulVec_pos hu
  apply mul_pos (by positivity)
  simpa [dotProduct, Matrix.mulVec, arCov, idist] using hp

/-! ## Precision and prediction -/

/-- Multiply a covariance column at time `t` by row `i` of the precision
matrix. For `t < n` this selects an entry of the identity. For `t ≥ n` it
gives the weight on observation `i` in the linear predictor of time `t`. -/
private def weight (φ : Fin d → ℝ) (σξ2 : ℝ) (i : Fin n) (t : ℕ) :=
  ∑ l : Fin n, (arCov φ σξ2 n)⁻¹ i l * arAutocov φ σξ2 (idist l.val t)

private lemma weight_past (hc : CausalAR φ) (hs : 0 < σξ2) (i : Fin n)
    {t : ℕ} (ht : t < n) (hne : i.val ≠ t) : weight φ σξ2 i t = 0 := by
  let S := arCov φ σξ2 n
  have hu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp (arCov_posDef hc hs n).isUnit
  change (S⁻¹ * S) i ⟨t, ht⟩ = 0
  rw [S.nonsing_inv_mul hu, Matrix.one_apply, ite_eq_right (fun h ↦ hne (congrArg Fin.val h))]

/-- If row `i` of the precision matrix vanishes after `t`, Yule–Walker applies
to every remaining term. Only column `t` can contribute the innovation variance. -/
private lemma weight_rec (hc : CausalAR φ) (σξ2 : ℝ) (i : Fin n) (t : ℕ) (ht : d ≤ t)
    (hz : ∀ l : Fin n, t < l.val → (arCov φ σξ2 n)⁻¹ i l = 0) :
    weight φ σξ2 i t =
      (∑ l : Fin n, if t = l.val then (arCov φ σξ2 n)⁻¹ i l * σξ2 else 0) +
      ∑ j, φ j * weight φ σξ2 i (t - (j.val + 1)) := by
  let P := (arCov φ σξ2 n)⁻¹
  have swap : (∑ j, φ j * weight φ σξ2 i (t - (j.val + 1))) =
      ∑ l : Fin n, ∑ j, φ j * (P i l * arAutocov φ σξ2 (idist l.val (t - (j.val + 1)))) := by
    simp only [weight, Finset.mul_sum]
    exact sum_comm
  rw [swap, ← sum_add_distrib, weight]
  refine sum_congr rfl fun l _ ↦ ?_
  rcases le_or_gt l.val t with hl | hl
  · rw [show idist l.val t = t - l.val by unfold idist; omega, yuleWalker hc, mul_add,
      Finset.mul_sum]
    congr 1
    · simp only [show t - l.val = 0 ↔ t = l.val by omega, mul_ite, mul_zero]
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [show idist (t - l.val) (j.val + 1) = idist l.val (t - (j.val + 1)) by
        unfold idist; omega]
      exact mul_left_comm _ _ _
  · simp [P, hz l hl, hl.ne]

/-- Work backwards along a precision row. When `k > i + d`, the identity matrix
gives zero for the current and all `d` previous weights. This leaves only
the precision entry at `k` times the innovation variance. -/
private lemma upper_zero (hc : CausalAR φ) (hs : 0 < σξ2) (i k : Fin n)
    (h : i.val + d < k.val) : (arCov φ σξ2 n)⁻¹ i k = 0 := by
  induction k using (measure fun k : Fin n ↦ n - k.val).wf.induction with
  | h k ih =>
    have hr := weight_rec hc σξ2 i k.val (by omega) fun l hl ↦
      ih l (show n - l.val < n - k.val by omega) (by omega)
    have prev (j : Fin d) : weight φ σξ2 i (k.val - (j.val + 1)) = 0 :=
      weight_past hc hs i (by omega) (by omega)
    simp only [weight_past hc hs i k.isLt (by omega), prev, mul_zero, sum_const_zero,
      add_zero, ← Fin.ext_iff, sum_ite_eq, mem_univ, ite_true] at hr
    exact (mul_eq_zero.mp hr.symm).resolve_right hs.ne'

/-- The precision matrix has bandwidth at most the AR order. -/
theorem banded (hc : CausalAR φ) (hs : 0 < σξ2) (n : ℕ) : Banded (arCov φ σξ2 n)⁻¹ d := by
  intro i k h
  unfold idist at h
  by_cases hik : i.val + d < k.val
  · exact upper_zero hc hs i k hik
  · rw [(cov_symm φ σξ2 n).inv.apply k i]
    exact upper_zero hc hs k i (by omega)

/-- Work forward for a row outside the final `d` observations. Past weights
after `i` are zero, and future weights satisfy the homogeneous AR recursion. -/
private lemma weight_zero (hc : CausalAR φ) (hs : 0 < σξ2) (i : Fin n)
    (hi : i.val + d < n) (t : ℕ) (ht : i.val < t) : weight φ σξ2 i t = 0 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases hn : t < n
    · exact weight_past hc hs i hn ht.ne
    rw [weight_rec hc σξ2 i t (by omega) (fun l hl ↦ by omega)]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : ℝ))
    · exact sum_eq_zero fun l _ ↦ ite_eq_right (by omega)
    · exact sum_eq_zero fun j _ ↦ by rw [ih _ (by omega) (by omega), mul_zero]

/-- The best linear predictor of the post-period average uses only the last
`d` observations. -/
theorem markov (hc : CausalAR φ) (hs : 0 < σξ2) (ne n : ℕ) :
    VanishFar (fun i ↦ (op (arCov φ σξ2 n)⁻¹ (arCross φ σξ2 ne n)) i) d := by
  intro i hi
  change ∑ l : Fin n, (arCov φ σξ2 n)⁻¹ i l *
    ((ne : ℝ)⁻¹ * ∑ s : Fin ne, arAutocov φ σξ2 (n + s.val - l.val)) = 0
  calc
    _ = (ne : ℝ)⁻¹ * ∑ s : Fin ne, weight φ σξ2 i (n + s.val) := by
      simp only [weight, Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ ↦ sum_congr rfl fun l _ ↦ ?_
      rw [show idist l.val (n + s.val) = n + s.val - l.val by unfold idist; omega]
      exact mul_left_comm _ _ _
    _ = 0 := by
      rw [sum_eq_zero (fun s _ ↦ weight_zero hc hs i hi (n + s.val) (by omega)), mul_zero]

/-! ## The five finite-sample conclusions -/

/-- Covariance bounds and prediction properties for the given AR model. -/
structure ARFacts (φ : Fin d → ℝ) (σξ2 : ℝ) (ne : ℕ) : Prop where
  spectral : ∃ fmin fmax : ℝ, 0 < fmin ∧ fmin ≤ fmax ∧ ∀ (n : ℕ) (x : V n),
    2 * Real.pi * fmin * ‖x‖ ^ 2 ≤ ⟪x, op (arCov φ σξ2 n) x⟫ ∧
      ⟪x, op (arCov φ σξ2 n) x⟫ ≤ 2 * Real.pi * fmax * ‖x‖ ^ 2
  σe2_pos : 0 < ((ne : ℝ) ^ 2)⁻¹ * ∑ i : Fin ne, ∑ j : Fin ne,
    arAutocov φ σξ2 (idist i.val j.val)
  banded : ∀ n, d ≤ n → Banded (arCov φ σξ2 n)⁻¹ d
  decay : ∀ ρ : ℝ, recipRootMax φ < ρ → ρ < 1 → ∃ C₀ : ℝ, ∀ h : ℕ,
    |arAutocov φ σξ2 h| ≤ σξ2 * C₀ * ρ ^ h
  markov : ∀ n, d ≤ n →
    VanishFar (fun i ↦ (op (arCov φ σξ2 n)⁻¹ (arCross φ σξ2 ne n)) i) d

/-- All five properties hold for a causal AR process with positive innovation
variance and a nonempty post-period window. -/
theorem arFacts (hc : CausalAR φ) (hs : 0 < σξ2) {ne : ℕ} (hne : 1 ≤ ne) :
    ARFacts φ σξ2 ne where
  spectral := spectral hc hs
  σe2_pos := σe2_pos hc hs hne
  banded n _ := banded hc hs n
  decay := decay hc hs
  markov n _ := markov hc hs ne n

/-- A client may declare its own five-field record, as in `Decoupling.ARFacts`.
Lean checks the constructor at the call site against the expected record type. -/
theorem arFactsPremise (φ : Fin d → ℝ) (σξ2 : ℝ) (ne : ℕ) {P : Prop}
    (pack : ARFacts φ σξ2 ne → P := by
      rintro ⟨spec, pos, band, decay', pred⟩
      exact ⟨spec, pos, band, decay', pred⟩) :
    CausalAR φ → 0 < σξ2 → 1 ≤ ne → P :=
  fun hc hs hne ↦ pack (arFacts hc hs hne)

end CausalAR
