module

public import SomeBounds.Decoupling.Supremum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Dudley entropy-integral and Gamma-function bounds for sign polynomials (Item 12)

Proves the entropy-integral and Gamma-function bounds for
Giné (1997), Theorems 4.1–4.2 (pp. 34–35; de la Peña–Giné §5.1):
1. `dudley_integral_chain` / `dudley_integral_supremum`:
   `𝔼 sup_t |Z_t - Z_{t₀}| ≤ 6 · 2^{m/2} · maxConstant m · ∫_0^D (log (2 N(δ)))^{m/2} dδ`.
2. `polynomial_entropy_integral_integrable_and_le`:
   under polynomial covering `N(δ) ≤ K (D / δ)^v`, proves integrability automatically and
   evaluates the change of variables `u = log (D / δ)` into
   `D · 2^{max(s-1, 0)} · ((log (2K))^s + v^s · Γ(s + 1))` with `s = m / 2`.
3. `polynomial_gamma_chain` / `polynomial_gamma_supremum`: combines (1) and (2) directly
   without requiring any integrability hypothesis from the caller.
-/

open Finset MeasureTheory Set Filter Topology
open scoped Classical BigOperators
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.FiniteOrder

variable {I K : Type*} [Fintype I] {m : ℕ} {D : ℝ}

/-- Canonical minimum covering number of the sign-polynomial class `Z` at radius `δ`. -/
def minCover (Z : K → (I → Bool) → ℝ) (δ : ℝ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ covered Z δ n}

lemma minCover_pos {Z : K → (I → Bool) → ℝ} {δ : ℝ}
    (h : ∃ n, 0 < n ∧ covered Z δ n) : 0 < minCover Z δ :=
  (Nat.sInf_mem (show {n : ℕ | 0 < n ∧ covered Z δ n}.Nonempty from h)).1

lemma minCover_covered {Z : K → (I → Bool) → ℝ} {δ : ℝ}
    (h : ∃ n, 0 < n ∧ covered Z δ n) : covered Z δ (minCover Z δ) :=
  (Nat.sInf_mem (show {n : ℕ | 0 < n ∧ covered Z δ n}.Nonempty from h)).2

lemma minCover_le {Z : K → (I → Bool) → ℝ} {δ : ℝ} {n : ℕ}
    (hn : 0 < n) (hc : covered Z δ n) : minCover Z δ ≤ n :=
  Nat.sInf_le ⟨hn, hc⟩

lemma covered_mono {Z : K → (I → Bool) → ℝ} {δ₁ δ₂ : ℝ} {n : ℕ}
    (hδ : δ₁ ≤ δ₂) (hc : covered Z δ₁ n) : covered Z δ₂ n := by
  obtain ⟨t, ht, hdist⟩ := hc
  exact ⟨t, ht, fun u => by
    obtain ⟨v, hv, hdu⟩ := hdist u
    exact ⟨v, hv, hdu.trans hδ⟩⟩

lemma minCover_antitoneOn {Z : K → (I → Bool) → ℝ} {s : Set ℝ}
    (hfin : ∀ δ ∈ s, ∃ n, 0 < n ∧ covered Z δ n) : AntitoneOn (minCover Z) s := by
  intro δ₁ h₁ δ₂ h₂ hle
  exact minCover_le (minCover_pos (hfin δ₁ h₁)) (covered_mono hle (minCover_covered (hfin δ₁ h₁)))

private lemma height_le_maxConstant_log (m : ℕ) {M : ℕ} (hM : 0 < M) :
    Real.exp 1 * height m M ≤ maxConstant m * (Real.log (2 * (M : ℝ))) ^ ((m : ℝ) / 2) := by
  have hn : (0 : ℝ) < M := by exact_mod_cast hM
  have ht : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have h1 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [maxConstant, mul_assoc, Real.log_mul (by norm_num) hn.ne',
    ← Real.mul_rpow (inv_nonneg.mpr h1.le) (add_nonneg h1.le ht)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (add_nonneg zero_le_one ht)
    ((le_inv_mul_iff₀ h1).mpr ?_) (by positivity)) (Real.exp_pos _).le
  nlinarith

private lemma log_pair_le_two_mul_log {N₁ N₂ : ℕ} (h₁ : 0 < N₁) (h₂ : 0 < N₂) (hle : N₂ ≤ N₁) :
    Real.log (2 * ((N₁ * N₂ : ℕ) : ℝ)) ≤ 2 * Real.log (2 * (N₁ : ℝ)) := by
  have h1 : (0 : ℝ) < N₁ := by exact_mod_cast h₁
  have h2 : (0 : ℝ) < N₂ := by exact_mod_cast h₂
  have hle' : (N₂ : ℝ) ≤ N₁ := by exact_mod_cast hle
  have hmul : 2 * ((N₁ * N₂ : ℕ) : ℝ) ≤ (2 * (N₁ : ℝ)) ^ 2 := by
    rw [Nat.cast_mul]; nlinarith
  calc
    Real.log (2 * ((N₁ * N₂ : ℕ) : ℝ))
        ≤ Real.log ((2 * (N₁ : ℝ)) ^ 2) :=
          Real.log_le_log (by positivity) hmul
    _ = 2 * Real.log (2 * (N₁ : ℝ)) := by
          rw [Real.log_pow]; norm_num

private lemma log_two_nat_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ Real.log (2 * (n : ℝ)) := by
  have h : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact Real.log_nonneg h

/-- Discrete dyadic chaining sum bounded by the Dudley entropy integral. -/
lemma dyadic_sum_le_dudley_integral {N : ℝ → ℕ} (hD : 0 < D)
    (hN_pos : ∀ δ ∈ Ioc 0 D, 0 < N δ) (hN_anti : AntitoneOn N (Ioc 0 D))
    (hint : IntervalIntegrable (fun δ => (Real.log (2 * (N δ : ℝ))) ^ ((m : ℝ) / 2)) volume 0 D)
    (n : ℕ) :
    let Nseq : ℕ → ℕ := fun k => Nat.casesOn k 1 (fun j => N (mesh D (j + 1)))
    (∑ k ∈ range n, Real.exp 1 * height m (Nseq (k + 1) * Nseq k) *
      (mesh D (k + 1) + mesh D k)) ≤
      6 * (2 : ℝ) ^ ((m : ℝ) / 2) * maxConstant m *
        ∫ δ in (0 : ℝ)..D, (Real.log (2 * (N δ : ℝ))) ^ ((m : ℝ) / 2) := by
  intro Nseq
  let g : ℝ → ℝ := fun δ => (Real.log (2 * (N δ : ℝ))) ^ ((m : ℝ) / 2)
  have hg_nn (δ : ℝ) (hδ : δ ∈ Ioc 0 D) : 0 ≤ g δ :=
    Real.rpow_nonneg (log_two_nat_nonneg (hN_pos δ hδ)) _
  have hmesh_mem (j : ℕ) (hj : 1 ≤ j) : mesh D j ∈ Ioc 0 D := by
    refine ⟨by unfold mesh; positivity, ?_⟩
    have hpow : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold mesh; nlinarith
  have hmesh_le (k : ℕ) : mesh D (k + 2) ≤ mesh D (k + 1) := by
    unfold mesh; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
  have hmesh_le1 (k : ℕ) : mesh D (k + 1) ≤ mesh D 1 := by
    unfold mesh
    have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_left hpow hD.le
  have hstep (k : ℕ) :
      Real.exp 1 * height m (Nseq (k + 1) * Nseq k) * (mesh D (k + 1) + mesh D k) ≤
        6 * (2 : ℝ) ^ ((m : ℝ) / 2) * maxConstant m *
          ∫ δ in mesh D (k + 2)..mesh D (k + 1), g δ := by
    have hN1 : 0 < Nseq (k + 1) := hN_pos _ (hmesh_mem (k + 1) (by omega))
    have hN0 : 0 < Nseq k := by
      cases k with
      | zero => simp [Nseq]
      | succ j => exact hN_pos _ (hmesh_mem (j + 1) (by omega))
    have hle : Nseq k ≤ Nseq (k + 1) := by
      cases k with
      | zero => exact hN1
      | succ j =>
        exact hN_anti (hmesh_mem (j + 2) (by omega)) (hmesh_mem (j + 1) (by omega)) (hmesh_le j)
    have hpair_rpow :
        (Real.log (2 * ((Nseq (k + 1) * Nseq k : ℕ) : ℝ))) ^ ((m : ℝ) / 2) ≤
          (2 : ℝ) ^ ((m : ℝ) / 2) * g (mesh D (k + 1)) := by
      rw [← Real.mul_rpow (by norm_num) (log_two_nat_nonneg hN1)]
      exact Real.rpow_le_rpow (log_two_nat_nonneg (Nat.mul_pos hN1 hN0))
        (log_pair_le_two_mul_log hN1 hN0 hle) (by positivity)
    have hdist : mesh D (k + 1) + mesh D k = 6 * (mesh D (k + 1) - mesh D (k + 2)) := by
      unfold mesh; rw [pow_succ _ (k + 1), pow_succ _ k]; ring
    have hsub : uIcc (mesh D (k + 2)) (mesh D (k + 1)) ⊆ Ioc 0 D := by
      rw [uIcc_of_le (hmesh_le k)]
      intro δ ⟨h1, h2⟩
      exact ⟨lt_of_lt_of_le (hmesh_mem (k + 2) (by omega)).1 h1,
        h2.trans (hmesh_mem (k + 1) (by omega)).2⟩
    have hg_int : IntervalIntegrable g volume (mesh D (k + 2)) (mesh D (k + 1)) :=
      hint.mono_set (by
        rw [uIcc_of_le (hmesh_le k), uIcc_of_le hD.le]
        intro δ hδ
        have h' := hsub (by rwa [uIcc_of_le (hmesh_le k)])
        exact ⟨h'.1.le, h'.2⟩)
    have hconst_le :
        g (mesh D (k + 1)) * (mesh D (k + 1) - mesh D (k + 2)) ≤
          ∫ δ in mesh D (k + 2)..mesh D (k + 1), g δ := by
      have h1 : g (mesh D (k + 1)) * (mesh D (k + 1) - mesh D (k + 2)) =
          ∫ _ in mesh D (k + 2)..mesh D (k + 1), g (mesh D (k + 1)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [h1]
      refine intervalIntegral.integral_mono_on (hmesh_le k) intervalIntegrable_const hg_int ?_
      intro δ hδ
      have hδ_mem : δ ∈ Ioc 0 D := hsub (by rwa [uIcc_of_le (hmesh_le k)])
      have hNle : N (mesh D (k + 1)) ≤ N δ :=
        hN_anti hδ_mem (hmesh_mem (k + 1) (by omega)) hδ.2
      refine Real.rpow_le_rpow (log_two_nat_nonneg hN1) ?_ (by positivity)
      have hN1' : (0 : ℝ) < N (mesh D (k + 1)) := by exact_mod_cast hN1
      exact Real.log_le_log (by linarith) (by
        have : (N (mesh D (k + 1)) : ℝ) ≤ N δ := by exact_mod_cast hNle
        linarith)
    have hmc_nn : 0 ≤ maxConstant m := by
      unfold maxConstant
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    calc
      Real.exp 1 * height m (Nseq (k + 1) * Nseq k) * (mesh D (k + 1) + mesh D k)
          ≤ maxConstant m * (Real.log (2 * ((Nseq (k + 1) * Nseq k : ℕ) : ℝ))) ^ ((m : ℝ) / 2) *
              (mesh D (k + 1) + mesh D k) :=
            mul_le_mul_of_nonneg_right
              (height_le_maxConstant_log m (Nat.mul_pos hN1 hN0)) (by unfold mesh; positivity)
      _ ≤ maxConstant m * ((2 : ℝ) ^ ((m : ℝ) / 2) * g (mesh D (k + 1))) *
            (6 * (mesh D (k + 1) - mesh D (k + 2))) := by
            rw [← hdist]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpair_rpow hmc_nn) (by unfold mesh; positivity)
      _ = 6 * (2 : ℝ) ^ ((m : ℝ) / 2) * maxConstant m *
            (g (mesh D (k + 1)) * (mesh D (k + 1) - mesh D (k + 2))) := by ring
      _ ≤ 6 * (2 : ℝ) ^ ((m : ℝ) / 2) * maxConstant m *
            ∫ δ in mesh D (k + 2)..mesh D (k + 1), g δ :=
            mul_le_mul_of_nonneg_left hconst_le (by positivity)
  have htel :
      (∑ k ∈ range n, ∫ δ in mesh D (k + 2)..mesh D (k + 1), g δ) =
        ∫ δ in mesh D (n + 1)..mesh D 1, g δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, add_comm]
      have hsub (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ D) :
          IntervalIntegrable g volume a b :=
        hint.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hD.le]; exact Icc_subset_Icc ha.le hb)
      exact intervalIntegral.integral_add_adjacent_intervals
        (hsub _ _ (hmesh_mem (n + 2) (by omega)).1 (hmesh_le n) (hmesh_mem (n + 1) (by omega)).2)
        (hsub _ _ (hmesh_mem (n + 1) (by omega)).1 (hmesh_le1 n) (hmesh_mem 1 le_rfl).2)
  have hle_full : ∫ δ in mesh D (n + 1)..mesh D 1, g δ ≤ ∫ δ in (0 : ℝ)..D, g δ := by
    have h0a : (0 : ℝ) ≤ mesh D (n + 1) := (hmesh_mem (n + 1) (by omega)).1.le
    have hab : mesh D (n + 1) ≤ mesh D 1 := hmesh_le1 n
    have hbD : mesh D 1 ≤ D := (hmesh_mem 1 le_rfl).2
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hD.le]
    have hint_Ioc : IntegrableOn g (Ioc 0 D) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hD.le).mp hint
    exact setIntegral_mono_set hint_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hg_nn))
      (Filter.Eventually.of_forall (Ioc_subset_Ioc h0a hbD))
  have hC_nn : 0 ≤ 6 * (2 : ℝ) ^ ((m : ℝ) / 2) * maxConstant m := by
    unfold maxConstant
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  calc
    (∑ k ∈ range n, Real.exp 1 * height m (Nseq (k + 1) * Nseq k) *
        (mesh D (k + 1) + mesh D k))
        ≤ ∑ k ∈ range n, 6 * (2 : ℝ) ^ ((m : ℝ) / 2) * maxConstant m *
            ∫ δ in mesh D (k + 2)..mesh D (k + 1), g δ := sum_le_sum fun k _ => hstep k
    _ = 6 * (2 : ℝ) ^ ((m : ℝ) / 2) * maxConstant m *
          ∑ k ∈ range n, ∫ δ in mesh D (k + 2)..mesh D (k + 1), g δ := (mul_sum _ _ _).symm
    _ = 6 * (2 : ℝ) ^ ((m : ℝ) / 2) * maxConstant m *
          ∫ δ in mesh D (n + 1)..mesh D 1, g δ := by rw [htel]
    _ ≤ 6 * (2 : ℝ) ^ ((m : ℝ) / 2) * maxConstant m *
          ∫ δ in (0 : ℝ)..D, g δ := mul_le_mul_of_nonneg_left hle_full hC_nn

/-- Dudley entropy-integral chaining bound for sign polynomials (Giné 1997, Theorem 4.1, p. 34). -/
theorem dudley_integral_chain (Z : K → (I → Bool) → ℝ) (hd : ∀ u, OrderLE m (Z u))
    (t₀ : K) (hD : 0 ≤ D) (h₀ : ∀ u, distance Z u t₀ ≤ D)
    (N : ℝ → ℕ) (hN_pos : ∀ δ ∈ Ioc 0 D, 0 < N δ) (hN_anti : AntitoneOn N (Ioc 0 D))
    (hcov : ∀ δ ∈ Ioc 0 D, covered Z δ (N δ))
    (hint : IntervalIntegrable (fun δ => (Real.log (2 * (N δ : ℝ))) ^ ((m : ℝ) / 2)) volume 0 D) :
    (𝔼 x, ⨆ u, |Z u x - Z t₀ x|) ≤
      6 * (2 : ℝ) ^ ((m : ℝ) / 2) * maxConstant m *
        ∫ δ in (0 : ℝ)..D, (Real.log (2 * (N δ : ℝ))) ^ ((m : ℝ) / 2) := by
  let : Nonempty K := ⟨t₀⟩
  rcases hD.eq_or_lt with rfl | hDpos
  · simp only [intervalIntegral.integral_same, mul_zero]
    have hzero (u : K) (x : I → Bool) : |Z u x - Z t₀ x| = 0 := by
      have hd0 : distance Z u t₀ = 0 := le_antisymm (h₀ u) (Real.sqrt_nonneg _)
      have hsec0 : second (fun y => Z u y - Z t₀ y) = 0 := by
        have := congrArg (fun a : ℝ => a ^ 2) hd0
        simpa only [distance, Real.sq_sqrt (second_nn _), zero_pow (by norm_num : 2 ≠ 0)] using this
      have hsum0 : (∑ y : I → Bool, (Z u y - Z t₀ y) ^ 2) = 0 := by
        have h := congrArg (fun a : ℝ => (Fintype.card (I → Bool) : ℝ) * a) hsec0
        rw [second, Fintype.card_mul_expect, mul_zero] at h
        exact h
      have hsq0 : (Z u x - Z t₀ x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 x (mem_univ x)
      rw [sq_eq_zero_iff.mp hsq0, abs_zero]
    have hsup (x : I → Bool) : (⨆ u, |Z u x - Z t₀ x|) = 0 := by
      simp_rw [hzero]; exact ciSup_const
    simp [hsup]
  · let Nseq : ℕ → ℕ := fun k => Nat.casesOn k 1 (fun j => N (mesh D (j + 1)))
    have hmesh_mem (k : ℕ) : mesh D (k + 1) ∈ Ioc 0 D := by
      refine ⟨by unfold mesh; positivity, ?_⟩
      have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      unfold mesh; nlinarith
    refine chain_bound Z hd t₀ (mesh D) Nseq (by simpa [mesh]) (by simp [Nseq])
      (fun k => hcov _ (hmesh_mem k)) ?_ (dyadic_sum_le_dudley_integral hDpos hN_pos hN_anti hint)
    unfold mesh
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul D

/-- Dudley entropy-integral bound for the absolute supremum `𝔼 sup_t |Z_t|` (Giné Theorem 4.1). -/
theorem dudley_integral_supremum (Z : K → (I → Bool) → ℝ) (hd : ∀ u, OrderLE m (Z u))
    (t₀ : K) (hD : 0 ≤ D) (h₀ : ∀ u, distance Z u t₀ ≤ D)
    (N : ℝ → ℕ) (hN_pos : ∀ δ ∈ Ioc 0 D, 0 < N δ) (hN_anti : AntitoneOn N (Ioc 0 D))
    (hcov : ∀ δ ∈ Ioc 0 D, covered Z δ (N δ))
    (hint : IntervalIntegrable (fun δ => (Real.log (2 * (N δ : ℝ))) ^ ((m : ℝ) / 2)) volume 0 D) :
    (𝔼 x, ⨆ u, |Z u x|) ≤
      Real.sqrt (second (Z t₀)) +
        6 * (2 : ℝ) ^ ((m : ℝ) / 2) * maxConstant m *
          ∫ δ in (0 : ℝ)..D, (Real.log (2 * (N δ : ℝ))) ^ ((m : ℝ) / 2) := by
  let : Nonempty K := ⟨t₀⟩
  have h1 (x : I → Bool) : (⨆ u, |Z u x|) ≤ |Z t₀ x| + ⨆ u, |Z u x - Z t₀ x| := by
    refine ciSup_le fun u => ?_
    have h := le_ciSup (distance_bound Z t₀ h₀ x) u
    calc
      |Z u x| = |Z t₀ x + (Z u x - Z t₀ x)| := by rw [add_sub_cancel]
      _ ≤ |Z t₀ x| + |Z u x - Z t₀ x| := abs_add_le _ _
      _ ≤ |Z t₀ x| + ⨆ v, |Z v x - Z t₀ x| := add_le_add le_rfl h
  refine (expect_le_expect fun x _ => h1 x).trans ?_
  rw [expect_add_distrib]
  refine add_le_add ?_ (dudley_integral_chain Z hd t₀ hD h₀ N hN_pos hN_anti hcov hint)
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (second_nn _)]
  have h := convex_power (by norm_num : (1 : ℝ) ≤ 2) (fun x => |Z t₀ x|) (fun _ => abs_nonneg _)
  simpa only [second, Real.rpow_two, sq_abs] using h

private lemma add_rpow_le_two_max {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) :
    (a + b) ^ s ≤ (2 : ℝ) ^ max (s - 1) 0 * (a ^ s + b ^ s) := by
  rcases le_or_gt s 1 with hs1 | hs1
  · rw [max_eq_right (by linarith), Real.rpow_zero, one_mul]
    have h := NNReal.rpow_add_le_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hs.le hs1
    exact_mod_cast h
  · rw [max_eq_left (by linarith)]
    have h := Real.rpow_arith_mean_le_arith_mean_rpow (univ : Finset (Fin 2))
      (fun _ => (1 / 2 : ℝ)) ![a, b] (fun _ _ => by norm_num)
      (by simp) (fun i _ => by fin_cases i <;> simpa) hs1.le
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have h1 : (1 / 2 * a + 1 / 2 * b) ^ s = ((a + b) / 2) ^ s := by ring_nf
    rw [h1, Real.div_rpow (add_nonneg ha hb) (by norm_num),
      div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) s)] at h
    calc
      (a + b) ^ s ≤ (1 / 2 * a ^ s + 1 / 2 * b ^ s) * (2 : ℝ) ^ s := h
      _ = ((2 : ℝ) ^ s * (2 : ℝ) ^ (-1 : ℝ)) * (a ^ s + b ^ s) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_one]; ring
      _ = (2 : ℝ) ^ (s - 1) * (a ^ s + b ^ s) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]

private lemma exp_image_Ioi {D : ℝ} (hD : 0 < D) :
    (fun u : ℝ => D * Real.exp (-u)) '' Ioi 0 = Ioo 0 D := by
  ext δ
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mul_pos hD (Real.exp_pos _), by
      have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
      nlinarith⟩
  · rintro ⟨h0, hlt⟩
    refine ⟨Real.log (D / δ), Real.log_pos ((one_lt_div h0).mpr hlt), ?_⟩
    dsimp only
    rw [← Real.log_inv, Real.exp_log (inv_pos.mpr (div_pos hD h0)), inv_div]
    field_simp

private lemma exp_deriv_Ioi (D : ℝ) (u : ℝ) :
    HasDerivWithinAt (fun x : ℝ => D * Real.exp (-x)) (-(D * Real.exp (-u))) (Ioi 0) u := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
  simpa [mul_neg] using (h1.const_mul D).hasDerivWithinAt

private lemma exp_injOn_Ioi {D : ℝ} (hD : 0 < D) :
    InjOn (fun u : ℝ => D * Real.exp (-u)) (Ioi 0) := by
  intro u _ v _ heq
  have h1 : Real.exp (-u) = Real.exp (-v) := mul_left_cancel₀ hD.ne' heq
  linarith [Real.exp_injective h1]

/-- Change-of-variables evaluation of the polynomial covering entropy integral,
proving `IntervalIntegrable` automatically and giving the explicit Gamma bound. -/
theorem polynomial_entropy_integral_integrable_and_le {K v : ℝ} (hm : 0 < m)
    (hD : 0 ≤ D) (hK : 1 ≤ K) (hv : 0 ≤ v)
    {N : ℝ → ℕ} (hN_pos : ∀ δ ∈ Ioc 0 D, 0 < N δ) (hN_anti : AntitoneOn N (Ioc 0 D))
    (hpoly : ∀ δ ∈ Ioc 0 D, (N δ : ℝ) ≤ K * (D / δ) ^ v) :
    let s := (m : ℝ) / 2
    IntervalIntegrable (fun δ => (Real.log (2 * (N δ : ℝ))) ^ s) volume 0 D ∧
      (∫ δ in (0 : ℝ)..D, (Real.log (2 * (N δ : ℝ))) ^ s) ≤
        D * (2 : ℝ) ^ max (s - 1) 0 *
          ((Real.log (2 * K)) ^ s + v ^ s * Real.Gamma (s + 1)) := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  rcases hD.eq_or_lt with rfl | hDpos
  · exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le le_rfl).mpr (by simp), by simp⟩
  · let g : ℝ → ℝ := fun δ => (Real.log (2 * (N δ : ℝ))) ^ s
    let maj : ℝ → ℝ := fun δ => (Real.log (2 * K) + v * Real.log (D / δ)) ^ s
    let φ : ℝ → ℝ := fun u => D * Real.exp (-u)
    have hφ_img : φ '' Ioi 0 = Ioo 0 D := exp_image_Ioi hDpos
    have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-(D * Real.exp (-u))) (Ioi 0) u :=
      fun u _ => exp_deriv_Ioi D u
    have hφ_inj : InjOn φ (Ioi 0) := exp_injOn_Ioi hDpos
    have hK2 : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
    have hlog_phi (u : ℝ) : Real.log (D / φ u) = u := by
      unfold φ
      rw [div_mul_eq_div_div, div_self hDpos.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    let upper : ℝ → ℝ := fun u =>
      D * (2 : ℝ) ^ max (s - 1) 0 *
        ((Real.log (2 * K)) ^ s * Real.exp (-u) + v ^ s * (Real.exp (-u) * u ^ s))
    have hgam1 : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := by
      have h := Real.GammaIntegral_convergent (s := (1 : ℝ)) zero_lt_one
      simpa using h
    have hgams : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ s) (Ioi 0) := by
      have h := Real.GammaIntegral_convergent (s := s + 1) (by linarith)
      simpa [add_sub_cancel_right] using h
    have hupper_int : IntegrableOn upper (Ioi 0) :=
      ((hgam1.const_mul _).add (hgams.const_mul _)).const_mul _
    have hmaj_trans_int : IntegrableOn (fun u => |-(D * Real.exp (-u))| • maj (φ u)) (Ioi 0) := by
      have hmeas : AEStronglyMeasurable (fun u => |-(D * Real.exp (-u))| • maj (φ u))
          (volume.restrict (Ioi 0)) := by
        have hcont : ContinuousOn (fun u => (D * Real.exp (-u)) * (Real.log (2 * K) + v * u) ^ s)
            (Ioi 0) :=
          ((continuous_const.mul (continuous_neg.rexp)).mul
            ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
              (fun _ => Or.inr hs.le))).continuousOn
        refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u _ => ?_)
        simp only [smul_eq_mul, abs_neg, abs_of_pos (mul_pos hDpos (Real.exp_pos _)), maj, hlog_phi]
      refine hupper_int.mono' hmeas ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_)
      have hu0 : 0 ≤ u := le_of_lt hu
      simp only [smul_eq_mul, abs_neg, abs_of_pos (mul_pos hDpos (Real.exp_pos _)), maj, hlog_phi,
        Real.norm_eq_abs]
      have hnn : 0 ≤ Real.log (2 * K) + v * u := add_nonneg hK2 (mul_nonneg hv hu0)
      rw [abs_of_nonneg (mul_nonneg (mul_pos hDpos (Real.exp_pos _)).le (Real.rpow_nonneg hnn _))]
      have hpow := add_rpow_le_two_max hK2 (mul_nonneg hv hu0) hs
      rw [Real.mul_rpow hv hu0] at hpow
      calc
        D * Real.exp (-u) * (Real.log (2 * K) + v * u) ^ s
            ≤ D * Real.exp (-u) *
                ((2 : ℝ) ^ max (s - 1) 0 * ((Real.log (2 * K)) ^ s + v ^ s * u ^ s)) :=
              mul_le_mul_of_nonneg_left hpow (mul_pos hDpos (Real.exp_pos _)).le
        _ = upper u := by unfold upper; ring
    have hmaj_int_Ioo : IntegrableOn maj (Ioo 0 D) := by
      rw [← hφ_img]
      exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        hφ_deriv hφ_inj maj).mpr hmaj_trans_int
    have hg_anti : AntitoneOn g (Ioo 0 D) := by
      intro δ₁ h₁ δ₂ h₂ hle
      have h1 : δ₁ ∈ Ioc 0 D := ⟨h₁.1, h₁.2.le⟩
      have h2 : δ₂ ∈ Ioc 0 D := ⟨h₂.1, h₂.2.le⟩
      have hN2pos : (0 : ℝ) < N δ₂ := by exact_mod_cast hN_pos δ₂ h2
      refine Real.rpow_le_rpow (log_two_nat_nonneg (hN_pos δ₂ h2)) ?_ hs.le
      have hNle : (N δ₂ : ℝ) ≤ N δ₁ := by exact_mod_cast hN_anti h1 h2 hle
      exact Real.log_le_log (by linarith) (by linarith)
    have hg_le_maj : ∀ δ ∈ Ioo 0 D, g δ ≤ maj δ := by
      intro δ hδ
      have hδ' : δ ∈ Ioc 0 D := ⟨hδ.1, hδ.2.le⟩
      have hN1 : (0 : ℝ) < N δ := by exact_mod_cast hN_pos δ hδ'
      refine Real.rpow_le_rpow (log_two_nat_nonneg (hN_pos δ hδ')) ?_ hs.le
      have hmul : 2 * (N δ : ℝ) ≤ (2 * K) * (D / δ) ^ v := by
        have hp := hpoly δ hδ'; linarith
      calc
        Real.log (2 * (N δ : ℝ))
            ≤ Real.log ((2 * K) * (D / δ) ^ v) := Real.log_le_log (by positivity) hmul
        _ = Real.log (2 * K) + v * Real.log (D / δ) := by
            rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos (div_pos hDpos hδ.1) _).ne',
              Real.log_rpow (div_pos hDpos hδ.1)]
    have hg_int_Ioo : IntegrableOn g (Ioo 0 D) := by
      refine hmaj_int_Ioo.mono'
        (aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hg_anti).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun δ hδ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
        (log_two_nat_nonneg (hN_pos δ ⟨hδ.1, hδ.2.le⟩)) _)]
      exact hg_le_maj δ hδ
    have hg_int_Ioc : IntegrableOn g (Ioc 0 D) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hg_int_Ioo
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hDpos.le).mpr hg_int_Ioc, ?_⟩
    rw [intervalIntegral.integral_of_le hDpos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    calc
      ∫ δ in Ioo 0 D, g δ
          ≤ ∫ δ in Ioo 0 D, maj δ :=
            setIntegral_mono_on hg_int_Ioo hmaj_int_Ioo measurableSet_Ioo hg_le_maj
      _ = ∫ u in Ioi 0, |-(D * Real.exp (-u))| • maj (φ u) := by
            rw [← hφ_img]
            exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj maj
      _ ≤ ∫ u in Ioi 0, upper u := by
            refine setIntegral_mono_on hmaj_trans_int hupper_int measurableSet_Ioi fun u hu => ?_
            have hu0 : 0 ≤ u := le_of_lt hu
            simp only [smul_eq_mul, abs_neg, abs_of_pos (mul_pos hDpos (Real.exp_pos _)), maj,
              hlog_phi]
            have hpow := add_rpow_le_two_max hK2 (mul_nonneg hv hu0) hs
            rw [Real.mul_rpow hv hu0] at hpow
            calc
              D * Real.exp (-u) * (Real.log (2 * K) + v * u) ^ s
                  ≤ D * Real.exp (-u) *
                      ((2 : ℝ) ^ max (s - 1) 0 * ((Real.log (2 * K)) ^ s + v ^ s * u ^ s)) :=
                    mul_le_mul_of_nonneg_left hpow (mul_pos hDpos (Real.exp_pos _)).le
              _ = upper u := by unfold upper; ring
      _ = D * (2 : ℝ) ^ max (s - 1) 0 *
            ((Real.log (2 * K)) ^ s + v ^ s * Real.Gamma (s + 1)) := by
            unfold upper
            rw [integral_const_mul, integral_add (hgam1.const_mul _) (hgams.const_mul _),
              integral_const_mul, integral_const_mul]
            have h1 : (∫ u in Ioi (0 : ℝ), Real.exp (-u)) = 1 := by
              have h := Real.Gamma_eq_integral (s := (1 : ℝ)) zero_lt_one
              rw [Real.Gamma_one] at h
              simpa using h.symm
            have h2 : (∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ s) = Real.Gamma (s + 1) := by
              have h := Real.Gamma_eq_integral (s := s + 1) (by linarith)
              simpa [add_sub_cancel_right] using h.symm
            rw [h1, h2, mul_one]

/-- Degree-zero case of the Dudley entropy integral: `(log (2 N(δ)))^0 = 1`, integral equals `D`. -/
lemma entropy_integral_degree_zero (N : ℝ → ℕ) (D : ℝ) :
    (∫ δ in (0 : ℝ)..D, (Real.log (2 * (N δ : ℝ))) ^ (((0 : ℕ) : ℝ) / 2)) = D := by
  simp

/-- Polynomial-covering Gamma-function bound for sign-polynomial increments (Giné 1997,
Theorem 4.2, p. 35; requires no `IntervalIntegrable` hypothesis from the caller). -/
theorem polynomial_gamma_chain {K_cov v : ℝ} (hm : 0 < m)
    (Z : K → (I → Bool) → ℝ) (hd : ∀ u, OrderLE m (Z u))
    (t₀ : K) (hD : 0 ≤ D) (h₀ : ∀ u, distance Z u t₀ ≤ D)
    (hK : 1 ≤ K_cov) (hv : 0 ≤ v)
    (N : ℝ → ℕ) (hN_pos : ∀ δ ∈ Ioc 0 D, 0 < N δ) (hN_anti : AntitoneOn N (Ioc 0 D))
    (hcov : ∀ δ ∈ Ioc 0 D, covered Z δ (N δ))
    (hpoly : ∀ δ ∈ Ioc 0 D, (N δ : ℝ) ≤ K_cov * (D / δ) ^ v) :
    let s := (m : ℝ) / 2
    (𝔼 x, ⨆ u, |Z u x - Z t₀ x|) ≤
      6 * (2 : ℝ) ^ s * maxConstant m *
        (D * (2 : ℝ) ^ max (s - 1) 0 *
          ((Real.log (2 * K_cov)) ^ s + v ^ s * Real.Gamma (s + 1))) := by
  intro s
  obtain ⟨hint, hle⟩ := polynomial_entropy_integral_integrable_and_le hm hD hK hv hN_pos hN_anti hpoly
  have hC_nn : 0 ≤ 6 * (2 : ℝ) ^ s * maxConstant m := by
    unfold maxConstant
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact (dudley_integral_chain Z hd t₀ hD h₀ N hN_pos hN_anti hcov hint).trans
    (mul_le_mul_of_nonneg_left hle hC_nn)

/-- Polynomial-covering Gamma-function bound for the absolute supremum `𝔼 sup_t |Z_t|`
(Giné 1997, Theorem 4.2, p. 35). -/
theorem polynomial_gamma_supremum {K_cov v : ℝ} (hm : 0 < m)
    (Z : K → (I → Bool) → ℝ) (hd : ∀ u, OrderLE m (Z u))
    (t₀ : K) (hD : 0 ≤ D) (h₀ : ∀ u, distance Z u t₀ ≤ D)
    (hK : 1 ≤ K_cov) (hv : 0 ≤ v)
    (N : ℝ → ℕ) (hN_pos : ∀ δ ∈ Ioc 0 D, 0 < N δ) (hN_anti : AntitoneOn N (Ioc 0 D))
    (hcov : ∀ δ ∈ Ioc 0 D, covered Z δ (N δ))
    (hpoly : ∀ δ ∈ Ioc 0 D, (N δ : ℝ) ≤ K_cov * (D / δ) ^ v) :
    let s := (m : ℝ) / 2
    (𝔼 x, ⨆ u, |Z u x|) ≤
      Real.sqrt (second (Z t₀)) +
        6 * (2 : ℝ) ^ s * maxConstant m *
          (D * (2 : ℝ) ^ max (s - 1) 0 *
            ((Real.log (2 * K_cov)) ^ s + v ^ s * Real.Gamma (s + 1))) := by
  intro s
  obtain ⟨hint, hle⟩ := polynomial_entropy_integral_integrable_and_le hm hD hK hv hN_pos hN_anti hpoly
  have hC_nn : 0 ≤ 6 * (2 : ℝ) ^ s * maxConstant m := by
    unfold maxConstant
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact (dudley_integral_supremum Z hd t₀ hD h₀ N hN_pos hN_anti hcov hint).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hC_nn))

end SomeBounds.Decoupling.FiniteOrder
