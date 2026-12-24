/-
Copyright (c) 2026 SomeBounds Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
import Mathlib
import SomeBounds.Concentration.UnequalRowSymmetrization
import SomeBounds.Reader.ReaderMeasures

/-!
# Symmetrizable sampling and assignment mechanisms

This interface compares row-indexed empirical processes with a signed
reference process. It requires matching row laws and allows the reference
rows to be dependent. The results below use external signs and the row laws.
Consumers that need independence must check it separately.

For binary treatments, see
`AssignmentFamily` in `SomeBounds.Interfaces.SymmetrizableAssignment`.
That definition requires independent reference rows jointly over assignments.
The companion file constructs instances for independent rows and for
independent draws given the past.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped BigOperators ENNReal NNReal

namespace SomeBounds.Symmetrizable

/-! ## 1. Hypercube Rademacher averages and exact Parseval identity -/

/-- Exact Rademacher hypercube expectation `2⁻ⁿ ∑_{b ∈ {±1}ⁿ} F(b)` on `Fin n → Bool`.
Keeping signs as a finite sum avoids enlarging `(Ω, μ)` by an external sign space. -/
def rademacherAvg {n : ℕ} (F : (Fin n → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ b : Fin n → Bool, F b

/-- Coordinate flip involution `b ↦ b[i := !b i]` on the Boolean hypercube. -/
def flipAt {n : ℕ} (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun b k := if k = i then !(b k) else b k
  invFun b k := if k = i then !(b k) else b k
  left_inv b := by
    funext k
    by_cases hk : k = i <;> simp [hk]
  right_inv b := by
    funext k
    by_cases hk : k = i <;> simp [hk]

@[simp]
theorem sgn_not (x : Bool) :
    UnequalRowSymmetrization.sgn (!x) = -UnequalRowSymmetrization.sgn x := by
  cases x <;> simp [UnequalRowSymmetrization.sgn]

@[simp]
theorem sgn_sq (x : Bool) : (UnequalRowSymmetrization.sgn x) ^ 2 = 1 := by
  cases x <;> simp [UnequalRowSymmetrization.sgn]

@[simp]
theorem sgn_mul_self (x : Bool) :
    UnequalRowSymmetrization.sgn x * UnequalRowSymmetrization.sgn x = 1 := by
  cases x <;> simp [UnequalRowSymmetrization.sgn]

theorem card_bool_fun (n : ℕ) : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
  simp [Fintype.card_fin, Fintype.card_bool]

@[simp]
theorem rademacherAvg_const {n : ℕ} (c : ℝ) :
    rademacherAvg (n := n) (fun _ => c) = c := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  simp only [rademacherAvg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_bool_fun]
  rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]

theorem rademacherAvg_mono {n : ℕ} {F G : (Fin n → Bool) → ℝ} (h : ∀ b, F b ≤ G b) :
    rademacherAvg F ≤ rademacherAvg G := by
  unfold rademacherAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => h b) (by positivity)

/-- Off-diagonal Rademacher signs are exact orthogonal on `Fin n → Bool`. -/
theorem sum_sgn_mul_sgn_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (∑ b : Fin n → Bool,
      UnequalRowSymmetrization.sgn (b i) * UnequalRowSymmetrization.sgn (b j)) = 0 := by
  let f : (Fin n → Bool) → ℝ := fun b =>
    UnequalRowSymmetrization.sgn (b i) * UnequalRowSymmetrization.sgn (b j)
  have hcomp : (∑ b : Fin n → Bool, f (flipAt i b)) = ∑ b : Fin n → Bool, f b :=
    (flipAt i).sum_comp f
  have hneg : ∀ b : Fin n → Bool, f (flipAt i b) = -f b := by
    intro b
    have hji : j ≠ i := hij.symm
    simp [f, flipAt, hji]
  simp_rw [hneg, Finset.sum_neg_distrib] at hcomp
  linarith

/-- Pointwise Parseval identity on the Rademacher hypercube:
`2⁻ⁿ ∑_b (∑_i sgn(b_i) v_i)² = ∑_i v_i²`. -/
theorem rademacherAvg_sq_eq_sum_sq {n : ℕ} (v : Fin n → ℝ) :
    rademacherAvg (fun b => (∑ i : Fin n, UnequalRowSymmetrization.sgn (b i) * v i) ^ 2) =
      ∑ i : Fin n, (v i) ^ 2 := by
  unfold rademacherAvg
  have hexp : ∀ b : Fin n → Bool,
      (∑ i : Fin n, UnequalRowSymmetrization.sgn (b i) * v i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (v i * v j) * (UnequalRowSymmetrization.sgn (b i) * UnequalRowSymmetrization.sgn (b j)) := by
    intro b
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      (∑ b : Fin n → Bool, ∑ j : Fin n,
        (v i * v j) * (UnequalRowSymmetrization.sgn (b i) * UnequalRowSymmetrization.sgn (b j))) =
        (2 : ℝ) ^ n * (v i) ^ 2 := by
    intro i
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin n,
        (∑ b : Fin n → Bool,
          (v i * v j) * (UnequalRowSymmetrization.sgn (b i) * UnequalRowSymmetrization.sgn (b j))) =
          if j = i then (2 : ℝ) ^ n * (v i) ^ 2 else 0 := by
      intro j
      rw [← Finset.mul_sum]
      by_cases hji : j = i
      · subst hji
        simp [sq, mul_comm]
      · rw [ite_eq_right hji, sum_sgn_mul_sgn_of_ne (Ne.symm hji), mul_zero]
    simp_rw [hterm]
    simp
  simp_rw [hinner, ← Finset.mul_sum]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-! ## 2. Loss predicates and empirical-process functionals -/

/-- Nonnegative convex nondecreasing losses on `[0, ∞)`. -/
def IsConvexMonotone (φ : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Ici 0) φ ∧ MonotoneOn φ (Ici 0) ∧ ∀ x ≥ 0, 0 ≤ φ x

/-- Power loss `x ↦ x^p` (`p ≥ 1`) on `[0, ∞)`, used for scalar/Hilbert sequential tangent
decoupling where unbounded exponential tails fail (`SomeBounds.Decoupling.Rare.failure`). -/
def IsPowerLoss (p : ℝ) (φ : ℝ → ℝ) : Prop :=
  1 ≤ p ∧ ∀ x ≥ 0, φ x = x ^ p

theorem isPowerLoss_isConvexMonotone {p : ℝ} {φ : ℝ → ℝ} (h : IsPowerLoss p φ) :
    IsConvexMonotone φ := by
  rcases h with ⟨hp, hφ⟩
  refine ⟨⟨convex_Ici 0, ?_⟩, ?_, fun x hx => by rw [hφ x hx]; positivity⟩
  · intro x hx y hy a b ha hb hab
    have hxy : a • x + b • y ∈ Ici (0 : ℝ) := convex_Ici 0 hx hy ha hb hab
    rw [hφ _ hxy, hφ x hx, hφ y hy]
    exact (convexOn_rpow hp).2 hx hy ha hb hab
  · intro x hx y hy hxy
    rw [hφ x hx, hφ y hy]
    exact Real.rpow_le_rpow hx hxy (by linarith)

/-- Sample average `ℙₙ ψ_j(U) = n⁻¹ ∑_i ψ_{j,i}(U_i ω)` for row-specific functions. -/
def empAvg {Ω R : Type*} {n : ℕ} (U : Fin n → Ω → R)
    (ψ : Fin n → R → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, ψ i (U i ω)) / (n : ℝ)

/-- Population average `ℙ ψ_j(U) = n⁻¹ ∑_i ∫ ψ_{j,i}(U_i) dμ`. -/
def popAvg {Ω R : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (U : Fin n → Ω → R) (ψ : Fin n → R → ℝ) : ℝ :=
  (∑ i : Fin n, ∫ ω, ψ i (U i ω) ∂μ) / (n : ℝ)

/-- Rademacher-signed centered sample average `n⁻¹ ∑_i sgn(b_i) (ψ_{j,i}(U_i ω) - c_{j,i} ω)`. -/
def signedEmpAvg {Ω R : Type*} {n : ℕ} (U_ref : Fin n → Ω → R)
    (ψ : Fin n → R → ℝ) (c : Fin n → Ω → ℝ) (b : Fin n → Bool) (ω : Ω) : ℝ :=
  (∑ i : Fin n, UnequalRowSymmetrization.sgn (b i) * (ψ i (U_ref i ω) - c i ω)) / (n : ℝ)

end SomeBounds.Symmetrizable

namespace SomeBounds
open Symmetrizable

/-! ## 3. The `Symmetrizable` interface and optional `𝒢`-tangent structure -/

/-- A row-indexed process `U : Fin n → Ω → R` is **symmetrizable** relative to a reference
process `U_ref : Fin n → Ω → R` under loss family `Φ` and admissible unit-centering predicate
`CenterOk` with constants `(c_S, c_V)` if:
1. `U_ref` has the exact same unit marginals as `U` (`marginal_eq`);
2. For every finite index set `Fin k` and admissible loss `φ`, the positive-part supremum of
   `ℙₙ ψ_j(U) - ℙ ψ_j(U)` is dominated by `2 c_S` times the Rademacher-signed supremum on
   `U_ref` centered by any admissible `c` (`symmetrize_pos`);
3. The variance of the supremum satisfies an `O(c_V / n)` Efron–Stein / Poincaré bound
   (`var_sup_le`).

This finite-test interface asks for marginal matching. Applications requiring
independent reference rows also assume `iIndepFun U_ref μ`. The losses are
integrated in the extended nonnegative reals and may have infinite expectation. -/
structure Symmetrizable {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    (μ : Measure Ω) {n : ℕ} (U U_ref : Fin n → Ω → R)
    (Φ : (ℝ → ℝ) → Prop) (CenterOk : (Fin n → Ω → ℝ) → Prop)
    (c_S c_V : ℝ) : Prop where
  c_S_pos : 0 < c_S
  c_V_pos : 0 < c_V
  fixed_center : ∀ d : Fin n → ℝ, CenterOk (fun i _ => d i)
  loss_ok : ∀ φ, Φ φ → IsConvexMonotone φ
  meas_U : ∀ i, Measurable (U i)
  meas_ref : ∀ i, Measurable (U_ref i)
  marginal_eq : ∀ i, Measure.map (U_ref i) μ = Measure.map (U i) μ
  symmetrize_pos :
    ∀ {k : ℕ} [NeZero k] (φ : ℝ → ℝ), Φ φ →
      ∀ (ψ : Fin k → Fin n → R → ℝ) (c : Fin k → Fin n → Ω → ℝ),
        (∀ j i, Measurable (ψ j i)) →
        (∀ j i, Integrable (fun ω => ψ j i (U i ω)) μ) →
        (∀ j, CenterOk (c j)) →
        (∀ j i, Measurable (c j i)) →
        (∀ j i, Integrable (c j i) μ) →
        (∫⁻ ω, ENNReal.ofReal (φ (max (⨆ j, (empAvg U (ψ j) ω - popAvg μ U (ψ j))) 0)) ∂μ) ≤
          (∑ b, ∫⁻ ω, ENNReal.ofReal
            (φ (2 * c_S * max (⨆ j, signedEmpAvg U_ref (ψ j) (c j) b ω) 0)) ∂μ) / 2 ^ n
  var_sup_le :
    ∀ {k : ℕ} [NeZero k] (ψ : Fin k → Fin n → R → ℝ) (c : Fin k → Fin n → Ω → ℝ),
      (∀ j i, Measurable (ψ j i)) →
      (∀ j i, MemLp (fun ω => ψ j i (U i ω)) 2 μ) →
      (∀ j, CenterOk (c j)) →
      (∀ j i, Measurable (c j i)) →
      (∀ j i, MemLp (c j i) 2 μ) →
      variance (fun ω => ⨆ j, (empAvg U (ψ j) ω - popAvg μ U (ψ j))) μ ≤
        (c_V / (n : ℝ)) *
          ∫ ω, ⨆ j, ((∑ i : Fin n, (ψ j i (U i ω) - c j i ω) ^ 2) / (n : ℝ)) ∂μ

end SomeBounds

namespace SomeBounds.Symmetrizable

/-- Optional tangent structure on `U_ref`: conditional independence of the rows `U_ref 0, …, U_ref (n-1)`
given an ambient sub-`σ`-algebra `𝒢 ≤ m` (matching `SomeBounds.Decoupling.Tangent.conditional_product`).
Unconditional independence (`iIndepFun U_ref μ`) is the special case `𝒢 = ⊥`. -/
def CondIndepRef {Ω R : Type*} {m : MeasurableSpace Ω} [MeasurableSpace R]
    (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (_h𝒢 : 𝒢 ≤ m)
    {n : ℕ} (U_ref : Fin n → Ω → R) : Prop :=
  ∀ (S : Finset (Fin n)) (s : Fin n → Set R),
    (∀ i ∈ S, MeasurableSet (s i)) →
    ∀ t : Set Ω, MeasurableSet[𝒢] t →
      μ (t ∩ ⋂ i ∈ S, U_ref i ⁻¹' s i) =
        ∫⁻ ω in t, ∏ i ∈ S,
          ENNReal.ofReal
            (MeasureTheory.condExp 𝒢 μ
              (Set.indicator (U_ref i ⁻¹' s i) (fun _ => (1 : ℝ))) ω) ∂μ

/-! ## 4. Consequences of `marginal_eq` (zero independence required on `U_ref`) -/

/-- Unit-averaged population laws (`ReaderMeasures.averageLaw`) of `U_ref` and `U` coincide. -/
theorem averageLaw_ref_eq {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    {μ : Measure Ω} {n : ℕ} {U U_ref : Fin n → Ω → R}
    {Φ : (ℝ → ℝ) → Prop} {CenterOk : (Fin n → Ω → ℝ) → Prop} {c_S c_V : ℝ}
    (h : Symmetrizable μ U U_ref Φ CenterOk c_S c_V) :
    ReaderMeasures.averageLaw (fun i => Measure.map (U_ref i) μ) =
      ReaderMeasures.averageLaw (fun i => Measure.map (U i) μ) := by
  simp_rw [h.marginal_eq]

/-- Unit expectations of any measurable function on `U_ref i` equal those on `U i`. -/
theorem integral_ref_eq {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    {μ : Measure Ω} {n : ℕ} {U U_ref : Fin n → Ω → R}
    {Φ : (ℝ → ℝ) → Prop} {CenterOk : (Fin n → Ω → ℝ) → Prop} {c_S c_V : ℝ}
    (h : Symmetrizable μ U U_ref Φ CenterOk c_S c_V)
    (i : Fin n) {g : R → ℝ} (hg : Measurable g) :
    (∫ ω, g (U_ref i ω) ∂μ) = ∫ ω, g (U i ω) ∂μ := by
  rw [← integral_map (h.meas_ref i).aemeasurable hg.aestronglyMeasurable,
    h.marginal_eq i,
    integral_map (h.meas_U i).aemeasurable hg.aestronglyMeasurable]

/-- Expected Rademacher second moment of a single linear functional on `U_ref` equals the
exact sum of marginal second moments under the original process `U`—with **no** independence
assumption on `U` or `U_ref`. -/
theorem integral_rademacher_sq_eq {Ω R : Type*}
    [MeasurableSpace Ω] [MeasurableSpace R]
    {μ : Measure Ω} {n : ℕ} {U U_ref : Fin n → Ω → R}
    {Φ : (ℝ → ℝ) → Prop} {CenterOk : (Fin n → Ω → ℝ) → Prop} {c_S c_V : ℝ}
    (h : Symmetrizable μ U U_ref Φ CenterOk c_S c_V)
    (g : Fin n → R → ℝ) (hgm : ∀ i, Measurable (g i))
    (hgi : ∀ i, Integrable (fun ω => (g i (U i ω)) ^ 2) μ) :
    (∫ ω, rademacherAvg
      (fun b => (∑ i : Fin n, UnequalRowSymmetrization.sgn (b i) * g i (U_ref i ω)) ^ 2) ∂μ) =
      ∑ i : Fin n, ∫ ω, (g i (U i ω)) ^ 2 ∂μ := by
  simp_rw [rademacherAvg_sq_eq_sum_sq]
  have href_int : ∀ i : Fin n, Integrable (fun ω => (g i (U_ref i ω)) ^ 2) μ := by
    intro i
    have hmap : Integrable (fun r => (g i r) ^ 2) (Measure.map (U_ref i) μ) := by
      rw [h.marginal_eq i]
      exact (integrable_map_measure ((hgm i).pow_const 2).aestronglyMeasurable
        (h.meas_U i).aemeasurable).mpr (hgi i)
    exact (integrable_map_measure ((hgm i).pow_const 2).aestronglyMeasurable
      (h.meas_ref i).aemeasurable).mp hmap
  rw [integral_finsetSum Finset.univ fun i _ => href_int i]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact h.integral_ref_eq i ((hgm i).pow_const 2)

/-! ## 5. Generic consumer tail lemmas (Markov-`φ` and Chebyshev empirical-process bounds) -/

/-- Generic Markov-`φ` upper tail for the positive-part supremum of any `Symmetrizable` process. -/
theorem prob_sup_ge_le {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n k : ℕ} [NeZero k]
    {U U_ref : Fin n → Ω → R}
    {Φ : (ℝ → ℝ) → Prop} {CenterOk : (Fin n → Ω → ℝ) → Prop} {c_S c_V : ℝ}
    (h : Symmetrizable μ U U_ref Φ CenterOk c_S c_V)
    {φ : ℝ → ℝ} (hΦ : Φ φ) (hconv : IsConvexMonotone φ)
    (ψ : Fin k → Fin n → R → ℝ) (c : Fin k → Fin n → Ω → ℝ)
    (hψm : ∀ j i, Measurable (ψ j i))
    (hψi : ∀ j i, Integrable (fun ω => ψ j i (U i ω)) μ)
    (hcOk : ∀ j, CenterOk (c j))
    (hcm : ∀ j i, Measurable (c j i))
    (hci : ∀ j i, Integrable (c j i) μ)
    {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (φ x) * μ {ω | x ≤ ⨆ j, (empAvg U (ψ j) ω - popAvg μ U (ψ j))} ≤
      (∑ b, ∫⁻ ω, ENNReal.ofReal
        (φ (2 * c_S * max (⨆ j, signedEmpAvg U_ref (ψ j) (c j) b ω) 0)) ∂μ) / 2 ^ n := by
  let S : Ω → ℝ := fun ω => ⨆ j, (empAvg U (ψ j) ω - popAvg μ U (ψ j))
  have hm : Measurable S := by
    refine Measurable.iSup fun j => ?_
    refine ((Finset.measurable_sum Finset.univ fun i _ =>
      (hψm j i).comp (h.meas_U i)).div_const _).sub measurable_const
  refine le_trans ?_ (h.symmetrize_pos φ hΦ ψ c hψm hψi hcOk hcm hci)
  let E := {ω | x ≤ S ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hm
  change ENNReal.ofReal (φ x) * μ E ≤ _
  rw [← setLIntegral_const, ← lintegral_indicator hE]
  refine lintegral_mono fun ω => ?_
  by_cases he : ω ∈ E
  · rw [Set.indicator_of_mem he]
    exact ENNReal.ofReal_le_ofReal (hconv.2.1 hx (show 0 ≤ max (S ω) 0 from le_max_right _ _)
      (le_trans (show x ≤ S ω from he) (le_max_left _ _)))
  · rw [Set.indicator_of_notMem he]
    exact bot_le

/-! ## 6. Base INID linear symmetrization bridge (`UnequalRowSymmetrization`) -/

/-- Direct bridge showing that independent non-identically distributed rows `Measure.pi P`
satisfy the `c_S = 1` positive-part symmetrization inequality for `φ(x) = x` (`U_ref = U`),
wrapping `UnequalRowSymmetrization.symmetrize`. -/
theorem inid_symmetrize_id {R : Type*} [MeasurableSpace R] {n k : ℕ} [NeZero n] [NeZero k]
    (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (ψ : Fin k → Fin n → R → ℝ)
    (hψm : ∀ j i, Measurable (ψ j i))
    (hψi : ∀ j i, Integrable (ψ j i) (P i)) :
    let μ := Measure.pi P
    let U : Fin n → (Fin n → R) → R := fun i x => x i
    (∫ x, ⨆ j, (popAvg μ U (ψ j) - empAvg U (ψ j) x) ∂μ) ≤
      2 * ∫ x, rademacherAvg (fun b =>
        ⨆ j, signedEmpAvg U (ψ j) (fun _ _ => 0) b x) ∂μ := by
  intro μ U
  have hbase := UnequalRowSymmetrization.symmetrize P ψ hψm hψi
  have hpop : ∀ j : Fin k,
      (∫ z, (∑ i : Fin n, ψ j i (z i)) / (n : ℝ) ∂μ) = popAvg μ U (ψ j) := by
    intro j
    unfold popAvg U
    have hi (i : Fin n) : Integrable (fun x : Fin n → R => ψ j i (x i)) μ :=
      (measurePreserving_eval P i).integrable_comp_of_integrable (hψi j i)
    rw [integral_div, integral_finsetSum Finset.univ (fun i _ => hi i)]
  change (∫ x, ⨆ j, ((∫ z, (∑ i, ψ j i (z i)) / (n : ℝ) ∂μ) - empAvg U (ψ j) x) ∂μ) ≤
    2 * (∫ x, UnequalRowSymmetrization.signSum (fun j i => ψ j i (x i)) ∂μ) /
      (Fintype.card (Fin n → Bool) : ℝ) / (n : ℝ) at hbase
  simp_rw [hpop] at hbase
  have hrhs :
      2 * (∫ x, UnequalRowSymmetrization.signSum (fun j i => ψ j i (x i)) ∂μ) /
        (Fintype.card (Fin n → Bool) : ℝ) / (n : ℝ) =
      2 * ∫ x, rademacherAvg (fun b =>
        ⨆ j, signedEmpAvg U (ψ j) (fun _ _ => 0) b x) ∂μ := by
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsup_div : ∀ (b : Fin n → Bool) (x : Fin n → R),
        (⨆ j : Fin k, signedEmpAvg U (ψ j) (fun _ _ => 0) b x) =
          (⨆ j : Fin k, ∑ i : Fin n,
            UnequalRowSymmetrization.sgn (b i) * ψ j i (x i)) / (n : ℝ) := by
      intro b x
      apply le_antisymm
      · refine ciSup_le fun j => ?_
        simp only [signedEmpAvg, sub_zero, U]
        exact div_le_div_of_nonneg_right
          (le_ciSup (Set.finite_range (fun q : Fin k => ∑ i : Fin n, UnequalRowSymmetrization.sgn (b i) * ψ q i (x i))).bddAbove j) hn_pos
      · obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite
          (f := fun j : Fin k => ∑ i : Fin n,
            UnequalRowSymmetrization.sgn (b i) * ψ j i (x i))
        rw [← hj₀]
        have hmem :
            (∑ i : Fin n, UnequalRowSymmetrization.sgn (b i) * ψ j₀ i (x i)) / (n : ℝ) =
              signedEmpAvg U (ψ j₀) (fun _ _ => 0) b x := by
          simp [signedEmpAvg, U]
        rw [hmem]
        exact le_ciSup (Set.finite_range (fun q : Fin k => signedEmpAvg U (ψ q) (fun _ _ => 0) b x)).bddAbove j₀
    simp_rw [hsup_div]
    unfold rademacherAvg UnequalRowSymmetrization.signSum UnequalRowSymmetrization.sgn
    rw [card_bool_fun]
    simp_rw [← Finset.sum_div]
    rw [integral_const_mul, integral_div]
    ring
  exact hbase.trans_eq hrhs

end SomeBounds.Symmetrizable
