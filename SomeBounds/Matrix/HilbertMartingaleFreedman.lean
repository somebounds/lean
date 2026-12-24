/-
Copyright (c) 2026 SomeBounds Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
import SomeBounds.Matrix.MatrixFreedman
import SomeBounds.Matrix.HilbertOperatorBernstein
import SomeBounds.Concentration.MartingaleConcentration

/-!
# Hilbert-space and intrinsic-dimension operator Freedman inequalities

Fills the martingale counterpart to `SomeBounds.Matrix.HilbertOperatorBernstein` in
`SomeBounds.Interfaces.Bernstein`:

1. **Time-uniform Pinelis Hilbert-martingale Bennett & Freedman (`hilbert_freedman_maximal`,
   `hilbert_freedman_bennett_maximal`)**: assumes standard Borel Ω and a complete real Hilbert space `H` (without
   finite dimension, separability, or basis choice) by freezing the predictable partial sum
   `S_k` on `condExpKernel μ (ℱ k) ω`, applying Pinelis's radial `cosh (l ‖x + y‖)` step,
   and stopping the resulting Doléans supermartingale via `MatrixFreedman.crossing`.
2. **Infinite-dimensional intrinsic-dimension self-adjoint operator Freedman
   (`operator_freedman`)** at the fixed terminal time `N`. The proof compresses an operator martingale difference
   sequence `Z : ℕ → Ω → (H →L[ℝ] H)` onto finite orthonormal sections `s : Finset ι`,
   applies `MatrixFreedman.intrinsic_freedman_norm` on `Mat s.card`, and passes to the
   infinite-dimensional operator norm limit without ambient dimension factors.
-/

noncomputable section

open Matrix RMT MeasureTheory ProbabilityTheory InnerProductSpace Filter IntrinsicBernstein
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace Topology BigOperators

namespace SomeBounds.HilbertMartingaleFreedman

/-! ## 1. Conditional freezing on general normed spaces (`condExpKernel`) -/

/-- Generalizes `MatrixFreedman.freeze` from `Mat d` to any `NormedAddCommGroup E`
(requiring neither finite dimension nor `[SecondCountableTopology E]`, since
`StronglyMeasurable` carries separable range and `z ↦ ‖S z.2 - S z.1‖` is measurable). -/
lemma freeze_normed {Ω E : Type*} {m m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    (hm : m ≤ m₀) {S : Ω → E} (hs : StronglyMeasurable[m] S) :
    ∀ᵐ ω ∂μ, ∀ᵐ y ∂condExpKernel μ m ω, S y = S ω := by
  apply ae_of_ae_trim hm
  apply Measure.ae_ae_of_ae_compProd (p := fun z : Ω × Ω => S z.2 = S z.1)
  rw [compProd_trim_condExpKernel hm]
  have hd : @Measurable Ω (Ω × Ω) m₀ (m.prod m₀) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  have hdiff : @StronglyMeasurable (Ω × Ω) E _ (m.prod m₀) (fun z => S z.2 - S z.1) :=
    ((hs.mono hm).comp_measurable (@measurable_snd Ω Ω m m₀)).sub
      (hs.comp_measurable (@measurable_fst Ω Ω m m₀))
  have hset_eq : {z : Ω × Ω | S z.2 = S z.1} = {z : Ω × Ω | ‖S z.2 - S z.1‖ = 0} := by
    ext z
    simp [sub_eq_zero]
  have he : MeasurableSet[m.prod m₀] {z : Ω × Ω | S z.2 = S z.1} := by
    rw [hset_eq]
    exact @measurableSet_eq_fun (Ω × Ω) ℝ (m.prod m₀) _ _ _ _
      hdiff.norm.measurable (@measurable_const ℝ (Ω × Ω) _ (m.prod m₀) 0)
  exact (@ae_map_iff Ω (Ω × Ω) m₀ (m.prod m₀) μ Function.diag
    ⟨Function.diag, hd, Filter.EventuallyEq.rfl⟩
    (fun z => S z.2 = S z.1) he).2 (Filter.Eventually.of_forall fun _ => rfl)

/-! ## 2. Pinelis radial calculus and Hilbert-space supermartingale -/

section Radial

private theorem cosh_chord {a b c p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p + q = 1) (hc : c ^ 2 = p * a ^ 2 + q * b ^ 2) :
    Real.cosh c ≤ p * Real.cosh a + q * Real.cosh b := by
  refine hasSum_le (fun n => ?_) (Real.hasSum_cosh c)
    (((Real.hasSum_cosh a).mul_left p).add ((Real.hasSum_cosh b).mul_left q))
  have h := (convexOn_pow n (𝕜 := ℝ)).2 (Set.mem_Ici.mpr (sq_nonneg a))
    (Set.mem_Ici.mpr (sq_nonneg b)) hp hq hs
  simp only [smul_eq_mul] at h
  simp only [pow_mul, hc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

private theorem cosh_line {a r l g : ℝ}
    (hp : Real.exp (l * r) ≤ 1 + l * r + g * r ^ 2)
    (hm : Real.exp (l * -r) ≤ 1 + l * -r + g * (-r) ^ 2) :
    Real.cosh (a + l * r) ≤ Real.cosh a * (1 + g * r ^ 2) + Real.sinh a * l * r := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, neg_add, Real.exp_add, Real.exp_add]
  rw [mul_neg, neg_sq] at hm
  linarith only [mul_le_mul_of_nonneg_left hp (Real.exp_pos a).le,
    mul_le_mul_of_nonneg_left hm (Real.exp_pos (-a)).le]

/-- Pointwise 2-smooth radial Pinelis inequality on any real inner product space `H`. -/
theorem cosh_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) {L l g : ℝ} (hy : ‖y‖ ≤ L)
    (henv : ∀ r : ℝ, |r| ≤ L → Real.exp (l * r) ≤ 1 + l * r + g * r ^ 2) :
    Real.cosh (l * ‖x + y‖) ≤ Real.cosh (l * ‖x‖) * (1 + g * ‖y‖ ^ 2) +
      (Real.sinh (l * ‖x‖) * l / ‖x‖) * ⟪x, y⟫ := by
  have hp := henv ‖y‖ (by simpa using hy)
  have hm := henv (-‖y‖) (by simpa using hy)
  by_cases hx : ‖x‖ = 0
  · have h0 := cosh_line (a := 0) hp hm
    rw [norm_eq_zero.mp hx]
    simpa using h0
  by_cases hzero : ‖y‖ = 0
  · simp [norm_eq_zero.mp hzero]
  let r := ⟪x, y⟫ / (‖x‖ * ‖y‖)
  have hxy : 0 < ‖x‖ * ‖y‖ := mul_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))
    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))
  have hr : |r| ≤ 1 := by
    unfold r
    rw [abs_div, abs_of_pos hxy, div_le_one hxy]
    exact (Real.norm_eq_abs _).symm.le.trans (norm_inner_le_norm x y)
  have he : r * (‖x‖ * ‖y‖) = ⟪x, y⟫ := div_mul_cancel₀ _ hxy.ne'
  let p := (1 + r) / 2
  let q := (1 - r) / 2
  have hp0 : 0 ≤ p := by unfold p; linarith [(abs_le.mp hr).1]
  have hq0 : 0 ≤ q := by unfold q; linarith [(abs_le.mp hr).2]
  have hc : (l * ‖x + y‖) ^ 2 =
      p * (l * ‖x‖ + l * ‖y‖) ^ 2 + q * (l * ‖x‖ + l * -‖y‖) ^ 2 := by
    rw [mul_pow, norm_add_sq_real, ← he]
    unfold p q
    ring
  refine (cosh_chord hp0 hq0 (by unfold p q; ring) hc).trans ?_
  have hm' := cosh_line (a := l * ‖x‖) hm (by simpa using hp)
  refine (add_le_add (mul_le_mul_of_nonneg_left (cosh_line hp hm) hp0)
    (mul_le_mul_of_nonneg_left hm' hq0)).trans (le_of_eq ?_)
  rw [← he]
  unfold p q
  field_simp
  ring

/-- Fiberwise conditional expectation of `cosh (l ‖x + Y‖)` on any probability measure `ν`
using only `StronglyMeasurable Y` (no Borel / second-countability assumptions on `H`). -/
private theorem cosh_fiber_integral {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Y : Ω → H} {L l g : ℝ}
    (hY : StronglyMeasurable Y)
    (hb : ∀ᵐ y ∂ν, ‖Y y‖ ≤ L)
    (hz : ∫ y, Y y ∂ν = 0)
    (henv : ∀ r : ℝ, |r| ≤ L → Real.exp (l * r) ≤ 1 + l * r + g * r ^ 2)
    (x : H) :
    (∫ y, Real.cosh (l * ‖x + Y y‖) ∂ν) ≤
      Real.cosh (l * ‖x‖) * Real.exp (g * ∫ y, ‖Y y‖ ^ 2 ∂ν) := by
  have hi : Integrable Y ν := Integrable.of_bound hY.aestronglyMeasurable L hb
  have hs : Integrable (fun y => ‖Y y‖ ^ 2) ν :=
    (MemLp.of_bound (p := (↑(2 : ℕ))) hY.aestronglyMeasurable L hb).integrable_norm_pow
      (by decide : 2 ≠ 0)
  let a := Real.cosh (l * ‖x‖)
  let c := Real.sinh (l * ‖x‖) * l / ‖x‖
  have h1 : Integrable (fun y => 1 + g * ‖Y y‖ ^ 2) ν :=
    (integrable_const _).add (hs.const_mul g)
  have h2 := (hi.const_inner (𝕜 := ℝ) x).const_mul c
  calc
    (∫ y, Real.cosh (l * ‖x + Y y‖) ∂ν)
      ≤ ∫ y, a * (1 + g * ‖Y y‖ ^ 2) + c * ⟪x, Y y⟫ ∂ν := by
        apply integral_mono_of_nonneg (.of_forall fun _ => (Real.cosh_pos _).le)
          ((h1.const_mul a).add h2)
        exact hb.mono fun y hy => cosh_step x (Y y) hy henv
    _ ≤ Real.cosh (l * ‖x‖) * Real.exp (g * ∫ y, ‖Y y‖ ^ 2 ∂ν) := by
        rw [integral_add (h1.const_mul a) h2, integral_const_mul, integral_const_mul,
          integral_add (integrable_const _) (hs.const_mul g), integral_const_mul,
          integral_inner hi, hz, inner_zero_right, mul_zero, add_zero, integral_const,
          probReal_univ, one_smul, add_comm]
        exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.cosh_pos _).le

end Radial

section HilbertMartingale

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Bounded Hilbert-valued martingale difference sequence with predictable variance proxy `V`. -/
structure HilbertDifferences (μ : Measure Ω) (ℱ : Filtration ℕ m₀)
    (Y : ℕ → Ω → H) (V : ℕ → Ω → ℝ) (L : ℝ) : Prop where
  adapted : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k)
  centered : ∀ k, μ[Y k | ℱ k] =ᵐ[μ] 0
  bound : ∀ k, ∀ᵐ ω ∂μ, ‖Y k ω‖ ≤ L
  nonneg_L : 0 ≤ L
  pred_V : ∀ k, StronglyMeasurable[ℱ k] (V k)
  nonneg_V : ∀ k ω, 0 ≤ V k ω
  var_le : ∀ k, μ[fun ω => ‖Y k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] V k

omit [StandardBorelSpace Ω] [CompleteSpace H] in
lemma HilbertDifferences.intY {Y : ℕ → Ω → H} {V : ℕ → Ω → ℝ} {L : ℝ}
    (h : HilbertDifferences μ ℱ Y V L) (k : ℕ) : Integrable (Y k) μ :=
  Integrable.of_bound ((h.adapted k).mono (ℱ.le _)).aestronglyMeasurable L (h.bound k)

omit [StandardBorelSpace Ω] [CompleteSpace H] in
lemma HilbertDifferences.intSq {Y : ℕ → Ω → H} {V : ℕ → Ω → ℝ} {L : ℝ}
    (h : HilbertDifferences μ ℱ Y V L) (k : ℕ) :
    Integrable (fun ω => ‖Y k ω‖ ^ 2) μ :=
  (MemLp.of_bound (p := (↑(2 : ℕ)))
    ((h.adapted k).mono (ℱ.le _)).aestronglyMeasurable L (h.bound k)).integrable_norm_pow
    (by decide : 2 ≠ 0)

/-- Pinelis radial Doléans process `cosh(l ‖∑_{i < k} Y_i‖) exp(-g ∑_{i < k} V_i)`. -/
def pinelisProcess (Y : ℕ → Ω → H) (V : ℕ → Ω → ℝ) (l g : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  Real.cosh (l * ‖MatrixFreedman.total Y k ω‖) *
    Real.exp (-g * MatrixFreedman.total V k ω)

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [InnerProductSpace ℝ H] [CompleteSpace H] in
lemma pinelisProcess_nonneg (Y : ℕ → Ω → H) (V : ℕ → Ω → ℝ) (l g : ℝ) (k : ℕ) (ω : Ω) :
    0 ≤ pinelisProcess Y V l g k ω :=
  mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [InnerProductSpace ℝ H] [CompleteSpace H] in
@[simp]
lemma pinelisProcess_zero (Y : ℕ → Ω → H) (V : ℕ → Ω → ℝ) (l g : ℝ) (ω : Ω) :
    pinelisProcess Y V l g 0 ω = 1 := by
  simp [pinelisProcess, MatrixFreedman.total]

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [CompleteSpace H] in
lemma HilbertDifferences.adapted_totalY {Y : ℕ → Ω → H} {V : ℕ → Ω → ℝ} {L : ℝ}
    (h : HilbertDifferences μ ℱ Y V L) (k : ℕ) :
    StronglyMeasurable[ℱ k] (MatrixFreedman.total Y k) :=
  Finset.stronglyMeasurable_fun_sum (Finset.range k) fun i hi =>
    (h.adapted i).mono (ℱ.mono (Finset.mem_range.mp hi))

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [CompleteSpace H] in
lemma HilbertDifferences.adapted_totalV {Y : ℕ → Ω → H} {V : ℕ → Ω → ℝ} {L : ℝ}
    (h : HilbertDifferences μ ℱ Y V L) (k : ℕ) :
    StronglyMeasurable[ℱ k] (MatrixFreedman.total V k) :=
  Finset.stronglyMeasurable_fun_sum (Finset.range k) fun i hi =>
    (h.pred_V i).mono (ℱ.mono (Finset.mem_range.mp hi).le)

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [CompleteSpace H] in
lemma HilbertDifferences.adapted_pinelis {Y : ℕ → Ω → H} {V : ℕ → Ω → ℝ} {L : ℝ}
    (h : HilbertDifferences μ ℱ Y V L) (l g : ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (pinelisProcess Y V l g k) := by
  unfold pinelisProcess
  have hc : StronglyMeasurable[ℱ k]
      (fun ω => Real.cosh (l * ‖MatrixFreedman.total Y k ω‖)) :=
    Real.continuous_cosh.comp_stronglyMeasurable
      (stronglyMeasurable_const.mul (h.adapted_totalY k).norm)
  have he : StronglyMeasurable[ℱ k]
      (fun ω => Real.exp (-g * MatrixFreedman.total V k ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_const.mul (h.adapted_totalV k))
  exact hc.mul he

/-- `pinelisProcess Y V l g` is a nonnegative `ℱ`-supermartingale on a complete real Hilbert space `H` over standard Borel `Ω`. -/
theorem pinelis_supermartingale {Y : ℕ → Ω → H} {V : ℕ → Ω → ℝ} {L l g : ℝ}
    (h : HilbertDifferences μ ℱ Y V L) (hl : 0 ≤ l) (hg : 0 ≤ g)
    (henv : ∀ r : ℝ, |r| ≤ L → Real.exp (l * r) ≤ 1 + l * r + g * r ^ 2) :
    Supermartingale (pinelisProcess Y V l g) ℱ μ := by
  let E := pinelisProcess Y V l g
  have hstep (k : ℕ) (hi : Integrable (E k) μ) :
      Integrable (E (k + 1)) μ ∧ μ[E (k + 1) | ℱ k] ≤ᵐ[μ] E k := by
    apply MatrixFreedman.integrate_fibers (m := ℱ k) (ℱ.le k)
      ((h.adapted_pinelis l g (k + 1)).mono (ℱ.le _))
      (Eventually.of_forall fun ω => pinelisProcess_nonneg Y V l g (k + 1) ω) hi
    have hY_sm : StronglyMeasurable (Y k) := (h.adapted k).mono (ℱ.le _)
    filter_upwards [freeze_normed (μ := μ) (ℱ.le k) (h.adapted_totalY k),
      freeze_normed (μ := μ) (ℱ.le k) (h.adapted_totalV k),
      freeze_normed (μ := μ) (ℱ.le k) (h.pred_V k),
      MatrixFreedman.ae_fiber (μ := μ) (ℱ.le k) (h.bound k),
      condExp_ae_eq_integral_condExpKernel (ℱ.le k) (h.intY k),
      h.centered k,
      condExp_ae_eq_integral_condExpKernel (ℱ.le k) (h.intSq k),
      h.var_le k]
      with ω hSY hSV hVk hYb hY_ce hY0 hSq_ce hSq_le
    let ν := condExpKernel μ (ℱ k) ω
    have heq : E (k + 1) =ᵐ[ν] fun y =>
        Real.cosh (l * ‖MatrixFreedman.total Y k ω + Y k y‖) *
          Real.exp (-g * (MatrixFreedman.total V k ω + V k ω)) := by
      filter_upwards [hSY, hSV, hVk] with y hyS hyV hyVk
      unfold MatrixFreedman.total at hyS hyV
      simp only [E, pinelisProcess, MatrixFreedman.total, Finset.sum_range_succ,
        hyS, hyV, hyVk]
    have hcosh_int : Integrable
        (fun y => Real.cosh (l * ‖MatrixFreedman.total Y k ω + Y k y‖)) ν := by
      have hsm : StronglyMeasurable
          (fun y => Real.cosh (l * ‖MatrixFreedman.total Y k ω + Y k y‖)) :=
        Real.continuous_cosh.comp_stronglyMeasurable
          (stronglyMeasurable_const.mul (stronglyMeasurable_const.add hY_sm).norm)
      refine Integrable.of_bound hsm.aestronglyMeasurable
        (Real.exp (l * (‖MatrixFreedman.total Y k ω‖ + L))) ?_
      filter_upwards [hYb] with y hyb
      rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
      have hnorm : ‖MatrixFreedman.total Y k ω + Y k y‖ ≤
          ‖MatrixFreedman.total Y k ω‖ + L :=
        (norm_add_le _ _).trans (add_le_add_right hyb _)
      have hmul := mul_le_mul_of_nonneg_left hnorm hl
      linarith [Real.exp_le_exp.mpr hmul,
        Real.exp_le_exp.mpr (show -(l * ‖MatrixFreedman.total Y k ω + Y k y‖) ≤
          l * (‖MatrixFreedman.total Y k ω‖ + L) by
          linarith [mul_nonneg hl (norm_nonneg (MatrixFreedman.total Y k ω + Y k y))])]
    have hint_E : Integrable (E (k + 1)) ν :=
      (hcosh_int.mul_const _).congr heq.symm
    refine ⟨hint_E, ?_⟩
    rw [integral_congr_ae heq, integral_mul_const]
    have hz_ν : (∫ y, Y k y ∂ν) = 0 := by
      rw [← hY_ce, hY0]; rfl
    have hsq_ν : (∫ y, ‖Y k y‖ ^ 2 ∂ν) ≤ V k ω := by
      rw [← hSq_ce]; exact hSq_le
    have hstep_ν := cosh_fiber_integral hY_sm hYb hz_ν henv (MatrixFreedman.total Y k ω)
    calc
      (∫ y, Real.cosh (l * ‖MatrixFreedman.total Y k ω + Y k y‖) ∂ν) *
          Real.exp (-g * (MatrixFreedman.total V k ω + V k ω))
        ≤ (Real.cosh (l * ‖MatrixFreedman.total Y k ω‖) *
            Real.exp (g * ∫ y, ‖Y k y‖ ^ 2 ∂ν)) *
            Real.exp (-g * (MatrixFreedman.total V k ω + V k ω)) :=
          mul_le_mul_of_nonneg_right hstep_ν (Real.exp_pos _).le
      _ ≤ (Real.cosh (l * ‖MatrixFreedman.total Y k ω‖) * Real.exp (g * V k ω)) *
            Real.exp (-g * (MatrixFreedman.total V k ω + V k ω)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq_ν hg))
            (Real.cosh_pos _).le
      _ = E k ω := by
          simp only [E, pinelisProcess, mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hi (k : ℕ) : Integrable (E k) μ := by
    induction k with
    | zero =>
      have heq0 : E 0 = fun _ => (1 : ℝ) := funext (pinelisProcess_zero Y V l g)
      rw [heq0]
      exact integrable_const 1
    | succ k ih => exact (hstep k ih).1
  exact supermartingale_nat (fun k => h.adapted_pinelis l g k) hi fun k => (hstep k (hi k)).2

/-- Joint crossing event `{∃ k ≤ N, t ≤ ‖∑_{i < k} Y_i‖ ∧ ∑_{i < k} V_i ≤ v}`. -/
def hilbertEvent (Y : ℕ → Ω → H) (V : ℕ → Ω → ℝ) (N : ℕ) (t v : ℝ) : Set Ω :=
  {ω | ∃ k ≤ N, t ≤ ‖MatrixFreedman.total Y k ω‖ ∧ MatrixFreedman.total V k ω ≤ v}

private theorem hilbert_master_maximal {Y : ℕ → Ω → H} {V : ℕ → Ω → ℝ} {L l g t v : ℝ}
    (h : HilbertDifferences μ ℱ Y V L) (hl : 0 ≤ l) (hg : 0 ≤ g)
    (henv : ∀ r : ℝ, |r| ≤ L → Real.exp (l * r) ≤ 1 + l * r + g * r ^ 2)
    (N : ℕ) :
    μ.real (hilbertEvent Y V N t v) ≤ 2 * Real.exp (-(l * t) + g * v) := by
  have hs := pinelis_supermartingale h hl hg henv
  let a := Real.exp (l * t - g * v) / 2
  have ha : 0 < a := by unfold a; positivity
  have hcross := MatrixFreedman.crossing hs
    (fun k => Eventually.of_forall fun ω => pinelisProcess_nonneg Y V l g k ω)
    ha (n := N) (s := hilbertEvent Y V N t v) ?_
  · have h0 : (∫ ω, pinelisProcess Y V l g 0 ω ∂μ) = 1 := by simp
    rw [h0] at hcross
    refine hcross.trans (le_of_eq ?_)
    unfold a
    rw [div_div_eq_mul_div, one_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    ring
  · refine Eventually.of_forall fun ω hω => ?_
    rcases hω with ⟨k, hk, ht_le, hv_le⟩
    refine ⟨k, hk, ?_⟩
    unfold a pinelisProcess
    rw [sub_eq_add_neg, Real.exp_add, div_eq_inv_mul, mul_comm (2 : ℝ)⁻¹, mul_assoc]
    have hcosh : Real.exp (l * t) * (2 : ℝ)⁻¹ ≤
        Real.cosh (l * ‖MatrixFreedman.total Y k ω‖) := by
      rw [Real.cosh_eq]
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le hl)
      have hpos := (Real.exp_pos (-(l * ‖MatrixFreedman.total Y k ω‖))).le
      linarith
    have hexpV : Real.exp (-(g * v)) ≤ Real.exp (-g * MatrixFreedman.total V k ω) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hv_le hg]
    calc
      Real.exp (l * t) * (Real.exp (-(g * v)) * (2 : ℝ)⁻¹)
        = (Real.exp (l * t) * (2 : ℝ)⁻¹) * Real.exp (-(g * v)) := by ring
      _ ≤ Real.cosh (l * ‖MatrixFreedman.total Y k ω‖) *
            Real.exp (-g * MatrixFreedman.total V k ω) :=
          mul_le_mul hcosh hexpV (Real.exp_pos _).le (Real.cosh_pos _).le

/-- **Time-uniform Pinelis Hilbert-martingale Freedman inequality** on a complete real Hilbert space `H` over standard Borel `Ω`
(dimension-free, maximal up to horizon `N`). -/
theorem hilbert_freedman_maximal {Y : ℕ → Ω → H} {V : ℕ → Ω → ℝ} {L v t : ℝ}
    (h : HilbertDifferences μ ℱ Y V L) (hv : 0 < v) (ht : 0 ≤ t) (N : ℕ) :
    μ.real (hilbertEvent Y V N t v) ≤ 2 * MatrixFreedman.bernstein v L t := by
  have hd := matrixBernsteinMgfRate_den_optimizingLambda_pos hv h.nonneg_L ht
  unfold MatrixFreedman.bernstein


  rw [← matrixBernstein_chernoffExponent_optimizingLambda hv h.nonneg_L ht]
  exact hilbert_master_maximal h
    (matrixBernsteinOptimizingLambda_nonneg hv.le h.nonneg_L ht)
    (matrixBernsteinMgfRate_nonneg hd.le)
    (fun _ hx => MatrixFreedman.bernstein_envelope h.nonneg_L
      (matrixBernsteinOptimizingLambda_nonneg hv.le h.nonneg_L ht) (le_trans (le_abs_self _) hx) hd) N

/-- **Time-uniform Pinelis Hilbert-martingale Bennett inequality** on a complete real Hilbert space `H` over standard Borel `Ω`. -/
theorem hilbert_freedman_bennett_maximal {Y : ℕ → Ω → H} {V : ℕ → Ω → ℝ} {L v t : ℝ}
    (h : HilbertDifferences μ ℱ Y V L) (hv : 0 < v) (hL : 0 < L) (ht : 0 ≤ t) (N : ℕ) :
    μ.real (hilbertEvent Y V N t v) ≤
      2 * Real.exp (-(v / L ^ 2) * HilbertOperatorBernstein.bennettRate (L * t / v)) := by
  let l := Real.log (1 + L * t / v) / L
  have hl : 0 ≤ l :=
    div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) hL.le
  have hg : 0 ≤ (Real.exp (l * L) - 1 - l * L) / L ^ 2 :=
    div_nonneg (by linarith [Real.add_one_le_exp (l * L)]) (sq_nonneg _)
  have he : Real.exp (l * L) = 1 + L * t / v := by
    unfold l
    rw [div_mul_cancel₀ _ hL.ne', Real.exp_log (by positivity)]
  refine (hilbert_master_maximal h hl hg
    (fun _ => HilbertOperatorBernstein.bennett_envelope hL hl) N).trans (le_of_eq ?_)
  rw [he]
  congr 2
  unfold l HilbertOperatorBernstein.bennettRate
  field_simp
  ring

end HilbertMartingale

/-! ## 3. Infinite-dimensional intrinsic-dimension self-adjoint operator Freedman (Minsker 2017) -/

section OperatorMartingale

section SectionCompression

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (b : HilbertBasis ι ℝ H) (s : Finset ι)

private def sIdx : Fin s.card ↪ ι :=
  s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

private theorem sum_sIdx {E : Type*} [AddCommMonoid E] (f : ι → E) :
    ∑ i, f (sIdx s i) = ∑ j ∈ s, f j :=
  (Equiv.sum_comp s.equivFin.symm (fun j : s => f j)).trans (s.sum_attach f)

private def sSynth (x : Fin s.card → ℝ) : H :=
  ∑ i, x i • b (sIdx s i)

private theorem norm_sSynth (x : Fin s.card → ℝ) :
    ‖sSynth b s x‖ = ‖WithLp.toLp 2 x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  have ho := b.orthonormal.comp _ (sIdx s).injective
  simp only [Real.norm_eq_abs, sq_abs]
  simpa only [Function.comp_apply, sSynth, conj_trivial, WithLp.ofLp_toLp,
    sq] using ho.inner_sum x x Finset.univ

/-- Self-contained finite-section compression `(H →L[ℝ] H) →L[ℝ] Mat s.card`. -/
def sectionCompression : (H →L[ℝ] H) →L[ℝ] Matrix (Fin s.card) (Fin s.card) ℝ where
  toFun A := Matrix.of fun i j => ⟪b (sIdx s i), A (b (sIdx s j))⟫
  map_add' A B := by ext; simp [inner_add_right]
  map_smul' r A := by ext; simp [inner_smul_right]
  cont := continuous_matrix fun i j => by simp only [Matrix.of_apply]; fun_prop

private theorem sCompress_apply (A : H →L[ℝ] H) (x : Fin s.card → ℝ) (i : Fin s.card) :
    (sectionCompression b s A *ᵥ x) i = ⟪b (sIdx s i), A (sSynth b s x)⟫ := by
  change (∑ j, ⟪b (sIdx s i), A (b (sIdx s j))⟫ * x j) = _
  simp only [sSynth, map_sum, map_smul, inner_sum, inner_smul_right, mul_comm]

private theorem sCompress_contract (A : H →L[ℝ] H) (x : Fin s.card → ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) (sectionCompression b s A) (WithLp.toLp 2 x)‖ ≤
      ‖A (sSynth b s x)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, toEuclideanCLM_toLp, WithLp.ofLp_toLp]
  simp_rw [sCompress_apply]
  exact (b.orthonormal.comp _ (sIdx s).injective).sum_inner_products_le _

theorem norm_sectionCompression_le (A : H →L[ℝ] H) :
    ‖sectionCompression b s A‖ ≤ ‖A‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    (sCompress_contract b s A x.ofLp).trans ?_
  simpa only [norm_sSynth, WithLp.toLp_ofLp] using A.le_opNorm (sSynth b s x.ofLp)

private theorem sCompress_symm (A : H →L[ℝ] H)
    (ha : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) : (sectionCompression b s A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  change ⟪b (sIdx s j), A (b (sIdx s i))⟫ = ⟪b (sIdx s i), A (b (sIdx s j))⟫
  rw [real_inner_comm, ha]

private def sQuad {m : ℕ} (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => x ⬝ᵥ A *ᵥ x
      map_add' := by intros; simp [add_mulVec, dotProduct_add]
      map_smul' := by intros; simp [smul_mulVec, dotProduct_smul] }

private theorem sQuad_sq (A : H →L[ℝ] H) (ha : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (x : Fin s.card → ℝ) :
    sQuad x (sectionCompression b s A ^ 2) ≤ ‖A (sSynth b s x)‖ ^ 2 := by
  let M := sectionCompression b s A
  have hM : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (sCompress_symm b s A ha).eq
  have he : x ᵥ* M = M *ᵥ x := by simpa only [hM] using vecMul_transpose M x
  change x ⬝ᵥ (M ^ 2) *ᵥ x ≤ _
  rw [sq, ← mulVec_mulVec, dotProduct_mulVec, he]
  have h := pow_le_pow_left₀ (norm_nonneg _) (sCompress_contract b s A x) 2
  rw [EuclideanSpace.norm_sq_eq, toEuclideanCLM_toLp, WithLp.ofLp_toLp] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  simpa only [dotProduct, sq, M] using h

private theorem sQuad_diag (w : ι → ℝ) (x : Fin s.card → ℝ) :
    (∑' j, w j * (b.repr (sSynth b s x) j) ^ 2) =
      sQuad x (Matrix.diagonal (fun i => w (sIdx s i))) := by
  classical
  rw [tsum_eq_sum (s := s), ← sum_sIdx]
  · change _ = x ⬝ᵥ Matrix.diagonal (fun i => w (sIdx s i)) *ᵥ x
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : b.repr (sSynth b s x) (sIdx s i) = x i := by
      rw [b.repr_apply_apply]
      exact (b.orthonormal.comp _ (sIdx s).injective).inner_right_fintype x i
    rw [hi, mulVec_diagonal]
    ring
  · intro j hj
    have hne (i : Fin s.card) : j ≠ sIdx s i := fun h =>
      hj (h.symm ▸ (s.equivFin.symm i).property)
    rw [b.repr_apply_apply]
    simp [sSynth, inner_sum, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal, hne]

private theorem eventually_sectionCompression (A : H →L[ℝ] H) {t : ℝ}
    (ht : 0 ≤ t) (ha : t < ‖A‖) :
    ∀ᶠ u in atTop, t < ‖sectionCompression b u A‖ := by
  obtain ⟨x, hx⟩ : ∃ x, t * ‖x‖ < ‖A x‖ := by
    by_contra! h
    exact ha.not_ge (A.opNorm_le_bound ht h)
  let p (u : Finset ι) (z : H) := ∑ j ∈ u, b.repr z j • b j
  have hp (z : H) : Tendsto (fun u => p u z) atTop (𝓝 z) := b.hasSum_repr z
  have hlim : ‖A x‖ * (t * ‖x‖) < ‖⟪A x, A x⟫‖ := by
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_lt_mul_of_pos_left hx (lt_of_le_of_lt (by positivity) hx)
  have hl := (hp (A x)).norm.mul (tendsto_const_nhds (x := t) |>.mul (hp x).norm)
  have hr := ((hp (A x)).inner (𝕜 := ℝ) ((A.continuous.tendsto x).comp (hp x))).norm
  filter_upwards [hl.eventually_lt hr hlim] with u hs
  change ‖p u (A x)‖ * (t * ‖p u x‖) < ‖⟪p u (A x), A (p u x)⟫‖ at hs
  let c (z : H) (i : Fin u.card) := b.repr z (sIdx u i)
  have hpc (z : H) : p u z = sSynth b u (c z) := (sum_sIdx u (fun j => b.repr z j • b j)).symm
  have he : ⟪p u (A x), A (p u x)⟫ =
      ⟪WithLp.toLp 2 (c (A x)), toEuclideanCLM (𝕜 := ℝ) (sectionCompression b u A)
        (WithLp.toLp 2 (c x))⟫ := by
    rw [hpc, hpc, inner_toEuclideanCLM, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    unfold dotProduct
    simp_rw [sCompress_apply]
    rw [sSynth, sum_inner]
    simp only [real_inner_smul_left]
  rw [he, hpc, hpc, norm_sSynth, norm_sSynth] at hs
  by_contra! h
  exact hs.not_ge ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((toEuclideanCLM (𝕜 := ℝ) (sectionCompression b u A)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)))

private theorem pass_to_section_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Countable ι] (S : Ω → H →L[ℝ] H) {t r : ℝ}
    (ht : 0 ≤ t) (hr : 0 ≤ r)
    (h : ∀ u : Finset ι, μ.real {ω | t < ‖sectionCompression b u (S ω)‖} ≤ r) :
    μ.real {ω | t < ‖S ω‖} ≤ r := by
  let E (u : Finset ι) := {ω | ∀ v ≥ u, t < ‖sectionCompression b v (S ω)‖}
  have hm : Monotone E := fun _ _ huv _ hw v hv => hw v (huv.trans hv)
  have hsub : {ω | t < ‖S ω‖} ⊆ ⋃ u, E u := fun ω hw =>
    Set.mem_iUnion.mpr (eventually_atTop.mp (eventually_sectionCompression b (S ω) ht hw))
  apply ENNReal.toReal_le_of_le_ofReal hr
  refine (measure_mono hsub).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun u => (measure_mono (show E u ⊆ {ω | t < ‖sectionCompression b u (S ω)‖}
    from fun _ hw => hw u le_rfl)).trans ?_
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hr).mpr (h u)

end SectionCompression

variable {Ω H ι : Type*} {m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Self-adjoint operator martingale differences with a fixed summable diagonal
variance majorant along a `HilbertBasis ι ℝ H` (expressed on `condExpKernel` fibers so a
single null-set witness covers all test vectors `x : H` simultaneously). -/
structure OperatorMartingaleData (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    (Z : ℕ → Ω → H →L[ℝ] H) (b : HilbertBasis ι ℝ H) (w : ι → ℝ)
    (N : ℕ) (v L : ℝ) : Prop where
  adapted : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k)
  centered : ∀ k, μ[Z k | ℱ k] =ᵐ[μ] 0
  symmetric : ∀ k, ∀ᵐ ω ∂μ, ∀ x y, ⟪Z k ω x, y⟫ = ⟪x, Z k ω y⟫
  bound : ∀ k, ∀ᵐ ω ∂μ, ‖Z k ω‖ ≤ L
  nonneg_L : 0 ≤ L
  pos_v : 0 < v
  weights : ∀ j, 0 ≤ w j ∧ w j ≤ v
  summable : Summable w
  variance_le : ∀ᵐ ω ∂μ, ∀ x : H,
    (∑ k ∈ Finset.range N, ∫ y, ‖Z k y x‖ ^ 2 ∂condExpKernel μ (ℱ k) ω) ≤
      ∑' j, w j * (b.repr x j) ^ 2

omit [CompleteSpace H] in
lemma OperatorMartingaleData.intZ {Z : ℕ → Ω → H →L[ℝ] H} {b : HilbertBasis ι ℝ H}
    {w : ι → ℝ} {N : ℕ} {v L : ℝ}
    (h : OperatorMartingaleData μ ℱ Z b w N v L) (k : ℕ) :
    Integrable (Z k) μ :=
  Integrable.of_bound ((h.adapted k).mono (ℱ.le _)).aestronglyMeasurable L (h.bound k)

private theorem operator_section_bound {Z : ℕ → Ω → H →L[ℝ] H} {b : HilbertBasis ι ℝ H}
    {w : ι → ℝ} {N : ℕ} {v L t : ℝ}
    (h : OperatorMartingaleData μ ℱ Z b w N v L) (s : Finset ι)
    (ht : Real.sqrt v + L / 3 ≤ t) :
    μ.real {ω | t < ‖sectionCompression b s (MatrixFreedman.total Z N ω)‖} ≤
      8 * ((∑' j, w j) / v) * MatrixFreedman.bernstein v L t := by
  have hv := h.pos_v
  have hL := h.nonneg_L
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hw (j : ι) := (h.weights j).1
  by_cases hs : 0 < s.card
  · let X : ℕ → Ω → Matrix (Fin s.card) (Fin s.card) ℝ :=
      fun k ω => sectionCompression b s (Z k ω)
    let V : Matrix (Fin s.card) (Fin s.card) ℝ :=
      Matrix.diagonal fun i => w (sIdx s i)
    have hX_adapt (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (X k) :=
      (sectionCompression b s).continuous.comp_stronglyMeasurable (h.adapted k)
    have hX_herm (k : ℕ) : ∀ᵐ ω ∂μ, (X k ω).IsHermitian :=
      (h.symmetric k).mono fun _ ha => sCompress_symm b s _ ha
    have hX_int (k : ℕ) : Integrable (X k) μ :=
      (sectionCompression b s).integrable_comp (h.intZ k)
    have hX_bound (k : ℕ) : ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ L :=
      (h.bound k).mono fun _ ha => (norm_sectionCompression_le b s _).trans ha
    have hX_sq (k : ℕ) : Integrable (fun ω => (X k ω) ^ 2) μ := by
      refine Integrable.of_bound ((hX_int k).aestronglyMeasurable.pow 2) (L ^ 2) ?_
      filter_upwards [hX_bound k] with ω hb
      rw [sq, sq]
      exact (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) hb)
    have hX_cent (k : ℕ) : μ[X k | ℱ k] =ᵐ[μ] 0 := by
      filter_upwards [(sectionCompression b s).comp_condExp_comm (m := ℱ k) (h.intZ k),
        h.centered k] with ω hc hz
      rw [Function.comp_apply, hz, Pi.zero_apply, map_zero] at hc
      exact hc.symm
    have hDiff : MatrixFreedman.Differences μ ℱ X :=
      ⟨hX_adapt, hX_herm, hX_int, hX_sq, hX_cent⟩
    have hV_psd : V.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun _ => hw _
    have hV_norm : ‖V‖ ≤ v := by
      unfold V
      rw [l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg hv.le).mpr fun i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw _)]
        exact (h.weights _).2
    have hV_le : ∀ᵐ ω ∂μ,
        MatrixFreedman.total (MatrixFreedman.variance μ ℱ X) N ω ≤ V := by
      have hce_all : ∀ᵐ ω ∂μ, ∀ k < N,
          MatrixFreedman.variance μ ℱ X k ω =
            ∫ y, (X k y) ^ 2 ∂condExpKernel μ (ℱ k) ω := by
        rw [ae_all_iff]
        intro k
        filter_upwards [condExp_ae_eq_integral_condExpKernel (ℱ.le k) (hX_sq k)] with ω hce _
        exact hce
      have hsq_int_all : ∀ᵐ ω ∂μ, ∀ k < N,
          Integrable (fun y => (X k y) ^ 2) (condExpKernel μ (ℱ k) ω) := by
        rw [ae_all_iff]
        intro k
        filter_upwards [(hX_sq k).condExpKernel_ae (m := ℱ k)] with ω hi _
        exact hi
      have hsym_all : ∀ᵐ ω ∂μ, ∀ k < N,
          ∀ᵐ y ∂condExpKernel μ (ℱ k) ω, ∀ u w', ⟪Z k y u, w'⟫ = ⟪u, Z k y w'⟫ := by
        rw [ae_all_iff]
        intro k
        filter_upwards [MatrixFreedman.ae_fiber (μ := μ) (ℱ.le k) (h.symmetric k)] with ω hs' _
        exact hs'
      have hbnd_all : ∀ᵐ ω ∂μ, ∀ k < N,
          ∀ᵐ y ∂condExpKernel μ (ℱ k) ω, ‖Z k y‖ ≤ L := by
        rw [ae_all_iff]
        intro k
        filter_upwards [MatrixFreedman.ae_fiber (μ := μ) (ℱ.le k) (h.bound k)] with ω hb' _
        exact hb'
      have hpsd_all : ∀ᵐ ω ∂μ, ∀ k < N,
          (MatrixFreedman.variance μ ℱ X k ω).PosSemidef := by
        rw [ae_all_iff]
        intro k
        filter_upwards [hDiff.psd k] with ω hp _
        exact hp
      filter_upwards [h.variance_le, hce_all, hsq_int_all, hsym_all, hbnd_all, hpsd_all]
        with ω hvar hce hsq_i hsym_f hbnd_f hpsd_k
      have htot_herm :
          (MatrixFreedman.total (MatrixFreedman.variance μ ℱ X) N ω).IsHermitian := by
        unfold MatrixFreedman.total Matrix.IsHermitian
        rw [conjTranspose_sum]
        exact Finset.sum_congr rfl fun k hk =>
          (hpsd_k k (Finset.mem_range.mp hk)).isHermitian.eq
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hV_psd.isHermitian.sub htot_herm, fun x => ?_⟩
      rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
      change sQuad x (MatrixFreedman.total (MatrixFreedman.variance μ ℱ X) N ω) ≤ sQuad x V
      unfold MatrixFreedman.total V
      rw [map_sum, ← sQuad_diag b s w x]
      refine le_trans (Finset.sum_le_sum fun k hk => ?_) (hvar (sSynth b s x))
      have hkN : k < N := Finset.mem_range.mp hk
      rw [hce k hkN, ← (sQuad x).integral_comp_comm (hsq_i k hkN)]
      have hdom : Integrable (fun y => ‖Z k y (sSynth b s x)‖ ^ 2)
          (condExpKernel μ (ℱ k) ω) := by
        have hsm_z : StronglyMeasurable (fun y => ‖Z k y (sSynth b s x)‖ ^ 2) :=
          (((ContinuousLinearMap.apply ℝ H (sSynth b s x)).continuous.comp_stronglyMeasurable
            ((h.adapted k).mono (ℱ.le _))).norm.pow 2)
        refine Integrable.of_bound hsm_z.aestronglyMeasurable
          ((L * ‖sSynth b s x‖) ^ 2) ?_
        filter_upwards [hbnd_f k hkN] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (((Z k y).le_opNorm (sSynth b s x)).trans
            (mul_le_mul_of_nonneg_right hy (norm_nonneg _))) 2
      exact integral_mono_ae ((sQuad x).integrable_comp (hsq_i k hkN)) hdom
        ((hsym_f k hkN).mono fun y hsym_y => sQuad_sq b s (Z k y) hsym_y x)
    have htr : trace V ≤ ∑' j, w j := by
      simp only [V, trace_diagonal, sum_sIdx]
      exact h.summable.sum_le_tsum _ fun i _ => hw i
    have hfin := MatrixFreedman.intrinsic_freedman_norm hs hDiff hX_bound
      (n := N) hV_psd hV_le hV_norm hv hL ht
    have hbern_nn : 0 ≤ MatrixFreedman.bernstein v L t := by
      unfold MatrixFreedman.bernstein
      positivity
    refine le_trans ?_ (hfin.trans ?_)
    · apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro ω hω
      change t < ‖sectionCompression b s (MatrixFreedman.total Z N ω)‖ at hω
      unfold MatrixFreedman.total at hω ⊢
      rw [map_sum] at hω
      exact hω.le
    · gcongr
  · have : IsEmpty (Fin s.card) := ⟨fun i => hs (Nat.zero_lt_of_lt i.isLt)⟩
    have hz (A : H →L[ℝ] H) : sectionCompression b s A = 0 := Subsingleton.elim _ _
    have hbern_nn : 0 ≤ MatrixFreedman.bernstein v L t := by
      unfold MatrixFreedman.bernstein
      positivity
    have hd_nn : 0 ≤ ∑' j, w j := tsum_nonneg hw
    simp only [hz, norm_zero, not_lt.mpr ht0, Set.ofPred_false, measureReal_empty]
    positivity

/-- Fixed-time bound on the operator norm at `N`. The effective trace
`(∑' j, w j) / v` comes from a fixed diagonal variance majorant, uniform over
directions on a common probability-one event. A path-dependent bound alone does
not supply this hypothesis. -/
theorem operator_freedman [Countable ι]
    {Z : ℕ → Ω → H →L[ℝ] H} {b : HilbertBasis ι ℝ H}
    {w : ι → ℝ} {N : ℕ} {v L t : ℝ}
    (h : OperatorMartingaleData μ ℱ Z b w N v L)
    (ht : Real.sqrt v + L / 3 ≤ t) :
    μ.real {ω | t < ‖MatrixFreedman.total Z N ω‖} ≤
      8 * ((∑' j, w j) / v) * MatrixFreedman.bernstein v L t := by
  have hv := h.pos_v
  have ht0 : 0 ≤ t := le_trans (by positivity [h.nonneg_L]) ht
  have hw : 0 ≤ ∑' j, w j := tsum_nonneg fun j => (h.weights j).1
  have hbern_nn : 0 ≤ MatrixFreedman.bernstein v L t := by
    unfold MatrixFreedman.bernstein
    positivity
  exact pass_to_section_limit b μ _ ht0 (by positivity)
    fun s => operator_section_bound h s ht

end OperatorMartingale

end SomeBounds.HilbertMartingaleFreedman
end
