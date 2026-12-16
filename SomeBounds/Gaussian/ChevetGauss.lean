import Mathlib

/-!
# Rademacher to Gaussian comparison

For `Φ : ℝⁿ → ℝ` convex, continuous and positively homogeneous,
`c_γ · \E_ε Φ(ε) ≤ \E_g Φ(g)`, where `ε` is uniform on `\{±1\}ⁿ`, `g ∼ N(0, Iₙ)` and
`c_γ = \E|g_1| = ∫|x|\,dN(0,1) > 0`. In fact `c_γ = \sqrt{2/π}`, but only `c_γ > 0` is used.

The proof averages over sign flips:
1. The Gaussian product law is invariant under each flip `g ↦ δ∘g`.
2. For each `g`, the average over `δ` of `Φ(δ∘g)` equals that of `Φ(δ∘|g|)`, by reindexing.
3. Jensen in `|g|`, for each `δ`.
4. Homogeneity.
-/

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace BanachChevet

variable {n : ℕ}

/-- `±1` from a Boolean. -/
def sgnB (b : Bool) : ℝ := if b then 1 else -1

/-- The sign flip `x ↦ δ∘x`. -/
def flip (δ : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ := fun i => sgnB (δ i) * x i

/-- `\E_ε Φ(ε)` for `ε` uniform on `\{±1\}ⁿ`. -/
def avgSigns (Φ : (Fin n → ℝ) → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ δ : Fin n → Bool, Φ (fun i => sgnB (δ i))

/-- The standard Gaussian product law on `ℝⁿ`. -/
abbrev gaussN (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1

/-- `c_γ = \E|g_1|`. -/
def cAbs : ℝ := ∫ x, |x| ∂gaussianReal 0 1

theorem integrable_abs_gaussian : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  exact this.abs

theorem cAbs_pos : 0 < cAbs := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  unfold cAbs
  rw [integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) integrable_abs_gaussian]
  have hs : Function.support (fun x : ℝ => |x|) = {0}ᶜ := by ext x; simp
  rw [hs, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_singleton,
    measure_univ]
  simp

theorem sgnB_sq (b : Bool) : sgnB b ^ 2 = 1 := by cases b <;> simp [sgnB]

theorem measurePreserving_flip (δ : Fin n → Bool) : MeasurePreserving (flip δ) (gaussN n) (gaussN n) := by
  refine measurePreserving_pi (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
    (f := fun i x => sgnB (δ i) * x) fun i => ⟨measurable_const_mul _, ?_⟩
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp [sgnB_sq]

/-- `|x|` coordinatewise. -/
def absv (x : Fin n → ℝ) : Fin n → ℝ := fun i => |x i|

/-- `flip δ x = flip (δ ⊕ σ(x)) |x|`, `σ(x)_i = (x_i < 0)`. -/
theorem flip_eq_flip_absv (δ : Fin n → Bool) (x : Fin n → ℝ) :
    flip δ x = flip (fun i => xor (δ i) (decide (x i < 0))) (absv x) := by
  funext i
  simp only [flip, absv]
  by_cases h : x i < 0
  · rw [abs_of_neg h]; cases δ i <;> simp [sgnB, h]
  · rw [abs_of_nonneg (not_lt.mp h)]; cases δ i <;> simp [sgnB, h]

/-- **Rademacher to Gaussian**: `c_γ\E_εΦ(ε) ≤ \E_gΦ(g)` for convex, continuous, positively
homogeneous `Φ`. The integrability of `Φ` and of `Φ∘flip δ∘|·|` under `N(0, Iₙ)` are named
hypotheses; they hold, for instance, when `|Φ x| ≤ L∑|x_i|`. -/
theorem rademacher_le_gaussian (Φ : (Fin n → ℝ) → ℝ) (hconv : ConvexOn ℝ univ Φ)
    (hcont : Continuous Φ) (hhom : ∀ t : ℝ, 0 ≤ t → ∀ x, Φ (t • x) = t * Φ x)
    (hintΦ : Integrable Φ (gaussN n))
    (hintA : ∀ δ, Integrable (fun g => Φ (flip δ (absv g))) (gaussN n)) :
    cAbs * avgSigns Φ ≤ ∫ g, Φ g ∂gaussN n := by
  have hflipc : ∀ δ : Fin n → Bool, Continuous (flip (n := n) δ) := fun δ =>
    continuous_pi fun i => continuous_const.mul (continuous_apply i)
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  -- (1) `\E Φ(g) = \E Φ(δ∘g)` for every `δ`
  have hflip : ∀ δ, ∫ g, Φ (flip δ g) ∂gaussN n = ∫ g, Φ g ∂gaussN n := fun δ => by
    have hmp := measurePreserving_flip (n := n) δ
    rw [← integral_map (hflipc δ).measurable.aemeasurable hcont.aestronglyMeasurable, hmp.map_eq]
  have hintF : ∀ δ, Integrable (fun g => Φ (flip δ g)) (gaussN n) := fun δ => by
    have hmp := measurePreserving_flip (n := n) δ
    exact hmp.integrable_comp_of_integrable hintΦ
  -- `\E Φ(g) = \E[\frac1{2ⁿ}∑_δ Φ(δ∘g)]`
  have hA : ∫ g, Φ g ∂gaussN n =
      ∫ g, ((2 : ℝ) ^ n)⁻¹ * ∑ δ : Fin n → Bool, Φ (flip δ g) ∂gaussN n := by
    rw [integral_const_mul, integral_finsetSum _ fun δ _ => hintF δ]
    simp only [hflip, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
  -- (2) reindexing: `∑_δ Φ(δ∘g) = ∑_δ Φ(δ∘|g|)`
  have hB : ∀ g : Fin n → ℝ, ∑ δ : Fin n → Bool, Φ (flip δ g) =
      ∑ δ : Fin n → Bool, Φ (flip δ (absv g)) := fun g => by
    set σ : Fin n → Bool := fun i => decide (g i < 0)
    have hinv : Function.Involutive (fun δ : Fin n → Bool => fun i => xor (δ i) (σ i)) := fun δ => by
      funext i; simp
    refine Fintype.sum_equiv hinv.toPerm _ _ fun δ => ?_
    simp only [Function.Involutive.coe_toPerm]
    rw [flip_eq_flip_absv]
  -- (3) Jensen, for each `δ`
  have habsint : Integrable (absv (n := n)) (gaussN n) := by
    refine Integrable.of_eval fun i => ?_
    exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).integrable_comp_of_integrable
      integrable_abs_gaussian
  have hmean : ∫ g, absv g ∂gaussN n = fun _ => cAbs := by
    funext i
    rw [eval_integral (fun j => (habsint.eval j)) i]
    have h := (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq
    calc ∫ x, absv x i ∂gaussN n = ∫ x, |x i| ∂gaussN n := rfl
      _ = ∫ y, |y| ∂(gaussN n).map (Function.eval i) :=
          (integral_map (φ := Function.eval i) (μ := gaussN n) (measurable_pi_apply i).aemeasurable
            continuous_abs.aestronglyMeasurable).symm
      _ = cAbs := by rw [h]; rfl
  have hJ : ∀ δ, cAbs * Φ (fun i => sgnB (δ i)) ≤ ∫ g, Φ (flip δ (absv g)) ∂gaussN n := fun δ => by
    have hj := ConvexOn.map_integral_le (μ := gaussN n) (s := univ)
      (g := fun x => Φ (flip δ x)) (f := absv)
      (by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
        show Φ (flip δ (a • x + b • y)) ≤ a • Φ (flip δ x) + b • Φ (flip δ y)
        have e : flip δ (a • x + b • y) = a • flip δ x + b • flip δ y := by
          funext i; simp only [flip, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [e]
        exact hconv.2 (mem_univ _) (mem_univ _) ha hb hab)
      (hcont.comp (hflipc δ)).continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) habsint (hintA δ)
    rw [hmean] at hj
    have e : flip δ (fun _ => cAbs) = cAbs • (fun i => sgnB (δ i)) := by
      funext i; simp only [flip, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, hhom cAbs cAbs_pos.le] at hj
    exact hj
  -- assemble
  rw [hA, integral_const_mul, integral_congr_ae (Filter.Eventually.of_forall fun g => hB g)]
  rw [integral_finsetSum _ fun δ _ => hintA δ]
  unfold avgSigns
  rw [mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun δ _ => hJ δ) (by positivity)

end BanachChevet
