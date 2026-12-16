import SomeBounds.Gaussian.ChevetGauss

/-!
# Symmetrization

For independent records `z_i ∼ P_i` (not necessarily identically distributed) and a finite class `\{f_θ\}` of bounded measurable maps into a
Banach space,
`\E\max_θ‖∑_i(f_θ(z_i) - P_if_θ)‖ ≤ 2\,\E_ε\E\max_θ‖∑_iε_if_θ(z_i)‖`.

The proof is the ghost-sample argument:
1. `∑(f(z_i) - Pf) = \E_{z'}∑(f(z_i) - f(z'_i))`, then Jensen.
2. Swapping `z_i ↔ z'_i` where `ε_i = -1` preserves `∏_iP_i ⊗ ∏_iP_i`.
3. The triangle inequality.

A finite class is the base case. The countable class follows by monotone convergence over finite
subclasses.
-/

open MeasureTheory Set

noncomputable section

namespace BanachChevet

variable {n : ℕ} {Z E Θ : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Fintype Θ] [Nonempty Θ]

/-- The coordinatewise swap `(z, z') ↦ (z̃, z̃')`, exchanging `z_i, z'_i` where `ε_i = false`. -/
def swapε (ε : Fin n → Bool) (p : (Fin n → Z) × (Fin n → Z)) : (Fin n → Z) × (Fin n → Z) :=
  (fun i => if ε i then p.1 i else p.2 i, fun i => if ε i then p.2 i else p.1 i)

theorem measurePreserving_swapε (P : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (P i)]
    (ε : Fin n → Bool) :
    MeasurePreserving (swapε ε) ((Measure.pi P).prod (Measure.pi P))
      ((Measure.pi P).prod (Measure.pi P)) := by
  set e := MeasurableEquiv.arrowProdEquivProdArrow Z Z (Fin n)
  have he := measurePreserving_arrowProdEquivProdArrow Z Z (Fin n) (fun i => P i) (fun i => P i)
  have hmid : MeasurePreserving (fun (w : Fin n → Z × Z) i => if ε i then w i else (w i).swap)
      (Measure.pi fun i : Fin n => (P i).prod (P i)) (Measure.pi fun i : Fin n => (P i).prod (P i)) := by
    refine measurePreserving_pi (fun i => (P i).prod (P i)) (fun i => (P i).prod (P i))
      (f := fun i x => if ε i then x else x.swap) fun i => ?_
    cases h : ε i
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Measure.measurePreserving_swap
    · simp only [↓reduceIte]; exact MeasurePreserving.id _
  have h := he.comp (hmid.comp he.symm)
  convert h using 1
  funext p
  simp only [Function.comp, swapε]
  ext i <;> by_cases h' : ε i <;>
    simp [h', MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

/-- `max_θ` over the finite class. -/
def supθ (g : Θ → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty g

theorem le_supθ (g : Θ → ℝ) (θ : Θ) : g θ ≤ supθ g := Finset.le_sup' g (Finset.mem_univ θ)

theorem supθ_le {g : Θ → ℝ} {b : ℝ} (h : ∀ θ, g θ ≤ b) : supθ g ≤ b :=
  Finset.sup'_le _ _ fun θ _ => h θ

theorem measurable_supθ {α : Type*} [MeasurableSpace α] {g : Θ → α → ℝ} (hg : ∀ θ, Measurable (g θ)) :
    Measurable fun a => supθ fun θ => g θ a := by
  have := Finset.measurable_sup' (s := (Finset.univ : Finset Θ)) Finset.univ_nonempty (f := g)
    (fun θ _ => hg θ)
  have e : (fun a => supθ fun θ => g θ a) = Finset.univ.sup' Finset.univ_nonempty g := by
    funext a; simp [supθ, Finset.sup'_apply]
  rw [e]; exact this

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem measurable_norm_sum {α : Type*} [MeasurableSpace α] {g : Fin n → α → E}
    (hg : ∀ i, StronglyMeasurable (g i)) : Measurable fun a => ‖∑ i, g i a‖ := by
  have h := (Finset.stronglyMeasurable_sum Finset.univ fun i _ => hg i).norm.measurable
  have e : (fun a => ‖∑ i, g i a‖) = fun a => ‖(∑ i, g i) a‖ := by
    funext a; rw [Finset.sum_apply]
  rw [e]; exact h

theorem supθ_nonneg {g : Θ → ℝ} (hg : ∀ θ, 0 ≤ g θ) : 0 ≤ supθ g :=
  (hg _).trans (le_supθ g (Classical.arbitrary Θ))

/-- **Symmetrization**, finite class: `\E\max_θ‖∑_i(f_θ(z_i) - Pf_θ)‖ ≤ 2\E_ε\E\max_θ‖∑_iε_if_θ(z_i)‖`. -/
theorem symmetrization (P : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (P i)] (f : Θ → Z → E)
    (hf : ∀ θ, StronglyMeasurable (f θ)) {B : ℝ} (hB : ∀ θ z, ‖f θ z‖ ≤ B) :
    ∫ z, supθ (fun θ => ‖∑ i, (f θ (z i) - ∫ x, f θ x ∂P i)‖) ∂(Measure.pi P) ≤
      2 * (((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool,
        ∫ z, supθ (fun θ => ‖∑ i, sgnB (ε i) • f θ (z i)‖) ∂(Measure.pi P)) := by
  set πP := Measure.pi P
  set μ2 := πP.prod πP
  -- measurability of the building blocks
  have hfi : ∀ θ i, Integrable (f θ) (P i) := fun θ i =>
    Integrable.of_bound (hf θ).aestronglyMeasurable B (Filter.Eventually.of_forall (hB θ))
  have hcoord : ∀ θ (i : Fin n), StronglyMeasurable fun z : Fin n → Z => f θ (z i) := fun θ i =>
    (hf θ).comp_measurable (measurable_pi_apply i)
  have hmean : ∀ θ (i : Fin n), ∫ z, f θ (z i) ∂πP = ∫ x, f θ x ∂P i := fun θ i => by
    have h := (measurePreserving_eval P i).map_eq
    rw [← integral_map (measurable_pi_apply i).aemeasurable (by rw [h]; exact (hf θ).aestronglyMeasurable), h]
  -- the four suprema
  set S : (Fin n → Z) → ℝ := fun z => supθ fun θ => ‖∑ i, (f θ (z i) - ∫ x, f θ x ∂P i)‖ with hS
  set D : (Fin n → Z) × (Fin n → Z) → ℝ := fun p => supθ fun θ => ‖∑ i, (f θ (p.1 i) - f θ (p.2 i))‖
    with hD
  set Dε : (Fin n → Bool) → (Fin n → Z) × (Fin n → Z) → ℝ := fun ε p =>
    supθ fun θ => ‖∑ i, sgnB (ε i) • (f θ (p.1 i) - f θ (p.2 i))‖ with hDε
  set R : (Fin n → Bool) → (Fin n → Z) → ℝ := fun ε z =>
    supθ fun θ => ‖∑ i, sgnB (ε i) • f θ (z i)‖ with hR
  have hsgn : ∀ b : Bool, ‖sgnB b‖ = 1 := fun b => by cases b <;> simp [sgnB]
  have hDm : Measurable D := measurable_supθ fun θ =>
    (measurable_norm_sum fun i =>
      ((hcoord θ i).comp_measurable measurable_fst).sub ((hcoord θ i).comp_measurable measurable_snd))
  have hRm : ∀ ε, Measurable (R ε) := fun ε => measurable_supθ fun θ =>
    (measurable_norm_sum fun i => (hcoord θ i).const_smul (sgnB (ε i)))
  have hSm : Measurable S := measurable_supθ fun θ =>
    (measurable_norm_sum fun i =>
      (hcoord θ i).sub stronglyMeasurable_const)
  -- uniform bounds
  have hDb : ∀ p, |D p| ≤ n * (B + B) := fun p => by
    have h0 : 0 ≤ D p := supθ_nonneg fun _ => norm_nonneg _
    rw [abs_of_nonneg h0]
    refine supθ_le fun θ => (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖f θ (p.1 i) - f θ (p.2 i)‖ ≤ ∑ _i : Fin n, (B + B) :=
          Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans (add_le_add (hB _ _) (hB _ _))
      _ = n * (B + B) := by simp; ring
  have hRb : ∀ ε z, |R ε z| ≤ n * B := fun ε z => by
    have h0 : 0 ≤ R ε z := supθ_nonneg fun _ => norm_nonneg _
    rw [abs_of_nonneg h0]
    refine supθ_le fun θ => (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖sgnB (ε i) • f θ (z i)‖ ≤ ∑ _i : Fin n, B :=
          Finset.sum_le_sum fun i _ => by rw [norm_smul, hsgn, one_mul]; exact hB _ _
      _ = n * B := by simp
  have hDi : Integrable D μ2 :=
    Integrable.of_bound hDm.aestronglyMeasurable _ (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hDb p)
  have hRi : ∀ ε, Integrable (R ε) πP := fun ε =>
    Integrable.of_bound (hRm ε).aestronglyMeasurable _ (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hRb ε z)
  -- (1) ghost sample and Jensen: `∫S ≤ ∫D`
  have h1 : ∫ z, S z ∂πP ≤ ∫ p, D p ∂μ2 := by
    rw [integral_prod D hDi]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_) ?_
      (Filter.Eventually.of_forall fun z => ?_)
    · exact supθ_nonneg fun _ => norm_nonneg _
    · exact hDi.integral_prod_left
    · refine supθ_le fun θ => ?_
      have hint : ∀ i, Integrable (fun z' : Fin n → Z => f θ (z i) - f θ (z' i)) πP := fun i =>
        (integrable_const _).sub (Integrable.of_bound (hcoord θ i).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun z' => hB _ _))
      have e : ∑ i, (f θ (z i) - ∫ x, f θ x ∂P i) = ∫ z', ∑ i, (f θ (z i) - f θ (z' i)) ∂πP := by
        rw [integral_finsetSum _ fun i _ => hint i]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub (integrable_const _) (Integrable.of_bound (hcoord θ i).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun z' => hB _ _)), integral_const, hmean]
        simp
      rw [e]
      have hDz : Integrable (fun z' => D (z, z')) πP :=
        Integrable.of_bound (hDm.comp measurable_prodMk_left).aestronglyMeasurable _
          (Filter.Eventually.of_forall fun z' => by rw [Real.norm_eq_abs]; exact hDb _)
      exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hDz
        (Filter.Eventually.of_forall fun z' =>
          le_supθ (fun θ => ‖∑ i, (f θ ((z, z').1 i) - f θ ((z, z').2 i))‖) θ))
  -- (2) the swap: `∫D = ∫Dε` for every `ε`
  have hDεm : ∀ ε, Measurable (Dε ε) := fun ε => measurable_supθ fun θ =>
    (measurable_norm_sum fun i =>
      (((hcoord θ i).comp_measurable measurable_fst).sub
        ((hcoord θ i).comp_measurable measurable_snd)).const_smul (sgnB (ε i)))
  have hswap : ∀ ε, ∫ p, D p ∂μ2 = ∫ p, Dε ε p ∂μ2 := fun ε => by
    have hmp := measurePreserving_swapε (n := n) P ε
    have hpt : ∀ p, D (swapε ε p) = Dε ε p := fun p => by
      simp only [hD, hDε, swapε]
      congr 1; funext θ; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      cases h : ε i <;> simp [sgnB]
    calc ∫ p, D p ∂μ2 = ∫ p, D (swapε ε p) ∂μ2 := by
          rw [← integral_map hmp.measurable.aemeasurable hDm.aestronglyMeasurable, hmp.map_eq]
      _ = ∫ p, Dε ε p ∂μ2 := integral_congr_ae (Filter.Eventually.of_forall hpt)
  -- (3) the triangle inequality: `∫Dε ≤ 2∫R`
  have hRfst : ∀ ε, ∫ p, R ε p.1 ∂μ2 = ∫ z, R ε z ∂πP := fun ε => by
    rw [← integral_map measurable_fst.aemeasurable (hRm ε).aestronglyMeasurable,
      (measurePreserving_fst (μ := πP) (ν := πP)).map_eq]
  have hRsnd : ∀ ε, ∫ p, R ε p.2 ∂μ2 = ∫ z, R ε z ∂πP := fun ε => by
    rw [← integral_map measurable_snd.aemeasurable (hRm ε).aestronglyMeasurable,
      (measurePreserving_snd (μ := πP) (ν := πP)).map_eq]
  have h3 : ∀ ε, ∫ p, Dε ε p ∂μ2 ≤ 2 * ∫ z, R ε z ∂πP := fun ε => by
    have hRfi : Integrable (fun p : (Fin n → Z) × (Fin n → Z) => R ε p.1) μ2 :=
      Integrable.of_bound ((hRm ε).comp measurable_fst).aestronglyMeasurable _
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hRb ε _)
    have hRsi : Integrable (fun p : (Fin n → Z) × (Fin n → Z) => R ε p.2) μ2 :=
      Integrable.of_bound ((hRm ε).comp measurable_snd).aestronglyMeasurable _
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hRb ε _)
    have hpt : ∀ p, Dε ε p ≤ R ε p.1 + R ε p.2 := fun p => supθ_le fun θ => by
      have e : ∑ i, sgnB (ε i) • (f θ (p.1 i) - f θ (p.2 i)) =
          ∑ i, sgnB (ε i) • f θ (p.1 i) - ∑ i, sgnB (ε i) • f θ (p.2 i) := by
        rw [← Finset.sum_sub_distrib]; simp only [smul_sub]
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add
        (le_supθ (fun θ => ‖∑ i, sgnB (ε i) • f θ (p.1 i)‖) θ)
        (le_supθ (fun θ => ‖∑ i, sgnB (ε i) • f θ (p.2 i)‖) θ))
    calc ∫ p, Dε ε p ∂μ2 ≤ ∫ p, (R ε p.1 + R ε p.2) ∂μ2 :=
          integral_mono (Integrable.of_bound (hDεm ε).aestronglyMeasurable (n * (B + B))
            (Filter.Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs]
              have h0 : 0 ≤ Dε ε p := supθ_nonneg fun _ => norm_nonneg _
              rw [abs_of_nonneg h0]
              refine supθ_le fun θ => (norm_sum_le _ _).trans ?_
              calc ∑ i, ‖sgnB (ε i) • (f θ (p.1 i) - f θ (p.2 i))‖ ≤ ∑ _i : Fin n, (B + B) :=
                    Finset.sum_le_sum fun i _ => by
                      rw [norm_smul, hsgn, one_mul]
                      exact (norm_sub_le _ _).trans (add_le_add (hB _ _) (hB _ _))
                _ = n * (B + B) := by simp; ring))
            (hRfi.add hRsi) hpt
      _ = 2 * ∫ z, R ε z ∂πP := by
          rw [integral_add hRfi hRsi, hRfst, hRsnd]; ring
  -- assemble
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp [Fintype.card_bool]
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hDavg : ∫ p, D p ∂μ2 = ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, ∫ p, Dε ε p ∂μ2 := by
    rw [← Finset.sum_congr rfl fun ε _ => hswap ε, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard]
    field_simp
  calc ∫ z, S z ∂πP ≤ ∫ p, D p ∂μ2 := h1
    _ = ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, ∫ p, Dε ε p ∂μ2 := hDavg
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, 2 * ∫ z, R ε z ∂πP :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => h3 ε) (by positivity)
    _ = 2 * (((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, ∫ z, R ε z ∂πP) := by
        rw [← Finset.mul_sum]; ring

end BanachChevet
