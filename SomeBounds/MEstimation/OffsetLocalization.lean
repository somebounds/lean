module

public import Mathlib

/-!
# Localizing an approximate M-estimator by its cost

For a fit minimizing U − G over a convex set C, consider the largest gain
G obtainable at cost at most t, minus t. If this offset at an interior
budget beats both endpoint values by more than the optimization error,
the fitted cost lies strictly between the endpoints. Empty sublevel sets
have value −∞.

This is the abstract part of Proposition 3.3 in *The Deterministic Behavior
of Balancing Weights*. It applies without sampling or smoothness assumptions.
-/

@[expose] public section

open Set Filter Topology
namespace SomeBounds.MEstimation

section Abstract
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The sublevel supremum M(t) = sup_{f ∈ C, U(f) ≤ t} G(f), with sup ∅ = ⊥ (-∞). -/
noncomputable def offsetProfile (C : Set E) (G U : E → ℝ) (t : ℝ) : EReal :=
  ⨆ f : {f : E // f ∈ C ∧ U f ≤ t}, (G f.1 : EReal)

/-- The offset profile ψ(t) = M(t) - t. -/
noncomputable def offsetPsi (C : Set E) (G U : E → ℝ) (t : ℝ) : EReal :=
  offsetProfile C G U t - (t : EReal)

/-- The radius offset function ξ̂(r) = ψ(r²). -/
noncomputable def offsetXi (C : Set E) (G U : E → ℝ) (r : ℝ) : EReal :=
  offsetPsi C G U (r ^ 2)

private lemma ereal_le_neg_iff {x y : EReal} : x ≤ -y ↔ y ≤ -x := by
  rw [← EReal.neg_le_neg_iff (a := -x) (b := y), neg_neg]

private lemma ereal_neg_le_iff {x y : EReal} : -x ≤ y ↔ -y ≤ x := by
  rw [← EReal.neg_le_neg_iff (a := x) (b := -y), neg_neg]

private lemma ereal_coe_mul_bot {a : ℝ} (ha : 0 < a) : (a : EReal) * ⊥ = ⊥ :=
  EReal.mul_bot_of_pos (by exact_mod_cast ha)

omit [AddCommGroup E] [Module ℝ E] in
theorem offsetProfile_mono (C : Set E) (G U : E → ℝ) :
    Monotone (offsetProfile C G U) := by
  intro t₁ t₂ ht
  apply iSup_le
  rintro ⟨f, hfC, hfU⟩
  exact le_iSup (fun g : {g : E // g ∈ C ∧ U g ≤ t₂} => (G g.1 : EReal)) ⟨f, hfC, hfU.trans ht⟩

theorem offsetProfile_concave {C : Set E} {G U : E → ℝ}
    (hC : Convex ℝ C) (hG : ConcaveOn ℝ C G) (hU : ConvexOn ℝ C U)
    (hfin : ∀ t ≥ 0, offsetProfile C G U t < ⊤)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (a : EReal) * offsetProfile C G U t₁ + (b : EReal) * offsetProfile C G U t₂ ≤
      offsetProfile C G U (a * t₁ + b * t₂) := by
  by_cases h1 : offsetProfile C G U t₁ = ⊥
  · rw [h1, ereal_coe_mul_bot ha, EReal.bot_add]
    exact bot_le
  by_cases h2 : offsetProfile C G U t₂ = ⊥
  · rw [h2, ereal_coe_mul_bot hb, EReal.add_bot]
    exact bot_le
  have h1t : offsetProfile C G U t₁ ≠ ⊤ := (hfin t₁ ht₁).ne
  have h2t : offsetProfile C G U t₂ ≠ ⊤ := (hfin t₂ ht₂).ne
  set m₁ := (offsetProfile C G U t₁).toReal
  set m₂ := (offsetProfile C G U t₂).toReal
  have hm₁ : offsetProfile C G U t₁ = (m₁ : EReal) := (EReal.coe_toReal h1t h1).symm
  have hm₂ : offsetProfile C G U t₂ = (m₂ : EReal) := (EReal.coe_toReal h2t h2).symm
  have happrox : ∀ ε > 0, ((a * m₁ + b * m₂ - ε : ℝ) : EReal) ≤
      offsetProfile C G U (a * t₁ + b * t₂) := by
    intro ε hε
    have hex1 : ∃ f₁ ∈ C, U f₁ ≤ t₁ ∧ m₁ - ε < G f₁ := by
      by_contra h
      push Not at h
      have hle : offsetProfile C G U t₁ ≤ ((m₁ - ε : ℝ) : EReal) :=
        iSup_le fun ⟨f, hfC, hfU⟩ => EReal.coe_le_coe_iff.mpr (h f hfC hfU)
      rw [hm₁, EReal.coe_le_coe_iff] at hle
      linarith
    have hex2 : ∃ f₂ ∈ C, U f₂ ≤ t₂ ∧ m₂ - ε < G f₂ := by
      by_contra h
      push Not at h
      have hle : offsetProfile C G U t₂ ≤ ((m₂ - ε : ℝ) : EReal) :=
        iSup_le fun ⟨f, hfC, hfU⟩ => EReal.coe_le_coe_iff.mpr (h f hfC hfU)
      rw [hm₂, EReal.coe_le_coe_iff] at hle
      linarith
    obtain ⟨f₁, hf₁C, hf₁U, hf₁G⟩ := hex1
    obtain ⟨f₂, hf₂C, hf₂U, hf₂G⟩ := hex2
    let f := a • f₁ + b • f₂
    have hfC : f ∈ C := hC hf₁C hf₂C ha.le hb.le hab
    have hfU : U f ≤ a * t₁ + b * t₂ := by
      have hconv := hU.2 hf₁C hf₂C ha.le hb.le hab
      simp only [smul_eq_mul] at hconv
      nlinarith
    have hfG : a * m₁ + b * m₂ - ε ≤ G f := by
      have hconc := hG.2 hf₁C hf₂C ha.le hb.le hab
      simp only [smul_eq_mul] at hconc
      nlinarith
    exact (EReal.coe_le_coe_iff.mpr hfG).trans
      (le_iSup (fun g : {g : E // g ∈ C ∧ U g ≤ a * t₁ + b * t₂} => (G g.1 : EReal))
        ⟨f, hfC, hfU⟩)
  have hbot : offsetProfile C G U (a * t₁ + b * t₂) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (happrox 1 zero_lt_one)
  have htop : offsetProfile C G U (a * t₁ + b * t₂) ≠ ⊤ :=
    (hfin (a * t₁ + b * t₂) (by nlinarith)).ne
  set m := (offsetProfile C G U (a * t₁ + b * t₂)).toReal
  have hm : offsetProfile C G U (a * t₁ + b * t₂) = (m : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hm₁, hm₂, hm, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  by_contra hlt
  push Not at hlt
  have hε : 0 < (a * m₁ + b * m₂ - m) / 2 := by linarith
  have hstep := happrox ((a * m₁ + b * m₂ - m) / 2) hε
  rw [hm, EReal.coe_le_coe_iff] at hstep
  linarith

theorem offsetPsi_concave {C : Set E} {G U : E → ℝ}
    (hC : Convex ℝ C) (hG : ConcaveOn ℝ C G) (hU : ConvexOn ℝ C U)
    (hfin : ∀ t ≥ 0, offsetProfile C G U t < ⊤)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (a : EReal) * offsetPsi C G U t₁ + (b : EReal) * offsetPsi C G U t₂ ≤
      offsetPsi C G U (a * t₁ + b * t₂) := by
  by_cases h1 : offsetProfile C G U t₁ = ⊥
  · simp only [offsetPsi, h1, EReal.bot_sub, ereal_coe_mul_bot ha, EReal.bot_add]
    exact bot_le
  by_cases h2 : offsetProfile C G U t₂ = ⊥
  · simp only [offsetPsi, h2, EReal.bot_sub, ereal_coe_mul_bot hb, EReal.add_bot]
    exact bot_le
  have hconc := offsetProfile_concave hC hG hU hfin ht₁ ht₂ ha hb hab
  have h1t : offsetProfile C G U t₁ ≠ ⊤ := (hfin t₁ ht₁).ne
  have h2t : offsetProfile C G U t₂ ≠ ⊤ := (hfin t₂ ht₂).ne
  set m₁ := (offsetProfile C G U t₁).toReal
  set m₂ := (offsetProfile C G U t₂).toReal
  have hm₁ : offsetProfile C G U t₁ = (m₁ : EReal) := (EReal.coe_toReal h1t h1).symm
  have hm₂ : offsetProfile C G U t₂ = (m₂ : EReal) := (EReal.coe_toReal h2t h2).symm
  rw [hm₁, hm₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hconc
  have hbot : offsetProfile C G U (a * t₁ + b * t₂) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hconc
  have htop : offsetProfile C G U (a * t₁ + b * t₂) ≠ ⊤ :=
    (hfin (a * t₁ + b * t₂) (by nlinarith)).ne
  set m := (offsetProfile C G U (a * t₁ + b * t₂)).toReal
  have hm : offsetProfile C G U (a * t₁ + b * t₂) = (m : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hm, EReal.coe_le_coe_iff] at hconc
  simp only [offsetPsi, hm₁, hm₂, hm, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  nlinarith

omit [AddCommGroup E] [Module ℝ E] in
theorem iSup_offsetXi_eq_neg_iInf {C : Set E} {G U : E → ℝ} (hU_nn : ∀ f ∈ C, 0 ≤ U f) :
    (⨆ r : {r : ℝ // 0 ≤ r}, offsetXi C G U r.1) =
      -(⨅ f : {f : E // f ∈ C}, ((U f.1 - G f.1 : ℝ) : EReal)) := by
  have hneg : -(⨅ f : {f : E // f ∈ C}, ((U f.1 - G f.1 : ℝ) : EReal)) =
      ⨆ f : {f : E // f ∈ C}, ((G f.1 - U f.1 : ℝ) : EReal) := by
    apply le_antisymm
    · rw [ereal_neg_le_iff]
      apply le_iInf
      intro f
      rw [ereal_neg_le_iff]
      have hle := le_iSup (fun g : {g : E // g ∈ C} => ((G g.1 - U g.1 : ℝ) : EReal)) f
      rwa [show -((U f.1 - G f.1 : ℝ) : EReal) = ((G f.1 - U f.1 : ℝ) : EReal) by
        rw [← EReal.coe_neg]; congr 1; ring]
    · apply iSup_le
      intro f
      rw [ereal_le_neg_iff]
      have hle := iInf_le (fun g : {g : E // g ∈ C} => ((U g.1 - G g.1 : ℝ) : EReal)) f
      rwa [show -((G f.1 - U f.1 : ℝ) : EReal) = ((U f.1 - G f.1 : ℝ) : EReal) by
        rw [← EReal.coe_neg]; congr 1; ring]
  rw [hneg]
  apply le_antisymm
  · apply iSup_le
    intro r
    unfold offsetXi offsetPsi
    apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2
    apply iSup_le
    rintro ⟨f, hfC, hfU⟩
    have hle : ((G f - U f : ℝ) : EReal) ≤
        ⨆ g : {g : E // g ∈ C}, ((G g.1 - U g.1 : ℝ) : EReal) :=
      le_iSup (fun g : {g : E // g ∈ C} => ((G g.1 - U g.1 : ℝ) : EReal)) ⟨f, hfC⟩
    have hsplit : (G f : EReal) = ((G f - U f : ℝ) : EReal) + (U f : EReal) := by
      rw [← EReal.coe_add]
      congr 1
      ring
    rw [hsplit]
    exact add_le_add hle (EReal.coe_le_coe_iff.mpr hfU)
  · apply iSup_le
    rintro ⟨f, hfC⟩
    let r : {r : ℝ // 0 ≤ r} := ⟨Real.sqrt (U f), Real.sqrt_nonneg _⟩
    have hr2 : r.1 ^ 2 = U f := Real.sq_sqrt (hU_nn f hfC)
    have hle : ((G f - U f : ℝ) : EReal) ≤ offsetXi C G U r.1 := by
      unfold offsetXi offsetPsi
      rw [hr2, EReal.coe_sub]
      exact EReal.sub_le_sub
        (le_iSup (fun g : {g : E // g ∈ C ∧ U g ≤ U f} => (G g.1 : EReal)) ⟨f, hfC, le_rfl⟩)
        le_rfl
    exact hle.trans (le_iSup (fun r : {r : ℝ // 0 ≤ r} => offsetXi C G U r.1) r)

/-- Abstract two-sided localization (Proposition 3.3, first part). -/
theorem offset_localization_abstract {C : Set E} {G U : E → ℝ}
    (hC_conv : Convex ℝ C) (hG : ConcaveOn ℝ C G) (hU : ConvexOn ℝ C U)
    (hU_nn : ∀ f ∈ C, 0 ≤ U f) :
    let M := offsetProfile C G U
    let ψ := offsetPsi C G U
    let ξ := offsetXi C G U
    let supXi := ⨆ r : {r : ℝ // 0 ≤ r}, ξ r.1
    ((∀ t ≥ 0, M t < ⊤) →
      Monotone M ∧
      (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        (a : EReal) * M t₁ + (b : EReal) * M t₂ ≤ M (a * t₁ + b * t₂) ∧
        (a : EReal) * ψ t₁ + (b : EReal) * ψ t₂ ≤ ψ (a * t₁ + b * t₂))) ∧
    (∀ {ε : ℝ}, 0 ≤ ε → ∀ f ∈ C,
      ((U f - G f : ℝ) : EReal) ≤
        (⨅ g : {g : E // g ∈ C}, ((U g.1 - G g.1 : ℝ) : EReal)) + (ε : EReal) →
      (supXi - (ε : EReal) ≤ ((G f - U f : ℝ) : EReal) ∧
        ((G f - U f : ℝ) : EReal) ≤ ξ (Real.sqrt (U f)) ∧
        ξ (Real.sqrt (U f)) ≤ supXi) ∧
      (∀ rMinus : ℝ, 0 ≤ rMinus → (∀ r ∈ Icc 0 rMinus, ξ r < supXi - (ε : EReal)) → rMinus ^ 2 < U f) ∧
      (∀ rPlus : ℝ, 0 ≤ rPlus → (∀ r : ℝ, rPlus ≤ r → ξ r < supXi - (ε : EReal)) → U f < rPlus ^ 2) ∧
      (∀ tMinus t₀ tPlus : ℝ, 0 ≤ tMinus → tMinus < t₀ → t₀ < tPlus →
        max (ψ tMinus) (ψ tPlus) < ψ t₀ - (ε : EReal) → tMinus < U f ∧ U f < tPlus)) := by
  intro M ψ ξ supXi
  refine ⟨fun hfin => ⟨offsetProfile_mono C G U, fun t₁ ht₁ t₂ ht₂ a b ha hb hab =>
    ⟨offsetProfile_concave hC_conv hG hU hfin ht₁ ht₂ ha hb hab,
      offsetPsi_concave hC_conv hG hU hfin ht₁ ht₂ ha hb hab⟩⟩, ?_⟩
  intro ε hε f hfC hopt
  have hsup_eq : supXi = -(⨅ g : {g : E // g ∈ C}, ((U g.1 - G g.1 : ℝ) : EReal)) :=
    iSup_offsetXi_eq_neg_iInf hU_nn
  have hmid : ((G f - U f : ℝ) : EReal) ≤ ξ (Real.sqrt (U f)) := by
    show ((G f - U f : ℝ) : EReal) ≤ offsetProfile C G U (Real.sqrt (U f) ^ 2) - ((Real.sqrt (U f) ^ 2 : ℝ) : EReal)
    rw [Real.sq_sqrt (hU_nn f hfC), EReal.coe_sub]
    exact EReal.sub_le_sub
      (le_iSup (fun g : {g : E // g ∈ C ∧ U g ≤ U f} => (G g.1 : EReal)) ⟨f, hfC, le_rfl⟩)
      le_rfl
  have htop_le : ξ (Real.sqrt (U f)) ≤ supXi :=
    le_iSup (fun r : {r : ℝ // 0 ≤ r} => ξ r.1) ⟨Real.sqrt (U f), Real.sqrt_nonneg _⟩
  have hsup_ne_bot : supXi ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hmid.trans htop_le)
  have hinf_ne_bot : (⨅ g : {g : E // g ∈ C}, ((U g.1 - G g.1 : ℝ) : EReal)) ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.bot_add] at hopt
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hopt)
  have hsup_ne_top : supXi ≠ ⊤ := by
    intro htop
    rw [hsup_eq] at htop
    have : (⨅ g : {g : E // g ∈ C}, ((U g.1 - G g.1 : ℝ) : EReal)) = ⊥ := by
      have h1 : -(⨅ g : {g : E // g ∈ C}, ((U g.1 - G g.1 : ℝ) : EReal)) = ⊤ := htop
      simpa using congrArg Neg.neg h1
    exact hinf_ne_bot this
  have hlow : supXi - (ε : EReal) ≤ ((G f - U f : ℝ) : EReal) := by
    set s := supXi.toReal
    have hs : supXi = (s : EReal) := (EReal.coe_toReal hsup_ne_top hsup_ne_bot).symm
    have hinf_eq : (⨅ g : {g : E // g ∈ C}, ((U g.1 - G g.1 : ℝ) : EReal)) = ((-s : ℝ) : EReal) := by
      rw [← neg_neg (⨅ g : {g : E // g ∈ C}, ((U g.1 - G g.1 : ℝ) : EReal)), ← hsup_eq, hs,
        ← EReal.coe_neg]
    rw [hinf_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hopt
    rw [hs, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  have hfin : ∀ t ≥ 0, M t < ⊤ := by
    intro t ht
    have hpsi : ψ t ≤ supXi := by
      have : ψ t = ξ (Real.sqrt t) := by
        show M t - (t : EReal) = M (Real.sqrt t ^ 2) - ((Real.sqrt t ^ 2 : ℝ) : EReal)
        rw [Real.sq_sqrt ht]
      rw [this]
      exact le_iSup (fun r : {r : ℝ // 0 ≤ r} => ξ r.1) ⟨Real.sqrt t, Real.sqrt_nonneg _⟩
    have hMt : M t ≤ supXi + (t : EReal) :=
      (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 hpsi
    set s := supXi.toReal
    have hs : supXi = (s : EReal) := (EReal.coe_toReal hsup_ne_top hsup_ne_bot).symm
    rw [hs, ← EReal.coe_add] at hMt
    exact hMt.trans_lt (EReal.coe_lt_top _)
  refine ⟨⟨hlow, hmid, htop_le⟩, ?_, ?_, ?_⟩
  · intro rMinus hrMinus hstrict
    by_contra hle
    push Not at hle
    have hmem : Real.sqrt (U f) ∈ Icc 0 rMinus :=
      ⟨Real.sqrt_nonneg _, (Real.sqrt_le_iff).2 ⟨hrMinus, hle⟩⟩
    exact not_lt_of_ge (hlow.trans hmid) (hstrict _ hmem)
  · intro rPlus hrPlus hstrict
    by_contra hle
    push Not at hle
    have hr : rPlus ≤ Real.sqrt (U f) := (Real.le_sqrt hrPlus (hU_nn f hfC)).2 hle
    exact not_lt_of_ge (hlow.trans hmid) (hstrict _ hr)
  · intro tMinus t₀ tPlus htMinus htMinus0 ht0Plus h3
    have ht₀ : 0 ≤ t₀ := htMinus.trans htMinus0.le
    have hpsi0_le : ψ t₀ ≤ supXi := by
      have : ψ t₀ = ξ (Real.sqrt t₀) := by
        show M t₀ - (t₀ : EReal) = M (Real.sqrt t₀ ^ 2) - ((Real.sqrt t₀ ^ 2 : ℝ) : EReal)
        rw [Real.sq_sqrt ht₀]
      rw [this]
      exact le_iSup (fun r : {r : ℝ // 0 ≤ r} => ξ r.1) ⟨Real.sqrt t₀, Real.sqrt_nonneg _⟩
    have hpsi0_ne_top : ψ t₀ ≠ ⊤ := ne_top_of_le_ne_top hsup_ne_top hpsi0_le
    have hpsi0_ne_bot : ψ t₀ ≠ ⊥ := by
      intro hbot
      rw [hbot, EReal.bot_sub] at h3
      exact not_lt_bot h3
    have hpsif_eq : ψ (U f) = ξ (Real.sqrt (U f)) := by
      show M (U f) - (U f : EReal) = M (Real.sqrt (U f) ^ 2) - ((Real.sqrt (U f) ^ 2 : ℝ) : EReal)
      rw [Real.sq_sqrt (hU_nn f hfC)]
    have hpsif_ge : ψ t₀ - (ε : EReal) ≤ ψ (U f) := by
      rw [hpsif_eq]
      exact (EReal.sub_le_sub hpsi0_le le_rfl).trans (hlow.trans hmid)
    have hpsif_ne_top : ψ (U f) ≠ ⊤ := ne_top_of_le_ne_top hsup_ne_top (hpsif_eq ▸ htop_le)
    have hpsif_ne_bot : ψ (U f) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hpsif_eq ▸ hmid)
    set p₀ := (ψ t₀).toReal
    set pf := (ψ (U f)).toReal
    have hp₀ : ψ t₀ = (p₀ : EReal) := (EReal.coe_toReal hpsi0_ne_top hpsi0_ne_bot).symm
    have hpf : ψ (U f) = (pf : EReal) := (EReal.coe_toReal hpsif_ne_top hpsif_ne_bot).symm
    have hp_ge : p₀ - ε ≤ pf := by
      rw [hp₀, hpf, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hpsif_ge
      exact hpsif_ge
    constructor
    · by_contra hle
      push Not at hle
      have hlt_minus : ψ tMinus < ψ t₀ - (ε : EReal) := (le_max_left _ _).trans_lt h3
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq] at hlt_minus
        exact not_lt_of_ge hpsif_ge hlt_minus
      · let a := (t₀ - tMinus) / (t₀ - U f)
        let b := (tMinus - U f) / (t₀ - U f)
        have hden : 0 < t₀ - U f := by linarith
        have ha : 0 < a := div_pos (by linarith) hden
        have hb : 0 < b := div_pos (by linarith) hden
        have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hden.ne']; ring
        have hcomb : a * U f + b * t₀ = tMinus := by dsimp only [a, b]; field_simp [hden.ne']; ring
        have hconc : (a : EReal) * ψ (U f) + (b : EReal) * ψ t₀ ≤ ψ (a * U f + b * t₀) :=
          offsetPsi_concave hC_conv hG hU hfin (hU_nn f hfC) ht₀ ha hb hab
        rw [hcomb, hpf, hp₀, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hconc
        have hlin : p₀ - ε ≤ a * pf + b * p₀ := by
          have h1 : a * (p₀ - ε) ≤ a * pf := mul_le_mul_of_nonneg_left hp_ge ha.le
          have h2 : 0 ≤ b * ε := mul_nonneg hb.le hε
          have h3 : a * (p₀ - ε) + b * p₀ = p₀ - a * ε := by linear_combination p₀ * hab
          have h4 : a * ε + b * ε = ε := by linear_combination ε * hab
          linarith
        have hge : ((p₀ - ε : ℝ) : EReal) ≤ ψ tMinus := (EReal.coe_le_coe_iff.mpr hlin).trans hconc
        rw [hp₀, ← EReal.coe_sub] at hlt_minus
        exact not_lt_of_ge hge hlt_minus
    · by_contra hle
      push Not at hle
      have hlt_plus : ψ tPlus < ψ t₀ - (ε : EReal) := (le_max_right _ _).trans_lt h3
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hlt_plus
        exact not_lt_of_ge hpsif_ge hlt_plus
      · let a := (U f - tPlus) / (U f - t₀)
        let b := (tPlus - t₀) / (U f - t₀)
        have hden : 0 < U f - t₀ := by linarith
        have ha : 0 < a := div_pos (by linarith) hden
        have hb : 0 < b := div_pos (by linarith) hden
        have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hden.ne']; ring
        have hcomb : a * t₀ + b * U f = tPlus := by dsimp only [a, b]; field_simp [hden.ne']; ring
        have hconc : (a : EReal) * ψ t₀ + (b : EReal) * ψ (U f) ≤ ψ (a * t₀ + b * U f) :=
          offsetPsi_concave hC_conv hG hU hfin ht₀ (hU_nn f hfC) ha hb hab
        rw [hcomb, hp₀, hpf, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hconc
        have hlin : p₀ - ε ≤ a * p₀ + b * pf := by
          have h1 : b * (p₀ - ε) ≤ b * pf := mul_le_mul_of_nonneg_left hp_ge hb.le
          have h2 : 0 ≤ a * ε := mul_nonneg ha.le hε
          have h3 : a * p₀ + b * (p₀ - ε) = p₀ - b * ε := by linear_combination p₀ * hab
          have h4 : a * ε + b * ε = ε := by linear_combination ε * hab
          linarith
        have hge : ((p₀ - ε : ℝ) : EReal) ≤ ψ tPlus := (EReal.coe_le_coe_iff.mpr hlin).trans hconc
        rw [hp₀, ← EReal.coe_sub] at hlt_plus
        exact not_lt_of_ge hge hlt_plus

end Abstract

/-- A three-budget test for all ε-minimizers. The optimization comparison
is with feasible competitors, so no minimizer needs to be chosen. -/
theorem three_point {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {G U : E → ℝ} (hC : Convex ℝ C) (hG : ConcaveOn ℝ C G)
    (hU : ConvexOn ℝ C U) (hn : ∀ f ∈ C, 0 ≤ U f)
    {ε lo mid hi : ℝ} (hε : 0 ≤ ε) (hlo : 0 ≤ lo) (hl : lo < mid) (hr : mid < hi)
    (hgap : max (offsetPsi C G U lo) (offsetPsi C G U hi) <
      offsetPsi C G U mid - (ε : EReal))
    {f : E} (hf : f ∈ C) (hopt : ∀ g ∈ C, U f - G f ≤ U g - G g + ε) :
    lo < U f ∧ U f < hi := by
  have h : ((U f - G f : ℝ) : EReal) ≤
      (⨅ g : {g : E // g ∈ C}, ((U g.1 - G g.1 : ℝ) : EReal)) + (ε : EReal) := by
    apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mp
    rw [← EReal.coe_sub]
    exact le_iInf fun g => EReal.coe_le_coe_iff.mpr (sub_le_iff_le_add.mpr (hopt g g.property))
  exact ((offset_localization_abstract hC hG hU hn).2 hε f hf h).2.2.2
    lo mid hi hlo hl hr hgap

end SomeBounds.MEstimation
