module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Integral
public import SomeBounds.Decoupling.Ordered
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module

/-!
# Forward convex decoupling for ordered sums

An ordered tuple chooses a distinct observation for each slot. In the
decoupled sum, slot `j` reads copy `j` of that observation. The laws can
vary with the observation, and the kernel can vary with the tuple.

The signed color average gives the factor `(2m - 1)^m`. At order two,
subtracting the three terms that use copies gives 7. For integrable
kernels centered in each slot, integrating out any copied coordinate
kills its term and leaves the factor `m^m`.
-/

open MeasureTheory Finset
open scoped ENNReal
@[expose] public noncomputable section

namespace SomeBounds.Decoupling

variable {I Ω E : Type*} [Fintype I] {m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
open scoped Classical
/-- No ordered tuples are present when the order exceeds the sample size. -/
theorem orderedSum_eq_zero_of_card_lt {A : Type*} [AddCommMonoid A]
    (f : (Fin m ↪ I) → A) (hm : Fintype.card I < m) : orderedSum f = 0 := by
  have : IsEmpty (Fin m ↪ I) := ⟨fun i => by
    have h := Fintype.card_le_of_injective i i.injective
    rw [Fintype.card_fin] at h
    exact hm.not_ge h⟩
  simp [orderedSum]

-- Splitting off the range of an embedding works for both counting and probability.
private def splitIndex {J : Type*} (i : J ↪ I) :
    J ⊕ ↥((Set.range i)ᶜ) ≃ I := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective i i.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range i))

private lemma restrictAvg {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A]
    (i : J ↪ I) (g : (J → A) → E) :
    (Fintype.card (I → A) : ℝ)⁻¹ • (∑ c : I → A, g (c ∘ i)) =
    (Fintype.card (J → A) : ℝ)⁻¹ • (∑ c : J → A, g c) := by
  classical
  let B := ↥((Set.range i)ᶜ)
  let e : (I → A) ≃ (J → A) × (B → A) :=
    ((splitIndex i).symm.arrowCongr (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_equiv e (fun c => g (c ∘ i)) (fun p => g p.1) (fun _ => rfl), Fintype.sum_prod_type]
  simp only [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← smul_sum,
    smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ (show (Fintype.card (B → A) : ℝ) ≠ 0 by
      exact_mod_cast Fintype.card_ne_zero), mul_one]

/-- Uniform independent colors restricted to an ordered tuple still have
their product law. -/
theorem uniform_tuple {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A]
    (i : J ↪ I) (g : (J → A) → ℝ) :
    (Fintype.card (I → A) : ℝ)⁻¹ • (∑ c : I → A, g (c ∘ i)) =
    (Fintype.card (J → A) : ℝ)⁻¹ • (∑ c : J → A, g c) :=
  restrictAvg i g

private lemma projectLaw {J : Type*} [Fintype J] [MeasurableSpace Ω]
    (P : I → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (i : J ↪ I) :
    MeasurePreserving (fun x : I → Ω => x ∘ i) (Measure.pi P)
      (Measure.pi (fun j => P (i j))) := by
  classical
  let e := splitIndex i
  have h := measurePreserving_arrowCongr' P (fun a => P (e a)) e.symm
    (MeasurableEquiv.refl Ω) (fun a => by rw [e.apply_symm_apply]; exact MeasurePreserving.id _)
  exact measurePreserving_fst.comp ((measurePreserving_sumPiEquivProdPi
    (X := fun _ => Ω) (fun a => P (e a))).comp h)

private abbrev Mask (m : ℕ) := Fin m → Bool

private def hit (j c : Fin m) (s : Bool) : Bool := if c = j then s else false

-- Signed multiplicities for a positive slot with probability m/(2m-1).
private def coeff (m : ℕ) (s : Bool) : ℝ := if s then m else 1 - m

private lemma slot (j : Fin m) (b : Bool) :
    (∑ c : Fin m, ∑ s : Bool, if b = hit j c s then coeff m s else 0) =
    if b = true then (m : ℝ) else 0 := by
  cases b
  · have e (c : Fin m) :
        (∑ s : Bool, if false = hit j c s then coeff m s else 0) =
          1 - (if c = j then (m : ℝ) else 0) := by
      by_cases h : c = j <;> simp [hit, coeff, h]
    simp only [e, sum_sub_distrib]
    simp
  · simp [hit, coeff]

-- Expand by the mask of original coordinates. Each copied slot has total weight zero.
private lemma maskSum (g : Mask m → E) :
    (∑ c : Fin m → Fin m, ∑ s : Mask m,
      (∏ j, coeff m (s j)) • g (fun j => hit j (c j) (s j))) =
      (m : ℝ)^m • g (fun _ => true) := by
  let f (b : Mask m) (j c : Fin m) (s : Bool) :=
    if b j = hit j c s then coeff m s else 0
  have key (b : Mask m) :
      (∑ c : Fin m → Fin m, ∑ s : Mask m, ∏ j, f b j (c j) (s j)) =
      if b = (fun _ => true) then (m : ℝ)^m else 0 := by
    have h := Fintype.prod_sum (fun j c => ∑ s, f b j c s)
    simp_rw [Fintype.prod_sum (fun j s => f b j _ s)] at h
    rw [← h]
    simp only [f, slot, Fintype.prod_ite_zero, prod_const, card_univ, Fintype.card_fin,
      ← funext_iff]
  calc
    _ = ∑ c : Fin m → Fin m, ∑ s : Mask m, ∑ b : Mask m,
          (∏ j, f b j (c j) (s j)) • g b := by
        refine sum_congr rfl fun c _ => sum_congr rfl fun s _ => ?_
        simp [f, Fintype.prod_ite_zero, ← funext_iff, ite_smul]
    _ = ∑ b : Mask m, (∑ c : Fin m → Fin m, ∑ s : Mask m,
          ∏ j, f b j (c j) (s j)) • g b := by
        simp only [sum_smul]
        rw [sum_comm (γ := Mask m)]
        exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp [key, ite_smul]

variable [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]

private lemma mf {Φ : ℝ → ℝ} (hm : MonotoneOn Φ (Set.Ici 0))
    {B : Type*} [MeasurableSpace B] {f : B → ℝ} (hf : Measurable f)
      (hn : ∀ x, 0 ≤ f x) : Measurable (fun x => ENNReal.ofReal (Φ (f x))) := by
  have mp : Monotone (fun x : ℝ => Φ (max x 0)) :=
    fun a b h => hm (show 0 ≤ max a 0 from le_max_right _ _)
      (show 0 ≤ max b 0 from le_max_right _ _) (max_le_max h le_rfl)
  simpa only [Function.comp_def, max_eq_left (hn _)] using
      (mp.measurable.comp hf).ennreal_ofReal

-- Jensen with absolute weights, followed by Tonelli. No moment bound is assumed.
private lemma comparison {A Z X Y : Type*} [Fintype A]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Z} {ν : Measure X} {ρ : Measure Y}
    {U : X → E} {D : Y → E} (hu : Measurable U) (hd : Measurable D)
    {Φ : ℝ → ℝ} (hp : ∀ x, 0 ≤ x → 0 ≤ Φ x) (hm : MonotoneOn Φ (Set.Ici 0))
    (hc : ConvexOn ℝ (Set.Ici 0) Φ) {C : ℝ} (hC : 0 < C)
    {π : Z → X} (hπ : MeasurePreserving π μ ν)
    {T : A → Z → Y} (ht : ∀ a, MeasurePreserving (T a) μ ρ)
    (w : A → ℝ) (hw : ∑ a, |w a| = C)
    (he : ∀ z, U (π z) = ∑ a, w a • D (T a z)) :
    (∫⁻ x, ENNReal.ofReal (Φ ‖U x‖) ∂ν) ≤
      ∫⁻ y, ENNReal.ofReal (Φ (C * ‖D y‖)) ∂ρ := by
  let p := fun a => |w a| / C
  have pn (a) : 0 ≤ p a := div_nonneg (abs_nonneg _) hC.le
  have ps : ∑ a, p a = 1 := by simp only [p, ← sum_div, hw, div_self hC.ne']
  let F := fun y => ENNReal.ofReal (Φ (C * ‖D y‖))
  have hF : Measurable F := mf hm (measurable_const.mul hd.norm)
    (fun _ => mul_nonneg hC.le (norm_nonneg _))
  rw [← hπ.lintegral_comp (mf hm hu.norm (fun _ => norm_nonneg _))]
  calc
    _ ≤ ∫⁻ z, ∑ a, ENNReal.ofReal (p a) * F (T a z) ∂μ := by
      apply lintegral_mono
      intro z
      let r := fun a => C * ‖D (T a z)‖
      have rn (a) : 0 ≤ r a := mul_nonneg hC.le (norm_nonneg _)
      have h : ‖U (π z)‖ ≤ ∑ a, p a • r a := by
        rw [he]
        refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
        rw [norm_smul, Real.norm_eq_abs, smul_eq_mul]
        dsimp [p, r]
        field_simp
      have j := hc.map_sum_le (t := univ) (w := p) (p := r)
        (fun a _ => pn a) ps (fun a _ => rn a)
      refine (ENNReal.ofReal_le_ofReal ((hm (norm_nonneg _) ((norm_nonneg _).trans h) h).trans j)).trans_eq ?_
      simp only [smul_eq_mul, ENNReal.ofReal_sum_of_nonneg
        (fun a _ => mul_nonneg (pn a) (hp _ (rn a))), ENNReal.ofReal_mul (pn _)]
      rfl
    _ = _ := by
      rw [lintegral_finsetSum (f := fun a z => ENNReal.ofReal (p a) * F (T a z)) univ
        (fun a _ => measurable_const.mul (hF.comp (ht a).measurable))]
      simp_rw [show ∀ a, (∫⁻ z, ENNReal.ofReal (p a) * F (T a z) ∂μ) =
          ENNReal.ofReal (p a) * ∫⁻ z, F (T a z) ∂μ from
        fun a => lintegral_const_mul _ (hF.comp (ht a).measurable), (ht _).lintegral_comp hF]
      rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => pn a), ps,
        ENNReal.ofReal_one, one_mul]

variable [SecondCountableTopology E]

/-- Ordered statistic evaluated on one sample. -/
def coupled (h : (Fin m ↪ I) → (Fin m → Ω) → E) (x : I → Ω) :=
  orderedSum fun i => h i (fun j => x (i j))

/-- Row `a` lists all independent copies of observation `a`. -/
def decoupled (h : (Fin m ↪ I) → (Fin m → Ω) → E) (y : I → Fin m → Ω) :=
  orderedSum fun i => h i (fun j => y (i j) j)

-- At most one slot per row can use the original observation (indexed by none).
private def select (b : Mask m) (hb : ∀ j k, b j = true → b k = true → j = k) :
    Fin m ↪ Option (Fin m) where
  toFun j := if b j then none else some j
  inj' := by
    intro j k h
    dsimp at h
    split_ifs at h with hj hk
    · exact hb j k hj hk
    · exact Option.some.inj h

variable (P : I → Measure Ω) [∀ a, IsProbabilityMeasure (P a)]
    (h : (Fin m ↪ I) → (Fin m → Ω) → E)
    (hh : ∀ i, Measurable (h i))
    {Φ : ℝ → ℝ} (hp : ∀ x, 0 ≤ x → 0 ≤ Φ x) (hm : MonotoneOn Φ (Set.Ici 0))
    (hc : ConvexOn ℝ (Set.Ici 0) Φ)

include hh hp hm hc in
private lemma byColor {S : Type*} [Fintype S] (hm' : 0 < m) {C : ℝ} (hC : 0 < C)
    (w : S → ℝ) (hw : ∑ a, |w a| = C)
    (b : S → Fin m → Mask m) (hb : ∀ s c j k, b s c j = true → b s c k = true → j = k)
    (hs : ∀ g : Mask m → E, (∑ c : Fin m → Fin m, ∑ s,
      w s • g (fun j => b s (c j) j)) = (m : ℝ)^m • g (fun _ => true)) :
    (∫⁻ x, ENNReal.ofReal (Φ ‖coupled h x‖) ∂Measure.pi P) ≤
      ∫⁻ y, ENNReal.ofReal (Φ (C * ‖decoupled h y‖))
        ∂Measure.pi (fun a => Measure.pi fun _ : Fin m => P a) := by
  let : Nonempty (Fin m) := ⟨⟨0, hm'⟩⟩
  let N := (Fintype.card (I → Fin m) : ℝ)
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  let μ := Measure.pi fun a => Measure.pi fun _ : Option (Fin m) => P a
  let T := fun (p : (I → Fin m) × S) (z : I → Option (Fin m) → Ω) a =>
    z a ∘ select (b p.2 (p.1 a)) (hb _ _)
  have ht (p) : MeasurePreserving (T p) μ
      (Measure.pi fun a => Measure.pi fun _ : Fin m => P a) :=
    measurePreserving_pi _ _ fun a => projectLaw (fun _ => P a) (select _ (hb p.2 (p.1 a)))
  have hπ : MeasurePreserving (fun z : I → Option (Fin m) → Ω => fun a => z a none)
      μ (Measure.pi P) := measurePreserving_pi _ _ fun a =>
        measurePreserving_eval (fun _ => P a) none
  refine comparison ?_ ?_ hp hm hc hC hπ ht (fun p => N⁻¹ * w p.2) ?_ ?_
  · unfold coupled orderedSum
    exact Finset.measurable_fun_sum _ fun i _ => (hh i).comp
      (Measurable.of_eval fun j => measurable_pi_apply (i j))
  · unfold decoupled orderedSum
    exact Finset.measurable_fun_sum _ fun i _ => (hh i).comp
      (Measurable.of_eval fun j => (measurable_pi_apply j).comp (measurable_pi_apply (i j)))
  · rw [Fintype.sum_prod_type]
    simp only [abs_mul, abs_of_pos (inv_pos.mpr hn), ← mul_sum, hw, sum_const, card_univ,
      nsmul_eq_mul]
    change N⁻¹ * (N * C) = C
    field_simp
  · intro z
    unfold coupled decoupled orderedSum
    simp only [smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    let g := fun d : Mask m => h i (fun j => z (i j) (if d j then none else some j))
    rw [Fintype.sum_prod_type]
    simp only [mul_smul, ← smul_sum]
    change g (fun _ => true) = N⁻¹ • ∑ c : I → Fin m, ∑ s,
      w s • g (fun j => b s (c (i j)) j)
    have e := restrictAvg i (fun c => ∑ s, w s • g (fun j => b s (c j) j))
    refine Eq.trans ?_ e.symm
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact (inv_smul_eq_iff₀ (show (m : ℝ)^m ≠ 0 by positivity)).2 (hs g) |>.symm

include hh hp hm hc in
/-- Forward convex decoupling for ordered, tuple-dependent kernels and arbitrary row laws. -/
theorem convexDecoupling (hm' : 0 < m) :
    (∫⁻ x, ENNReal.ofReal (Φ ‖coupled h x‖) ∂Measure.pi P) ≤
      ∫⁻ y, ENNReal.ofReal (Φ ((2 * (m : ℝ) - 1)^m * ‖decoupled h y‖))
        ∂Measure.pi (fun a => Measure.pi fun _ : Fin m => P a) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm'
  refine byColor P h hh hp hm hc hm' (pow_pos (by linarith) _)
    (fun s : Mask m => ∏ j, coeff m (s j)) ?_
    (fun s c j => hit j c (s j)) ?_ maskSum
  · simp only [abs_prod]
    rw [← Fintype.prod_sum (fun (_ : Fin m) s => |coeff m s|)]
    have e : (∑ s, |coeff m s|) = 2 * (m : ℝ) - 1 := by
      simp [coeff, abs_of_nonpos (sub_nonpos.mpr hm1)]
      ring
    simp only [e, prod_const, card_univ, Fintype.card_fin]
  · intro s c j k hj hk
    unfold hit at hj hk
    split_ifs at hj hk
    subst_vars
    rfl

private def twoWeight (s : Fin 4) : ℝ := if s = 0 then 4 else -1

private def twoHit (s : Fin 4) (c j : Fin 2) : Bool :=
  if s = 0 then decide (c = j) else decide (s.val = j.val + 1)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma twoSum (g : Mask 2 → E) :
    (∑ c : Fin 2 → Fin 2, ∑ s, twoWeight s • g (fun j => twoHit s (c j) j)) =
      (2 : ℝ)^2 • g (fun _ => true) := by
  let G := fun a b => g ((finTwoArrowEquiv Bool).symm (a,b))
  have e (b : Mask 2) : g b = G (b 0) (b 1) :=
    congrArg g ((finTwoArrowEquiv Bool).symm_apply_apply b).symm
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, e]
  change
    (4 : ℝ) • G true false + (-1 : ℝ) • G true false + (-1 : ℝ) • G false true +
      (-1 : ℝ) • G false false +
    ((4 : ℝ) • G true true + (-1 : ℝ) • G true false + (-1 : ℝ) • G false true +
      (-1 : ℝ) • G false false) +
    ((4 : ℝ) • G false false + (-1 : ℝ) • G true false + (-1 : ℝ) • G false true +
      (-1 : ℝ) • G false false +
    ((4 : ℝ) • G false true + (-1 : ℝ) • G true false + (-1 : ℝ) • G false true +
      (-1 : ℝ) • G false false)) = (2 : ℝ)^2 • G true true
  module

include hp hm hc in
/-- At order two the fourfold color average has just three correction terms. -/
theorem convexDecoupling_two (h₂ : (Fin 2 ↪ I) → (Fin 2 → Ω) → E)
    (hh₂ : ∀ i, Measurable (h₂ i)) :
    (∫⁻ x, ENNReal.ofReal (Φ ‖coupled h₂ x‖) ∂Measure.pi P) ≤
      ∫⁻ y, ENNReal.ofReal (Φ (7 * ‖decoupled h₂ y‖))
        ∂Measure.pi (fun a => Measure.pi fun _ : Fin 2 => P a) := by
  refine byColor P h₂ hh₂ hp hm hc (by decide) (by norm_num)
    twoWeight ?_ twoHit ?_ ?_
  · norm_num [Fin.sum_univ_four, twoWeight]
  · decide
  · simpa using (twoSum (E := E))

include hp hm hc in
omit [SecondCountableTopology E] in
private lemma meanBound {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → E} (hfm : Measurable f) (hf : Integrable f μ) :
    ENNReal.ofReal (Φ ‖∫ a, f a ∂μ‖) ≤ ∫⁻ a, ENNReal.ofReal (Φ ‖f a‖) ∂μ := by
  have cv : ConvexOn ℝ Set.univ (fun x : ℝ => Φ ‖x‖) := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
    have k := (convexOn_norm (E := ℝ) convex_univ).2 hx hy ha hb hab
    exact (hm (norm_nonneg _) ((norm_nonneg _).trans k) k).trans
      (hc.2 (norm_nonneg x) (norm_nonneg y) ha hb hab)
  have ct : Continuous (fun x : ℝ => Φ ‖x‖) :=
    continuousOn_univ.mp (cv.continuousOn isOpen_univ)
  let g := fun a => Φ ‖f a‖
  have gn : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun _ => hp _ (norm_nonneg _)
  by_cases h : (∫⁻ a, ENNReal.ofReal (g a) ∂μ) = ⊤
  · exact h.symm ▸ le_top
  have gm : Measurable g := by
    simpa [Function.comp_def, Real.norm_eq_abs] using ct.measurable.comp hfm.norm
  have gi : Integrable g μ :=
    ⟨gm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal gn).2 (lt_top_iff_ne_top.2 h)⟩
  have j := cv.map_integral_le ct.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hf.norm
    (by simpa [Function.comp_def, Real.norm_eq_abs] using gi)
  have k := norm_integral_le_integral_norm f (μ := μ)
  simp only [Real.norm_eq_abs, abs_norm, abs_of_nonneg ((norm_nonneg _).trans k)] at j
  have q : Φ ‖∫ a, f a ∂μ‖ ≤ ∫ a, g a ∂μ :=
    (hm (norm_nonneg _) ((norm_nonneg _).trans k) k).trans j
  rw [integral_eq_lintegral_of_nonneg_ae gn gi.1] at q
  exact (ENNReal.ofReal_le_ofReal q).trans_eq (ENNReal.ofReal_toReal h)

variable {n : ℕ}

private def splice (j : Fin (n+1)) (x : Ω) (y : Fin (n+1) → Ω) (k : Fin (n+1)) :=
  if j = k then x else y k

private lemma spliceLaw (Q : Measure Ω) [IsProbabilityMeasure Q] (j : Fin (n+1)) :
    MeasurePreserving (fun p : Ω × (Fin (n+1) → Ω) => splice j p.1 p.2)
      (Q.prod (Measure.pi fun _ => Q)) (Measure.pi fun _ => Q) := by
  have h := measurePreserving_piFinSuccAbove (fun _ => Q) j
  have e : (fun p : Ω × (Fin (n+1) → Ω) => splice j p.1 p.2) =
      (MeasurableEquiv.piFinSuccAbove (fun _ => Ω) j).symm ∘
        Prod.map id (fun y => y ∘ j.succAboveEmb) := by
    funext p
    apply Fin.eq_insertNth_iff.mpr
    exact ⟨by simp [splice], funext fun k => by
      simp [Fin.removeNth, splice, Ne.symm (j.succAbove_ne k)]⟩
  rw [e]
  exact h.symm.comp ((MeasurePreserving.id Q).prod (projectLaw (fun _ => Q) j.succAboveEmb))

private def mix {J : Type*} (b : J → Prop) (x y : J → Ω) (j : J) :=
  if b j then x j else y j

private lemma mixLaw {J : Type*} [Fintype J] (Q : J → Measure Ω)
    [∀ j, IsProbabilityMeasure (Q j)] (b : J → Prop) :
    MeasurePreserving (fun p : (J → Ω) × (J → Ω) => mix b p.1 p.2)
      ((Measure.pi Q).prod (Measure.pi Q)) (Measure.pi Q) := by
  have k (j : J) : MeasurePreserving (fun p : Ω × Ω => if b j then p.1 else p.2)
      ((Q j).prod (Q j)) (Q j) := by
    by_cases hj : b j
    · simp only [ite_eq_left hj]
      exact measurePreserving_fst
    · simp only [ite_eq_right hj]
      exact measurePreserving_snd
  exact (measurePreserving_pi _ _ k).comp
    (measurePreserving_arrowProdEquivProdArrow Ω Ω J Q Q).symm

/-- Each slot has zero integral for almost every complementary tuple. -/
def SlotZero (Q : Fin (n+1) → Measure Ω) (f : (Fin (n+1) → Ω) → E) : Prop :=
  ∀ j, ∀ᵐ y ∂Measure.pi (fun k => Q (j.succAbove k)),
    (∫ t, f (j.insertNth t y) ∂Q j) = 0

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
-- Split off one copied coordinate and integrate it first.
private lemma mixZero (Q : Fin (n+1) → Measure Ω) [∀ j, IsProbabilityMeasure (Q j)]
    {f : (Fin (n+1) → Ω) → E} (fi : Integrable f (Measure.pi Q)) (fz : SlotZero Q f)
    (b : Fin (n+1) → Prop) (j : Fin (n+1)) (hj : ¬ b j) :
    ∀ᵐ x ∂Measure.pi Q, (∫ y, f (mix b x y) ∂Measure.pi Q) = 0 := by
  let R := fun k => Q (j.succAbove k)
  let r := fun k => b (j.succAbove k)
  have hcomp := (mixLaw R r).comp
    ((projectLaw Q j.succAboveEmb).prod (MeasurePreserving.id (Measure.pi R)))
  have ha : ∀ᵐ x ∂Measure.pi Q, ∀ᵐ y ∂Measure.pi R,
      (∫ t, f (j.insertNth t (mix r (x ∘ j.succAbove) y)) ∂Q j) = 0 :=
    Measure.ae_ae_of_ae_prod (hcomp.quasiMeasurePreserving.ae (fz j))
  have hi : Integrable (fun p : (Fin (n+1) → Ω) × (Fin (n+1) → Ω) =>
      f (mix b p.1 p.2)) ((Measure.pi Q).prod (Measure.pi Q)) :=
    ((mixLaw Q b).integrable_comp fi.1).2 fi
  filter_upwards [ha, hi.prod_right_ae] with x hx hix
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => Ω) j
  have he : MeasurePreserving e.symm ((Q j).prod (Measure.pi R)) (Measure.pi Q) :=
    (measurePreserving_piFinSuccAbove Q j).symm
  let g := fun y => f (mix b x y)
  have ig : Integrable g (Measure.pi Q) := hix
  rw [← he.integral_comp' g, integral_prod_symm (fun z => g (e.symm z)) ((he.integrable_comp ig.1).2 ig)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hx] with y hy
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)) hy
  apply congrArg f
  apply Fin.eq_insertNth_iff.mpr
  change mix b x (j.insertNth t y) j = t ∧ _
  refine ⟨by simp [mix, hj], funext fun k => ?_⟩
  change mix b x (j.insertNth t y) (j.succAbove k) = _
  simp [mix, r]

private abbrev rows (P : I → Measure Ω) (m : ℕ) :=
  Measure.pi fun a => Measure.pi fun _ : Fin m => P a

private def recolor (c : I → Fin (n+1))
    (z : (I → Ω) × (I → Fin (n+1) → Ω)) (a : I) :=
  splice (c a) (z.1 a) (z.2 a)

private lemma recolorLaw (c : I → Fin (n+1)) :
    MeasurePreserving (recolor c) ((Measure.pi P).prod (rows P (n+1))) (rows P (n+1)) :=
  (measurePreserving_pi _ _ (fun a => spliceLaw (P a) (c a))).comp
    (measurePreserving_arrowProdEquivProdArrow Ω (Fin (n+1) → Ω) I P
      (fun a => Measure.pi fun _ : Fin (n+1) => P a)).symm

private lemma diagonalLaw (i : Fin m ↪ I) :
    MeasurePreserving (fun y : I → Fin m → Ω => fun j => y (i j) j)
      (rows P m) (Measure.pi fun j => P (i j)) :=
  (measurePreserving_pi _ _ (fun j => measurePreserving_eval (fun _ => P (i j)) j)).comp
    (projectLaw (fun a => Measure.pi fun _ : Fin m => P a) i)

variable [CompleteSpace E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma tupleMean (i : Fin (n+1) ↪ I) {f : (Fin (n+1) → Ω) → E}
    (fi : Integrable f (Measure.pi fun j => P (i j))) (fz : SlotZero (fun j => P (i j)) f)
    (c : I → Fin (n+1)) :
    ∀ᵐ x ∂Measure.pi P, (∫ y, f (fun j => recolor c (x,y) (i j) j) ∂rows P (n+1)) =
      if c ∘ i = id then f (x ∘ i) else 0 := by
  let Q := fun j => P (i j)
  let b := fun j => c (i j) = j
  by_cases h : c ∘ i = id
  · refine Filter.Eventually.of_forall fun x => ?_
    have hb (j) : c (i j) = j := congrFun h j
    simp [h, recolor, splice, hb, Function.comp_def]
  simp only [ite_eq_right h]
  obtain ⟨j,hj⟩ : ∃ j, ¬ b j := not_forall.mp (fun a => h (funext a))
  have hi : Integrable (fun p : (Fin (n+1) → Ω) × (Fin (n+1) → Ω) =>
      f (mix b p.1 p.2)) ((Measure.pi Q).prod (Measure.pi Q)) :=
    ((mixLaw Q b).integrable_comp fi.1).2 fi
  have hx := projectLaw P i
  filter_upwards [hx.quasiMeasurePreserving.ae (mixZero Q fi fz b j hj),
    hx.quasiMeasurePreserving.ae hi.prod_right_ae] with x hz hix
  let g := fun y => f (mix b (x ∘ i) y)
  have ig : Integrable g (Measure.pi Q) := hix
  have ht := diagonalLaw P i
  have he := integral_map (μ := rows P (n+1)) ht.measurable.aemeasurable
    (f := g) (by rw [ht.map_eq]; exact ig.1)
  rw [ht.map_eq] at he
  refine Eq.trans ?_ (he.symm.trans hz)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => congrArg f (funext fun k => ?_))
  simp [mix, b, recolor, splice]

private def scale (m : ℕ) (I : Type*) [Fintype I] : ℝ :=
  (m : ℝ)^m * (Fintype.card (I → Fin m) : ℝ)⁻¹

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private lemma colorCount (i : Fin (n+1) ↪ I) (v : E) :
    (∑ c : I → Fin (n+1), scale (n+1) I • (if c ∘ i = id then v else 0)) = v := by
  rw [← smul_sum, scale, mul_smul]
  have ht := restrictAvg i (fun u : Fin (n+1) → Fin (n+1) => if u = id then v else 0)
  rw [ht, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    smul_inv_smul₀ (by positivity)]
  simp

private def projected (f : (Fin (n+1) ↪ I) → (Fin (n+1) → Ω) → E)
    (z : (I → Ω) × (I → Fin (n+1) → Ω)) :=
  ∑ c : I → Fin (n+1), scale (n+1) I • decoupled f (recolor c z)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma projectedMean (f : (Fin (n+1) ↪ I) → (Fin (n+1) → Ω) → E)
    (fi : ∀ i, Integrable (f i) (Measure.pi fun j => P (i j)))
    (fz : ∀ i, SlotZero (fun j => P (i j)) (f i)) :
    ∀ᵐ x ∂Measure.pi P, Integrable (fun y => projected f (x,y)) (rows P (n+1)) ∧
      (∫ y, projected f (x,y) ∂rows P (n+1)) = coupled f x := by
  let R := rows P (n+1)
  let H := fun (c : I → Fin (n+1)) (i : Fin (n+1) ↪ I)
      (z : (I → Ω) × (I → Fin (n+1) → Ω)) => f i (fun j => recolor c z (i j) j)
  have hi : ∀ᵐ x ∂Measure.pi P, ∀ c i, Integrable (fun y => H c i (x,y)) R := by
    refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun i => ?_
    have hci : Integrable (H c i) ((Measure.pi P).prod R) :=
      (((diagonalLaw P i).comp (recolorLaw P c)).integrable_comp (fi i).1).2 (fi i)
    exact hci.prod_right_ae
  have he : ∀ᵐ x ∂Measure.pi P, ∀ c i, (∫ y, H c i (x,y) ∂R) =
      if c ∘ i = id then f i (x ∘ i) else 0 :=
    ae_all_iff.mpr fun c => ae_all_iff.mpr fun i => tupleMean P i (fi i) (fz i) c
  filter_upwards [hi, he] with x hx ex
  have hd (c) : Integrable (fun y => decoupled f (recolor c (x,y))) R :=
    integrable_finsetSum univ (fun i _ => hx c i)
  have hg (c) : Integrable (fun y => scale (n+1) I • decoupled f (recolor c (x,y))) R :=
    (hd c).smul _
  refine ⟨integrable_finsetSum univ (fun c _ => hg c), ?_⟩
  unfold projected
  rw [integral_finsetSum univ (fun c _ => hg c)]
  simp_rw [integral_smul]
  have hd' (c) : (∫ y, decoupled f (recolor c (x,y)) ∂R) =
      ∑ i : Fin (n+1) ↪ I, if c ∘ i = id then f i (x ∘ i) else 0 := by
    exact (integral_finsetSum univ (fun i _ => hx c i)).trans
      (sum_congr rfl fun i _ => ex c i)
  change (∑ c, scale (n+1) I • ∫ y, decoupled f (recolor c (x,y)) ∂R) = _
  simp_rw [hd', smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => colorCount i (f i (x ∘ i))

include hp hm hc in
/-- The canonical bound at any positive order, written `n + 1` so that
the complementary tuple has type `Fin n → Ω`. -/
theorem convexDecoupling_canonical
    (f : (Fin (n+1) ↪ I) → (Fin (n+1) → Ω) → E)
    (fm : ∀ i, Measurable (f i))
    (fi : ∀ i, Integrable (f i) (Measure.pi fun j => P (i j)))
    (fz : ∀ i, SlotZero (fun j => P (i j)) (f i)) :
    (∫⁻ x, ENNReal.ofReal (Φ ‖coupled f x‖) ∂Measure.pi P) ≤
      ∫⁻ y, ENNReal.ofReal (Φ (((n+1 : ℕ) : ℝ)^(n+1) * ‖decoupled f y‖))
        ∂Measure.pi (fun a => Measure.pi fun _ : Fin (n+1) => P a) := by
  have hd : Measurable (decoupled f) := by
    unfold decoupled orderedSum
    exact Finset.measurable_fun_sum _ fun i _ => (fm i).comp
      (Measurable.of_eval fun j => (measurable_pi_apply j).comp (measurable_pi_apply (i j)))
  have hg : Measurable (projected f) := by
    unfold projected
    exact Finset.measurable_fun_sum _ fun c _ =>
      measurable_const.smul (hd.comp (recolorLaw P c).measurable)
  let μ := (Measure.pi P).prod (rows P (n+1))
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (Φ ‖projected f z‖) ∂μ := by
      rw [lintegral_prod _ (mf hm hg.norm (fun _ => norm_nonneg _)).aemeasurable]
      refine lintegral_mono_ae ?_
      filter_upwards [projectedMean P f fi fz] with x hx
      rw [← hx.2]
      exact meanBound hp hm hc (hg.comp measurable_prodMk_left) hx.1
    _ ≤ _ := by
      refine comparison hg hd hp hm hc (by positivity) (MeasurePreserving.id μ)
        (recolorLaw P) (fun _ => scale (n+1) I) ?_ (fun _ => rfl)
      have hn : 0 < (Fintype.card (I → Fin (n+1)) : ℝ) := by exact_mod_cast Fintype.card_pos
      rw [sum_const, card_univ, nsmul_eq_mul, abs_of_pos (by unfold scale; positivity)]
      unfold scale
      field_simp

end SomeBounds.Decoupling
end

@[expose] public noncomputable section

namespace SomeBounds.Decoupling
open scoped Classical

variable {I Ω E : Type*} [Fintype I] {m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Relabeling the slots must move the arguments and their observation labels together. -/
def SimultaneousSymmetry (f : (Fin m ↪ I) → (Fin m → Ω) → E) : Prop :=
  ∀ (i : Fin m ↪ I) (x : Fin m → Ω) (p : Equiv.Perm (Fin m)),
    f (p.toEmbedding.trans i) (x ∘ p) = f i x

namespace Reverse

private def misses (k : Fin m) :=
  univ.filter fun a : Fin m → Fin m => ∀ j, a j ≠ k

-- A map avoiding every missing-value event is onto, hence a permutation.
omit [NormedSpace ℝ E] in
private lemma allCopies (g : (Fin m → Fin m) → E) :
    (∑ a ∈ univ.inf (fun k : Fin m => (misses k)ᶜ), g a) =
      ∑ p : Equiv.Perm (Fin m), g p := by
  have h (a : Fin m → Fin m) :
      a ∈ univ.inf (fun k : Fin m => (misses k)ᶜ) ↔ Function.Surjective a := by
    simp [mem_inf, misses, Function.Surjective]
  symm
  refine sum_bij (fun p _ => (p : Fin m → Fin m)) (fun p _ => (h _).2 p.surjective)
    (fun p _ q _ e => Equiv.ext (congrFun e)) ?_ (fun _ _ => rfl)
  intro a ha
  have hs := (h a).1 ha
  exact ⟨Equiv.ofBijective a ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, mem_univ _, rfl⟩

omit [NormedSpace ℝ E] in
private lemma allowed (s : Finset (Fin m)) (g : (Fin m → Fin m) → E) :
    (∑ a ∈ sᶜ.inf misses, g a) = ∑ a : Fin m → ↥s, g (fun j => a j) := by
  have h (a : Fin m → Fin m) : a ∈ sᶜ.inf misses ↔ ∀ j, a j ∈ s := by
    rw [mem_inf]
    constructor
    · intro ha j
      by_contra hn
      exact (mem_filter.mp (ha (a j) (mem_compl.mpr hn))).2 j rfl
    · intro ha k hk
      exact mem_filter.mpr ⟨mem_univ _, fun j e => mem_compl.mp hk (e ▸ ha j)⟩
  symm
  refine sum_bij (fun a _ j => (a j).val) (fun a _ => (h _).2 fun j => (a j).property)
    (fun a _ b _ e => funext fun j => Subtype.ext (congrFun e j)) ?_ (fun _ _ => rfl)
  exact fun a ha => ⟨fun j => ⟨a j, (h a).1 ha j⟩, mem_univ _, rfl⟩

/-- Inclusion-exclusion on the unused copies cancels every repeated assignment. -/
private lemma polarize (g : (Fin m → Fin m) → E) :
    (∑ s : Finset (Fin m), (-1 : ℝ)^sᶜ.card •
      ∑ a : Fin m → ↥s, g (fun j => a j)) = ∑ p : Equiv.Perm (Fin m), g p := by
  rw [← allCopies, inclusion_exclusion_sum_inf_compl, powerset_univ]
  let e : Equiv.Perm (Finset (Fin m)) := ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  refine Fintype.sum_equiv e _ _ fun s => ?_
  change _ = ((-1 : ℤ)^sᶜ.card) • ∑ a ∈ sᶜ.inf misses, g a
  rw [allowed, ← Int.cast_smul_eq_zsmul ℝ]
  simp

omit [NormedSpace ℝ E] in
private lemma reindex (f : (Fin m ↪ I) → (Fin m → Ω) → E)
    (hs : SimultaneousSymmetry f) (y : I → Fin m → Ω) (p : Equiv.Perm (Fin m)) :
    (∑ i : Fin m ↪ I, f i (fun j => y (i j) (p j))) = decoupled f y := by
  unfold decoupled orderedSum
  symm
  refine Fintype.sum_equiv (p.symm.embeddingCongr (Equiv.refl I)) _ _ fun i => ?_
  exact (hs i (fun j => y (i j) j) p).symm

-- Multiplication by |s|^m replaces the average on the m selected rows by a sum.
private lemma restricted (hm : 0 < m) (s : Finset (Fin m))
    (i : Fin m ↪ I) (g : (Fin m → Fin m) → E) :
    (s.card : ℝ)^m • ((Fintype.card (I → ↥s) : ℝ)⁻¹ •
      (∑ a : I → ↥s, g (fun j => a (i j)))) = ∑ a : Fin m → ↥s, g (fun j => a j) := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rcases isEmpty_or_nonempty ↥s with hs | hs
  · have hz : s.card = 0 := by simpa only [Fintype.card_coe] using Fintype.card_eq_zero (α := ↥s)
    simp [hz, zero_pow hm.ne']
  · have e := restrictAvg i (fun a : Fin m → ↥s => g (fun j => a j))
    refine (congrArg ((s.card : ℝ)^m • ·) e).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
    have hn : 0 < s.card := by simpa using Fintype.card_pos (α := ↥s)
    exact smul_inv_smul₀ (by positivity) _

private abbrev Choice (I : Type*) (m : ℕ) := (s : Finset (Fin m)) × (I → ↥s)

private def weight (p : Choice I m) : ℝ :=
  (-1 : ℝ)^p.1ᶜ.card * ((p.1.card : ℝ)^m * (Fintype.card (I → ↥p.1) : ℝ)⁻¹)

private def pick (p : Choice I m) (y : I → Fin m → Ω) (a : I) : Ω := y a (p.2 a)

/-- Each assignment of independent copies gives an ordinary sample.
Only permutations survive the signed average over assignments. -/
private lemma identity (hm : 0 < m) (f : (Fin m ↪ I) → (Fin m → Ω) → E)
    (hs : SimultaneousSymmetry f) (y : I → Fin m → Ω) :
    (∑ p : Choice I m, weight p • coupled f (pick p y)) =
      (m.factorial : ℝ) • decoupled f y := by
  let g (i : Fin m ↪ I) (a : Fin m → Fin m) := f i (fun j => y (i j) (a j))
  calc
    _ = ∑ i : Fin m ↪ I, ∑ p : Equiv.Perm (Fin m), g i p := by
      simp only [coupled, orderedSum, smul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← polarize, Fintype.sum_sigma]
      refine sum_congr rfl fun s _ => ?_
      change (∑ a : I → ↥s, ((-1 : ℝ)^sᶜ.card *
        ((s.card : ℝ)^m * (Fintype.card (I → ↥s) : ℝ)⁻¹)) •
        g i (fun j => a (i j))) = _
      rw [← smul_sum, mul_smul, mul_smul]
      exact congrArg ((-1 : ℝ)^sᶜ.card • ·) (restricted hm s i (g i))
    _ = _ := by
      rw [sum_comm]
      have he (p : Equiv.Perm (Fin m)) : (∑ i, g i p) = decoupled f y := reindex f hs y p
      simp only [he, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        Nat.cast_smul_eq_nsmul]

private lemma totalWeight (I : Type*) [Fintype I] (hm : 0 < m) :
    (∑ p : Choice I m, |weight p|) = ∑ s : Finset (Fin m), (s.card : ℝ)^m := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun s _ => ?_
  change (∑ _ : I → ↥s, |(-1 : ℝ)^sᶜ.card *
    ((s.card : ℝ)^m * (Fintype.card (I → ↥s) : ℝ)⁻¹)|) = _
  rw [sum_const, card_univ, nsmul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (by positivity)]
  rcases isEmpty_or_nonempty ↥s with hs | hs
  · have hz : s.card = 0 := by simpa only [Fintype.card_coe] using Fintype.card_eq_zero (α := ↥s)
    simp [hz, zero_pow hm.ne']
  · have hn : 0 < (Fintype.card (I → ↥s) : ℝ) := by exact_mod_cast Fintype.card_pos
    field_simp

end Reverse

/-- The absolute mass of the signed average, after dividing by the number of permutations. -/
def reverseConstant (m : ℕ) : ℝ :=
  (∑ s : Finset (Fin m), (s.card : ℝ)^m) / m.factorial

theorem reverseConstant_pos (hm : 0 < m) : 0 < reverseConstant m := by
  apply div_pos _ (by exact_mod_cast Nat.factorial_pos m)
  apply sum_pos' (fun _ _ => by positivity)
  refine ⟨univ, mem_univ _, ?_⟩
  rw [card_univ, Fintype.card_fin]
  positivity

theorem reverseConstant_eq (hm : 0 < m) :
    reverseConstant m =
      (∑ k ∈ range m, ((m.choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ)^m)) / m.factorial := by
  unfold reverseConstant
  rw [← powerset_univ, sum_powerset]
  simp_rw [sum_powersetCard _ _ (fun n => (n : ℝ)^m), card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [sum_range_succ']
  simp [zero_pow hm.ne']

theorem reverseConstant_two : reverseConstant 2 = 3 := by
  rw [reverseConstant_eq (by decide)]
  norm_num [sum_range_succ, Nat.choose, Nat.factorial]

variable [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Under simultaneous symmetry, the decoupled sum is controlled by the coupled sum.
Each observation has its own law. The expected losses can be infinite. -/
theorem convexDecoupling_reverse (P : I → Measure Ω) [∀ a, IsProbabilityMeasure (P a)]
    (f : (Fin m ↪ I) → (Fin m → Ω) → E)
    (hf : ∀ i, Measurable (f i)) (hs : SimultaneousSymmetry f)
    {Φ : ℝ → ℝ} (hp : ∀ x, 0 ≤ x → 0 ≤ Φ x) (hm : MonotoneOn Φ (Set.Ici 0))
    (hc : ConvexOn ℝ (Set.Ici 0) Φ) (hm' : 0 < m) :
    (∫⁻ y, ENNReal.ofReal (Φ ‖decoupled f y‖)
      ∂Measure.pi (fun a => Measure.pi fun _ : Fin m => P a)) ≤
    ∫⁻ x, ENNReal.ofReal (Φ (reverseConstant m * ‖coupled f x‖)) ∂Measure.pi P := by
  let ν := Measure.pi (fun a => Measure.pi fun _ : Fin m => P a)
  have hpick (p : Reverse.Choice I m) :
      MeasurePreserving (Reverse.pick p) ν (Measure.pi P) :=
    measurePreserving_pi _ _ fun a => measurePreserving_eval (fun _ => P a) (p.2 a).val
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  refine comparison (U := decoupled f) (D := coupled f) ?_ ?_ hp hm hc
    (reverseConstant_pos hm') (MeasurePreserving.id ν) hpick
    (fun p => Reverse.weight p / m.factorial) ?_ ?_
  · unfold decoupled orderedSum
    exact Finset.measurable_fun_sum _ fun i _ => (hf i).comp
      (Measurable.of_eval fun j => (measurable_pi_apply j).comp (measurable_pi_apply (i j)))
  · unfold coupled orderedSum
    exact Finset.measurable_fun_sum _ fun i _ => (hf i).comp
      (Measurable.of_eval fun j => measurable_pi_apply (i j))
  · simp only [abs_div, abs_of_pos hfac, ← sum_div, Reverse.totalWeight I hm', reverseConstant]
  · intro y
    simp only [id_eq, div_eq_inv_mul, mul_smul, ← smul_sum]
    rw [Reverse.identity hm' f hs, inv_smul_smul₀ hfac.ne']

namespace Maxima

variable {K X Y : Type*} [Countable K] [MeasurableSpace X] [MeasurableSpace Y]

/-- A uniform bound on every finite maximum passes to the countable supremum. -/
theorem extend {μ : Measure X} {ν : Measure Y} {F : K → X → ℝ≥0∞} {G : K → Y → ℝ≥0∞}
    (hf : ∀ k, Measurable (F k)) {A : ℝ≥0∞}
    (hle : ∀ s : Finset K, s.Nonempty →
      (∫⁻ x, ⨆ k : ↥s, F k x ∂μ) ≤ A * ∫⁻ y, ⨆ k : ↥s, G k y ∂ν) :
    (∫⁻ x, ⨆ k, F k x ∂μ) ≤ A * ∫⁻ y, ⨆ k, G k y ∂ν := by
  let U (s : Finset K) (x : X) := ⨆ k : ↥s, F k x
  have hU : Monotone U := by
    intro s t h x
    exact iSup_le fun k => le_iSup (fun a : ↥t => F a x) ⟨k, h k.property⟩
  have hm (s : Finset K) : Measurable (U s) :=
    Measurable.iSup (fun k : ↥s => hf k)
  calc
    _ ≤ ∫⁻ x, ⨆ s, U s x ∂μ := by
      refine lintegral_mono fun x => iSup_le fun k => ?_
      exact le_iSup_of_le ({k} : Finset K)
        (le_iSup (fun a : ↥({k} : Finset K) => F a x) ⟨k, mem_singleton_self _⟩)
    _ ≤ _ := by
      rw [lintegral_iSup_directed_of_measurable hm hU.directed_le]
      refine iSup_le fun s => ?_
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp [U]
      · exact (hle s hs).trans (mul_le_mul_right (lintegral_mono fun y =>
          iSup_le fun k : ↥s => le_iSup (fun a => G a y) k.val) _)

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma fromNorm {J : Type*} [Fintype J] [Nonempty J]
    (v : J → E) (L : ℝ → ℝ≥0∞) (hL : MonotoneOn L (Set.Ici 0)) :
    (⨆ j, L ‖v j‖) = L ‖v‖ := by
  have hle (j : J) := norm_le_pi_norm v j
  refine le_antisymm (iSup_le fun j => hL (norm_nonneg _) (norm_nonneg _) (hle j)) ?_
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun k => ‖v k‖) univ_nonempty
  have he : ‖v‖ = ‖v j‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => hj k (mem_univ k)) (hle j)
  rw [he]
  exact le_iSup (fun a => L ‖v a‖) j

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Write the finite subfamily as a single statistic with the product sup norm. -/
theorem viaNorm {μ : Measure X} {ν : Measure Y}
    {U : K → X → E} {D : K → Y → E} (L R : ℝ → ℝ≥0∞)
    (hL : MonotoneOn L (Set.Ici 0)) (hR : MonotoneOn R (Set.Ici 0))
    (hf : ∀ k, Measurable (fun x => L ‖U k x‖)) {A : ℝ≥0∞}
    (hle : ∀ s : Finset K, s.Nonempty →
      (∫⁻ x, L ‖fun k : ↥s => U k x‖ ∂μ) ≤ A * ∫⁻ y, R ‖fun k : ↥s => D k y‖ ∂ν) :
    (∫⁻ x, ⨆ k, L ‖U k x‖ ∂μ) ≤ A * ∫⁻ y, ⨆ k, R ‖D k y‖ ∂ν := by
  refine extend (F := fun k x => L ‖U k x‖) (G := fun k y => R ‖D k y‖) hf ?_
  intro s hs
  let : Nonempty ↥s := hs.to_subtype
  simp_rw [fromNorm (fun k : ↥s => U k _) L hL, fromNorm (fun k : ↥s => D k _) R hR]
  exact hle s hs

variable (P : I → Measure Ω) [∀ a, IsProbabilityMeasure (P a)]
    (H : K → (Fin m ↪ I) → (Fin m → Ω) → E)
    (hH : ∀ k i, Measurable (H k i))

private def bundle (s : Finset K) (i : Fin m ↪ I) (x : Fin m → Ω) (k : ↥s) := H k i x

include hH in
omit [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [Countable K] in
private lemma bundle_measurable (s : Finset K) (i : Fin m ↪ I) :
    Measurable (bundle H s i) := Measurable.of_eval fun k => hH k i

omit [NormedSpace ℝ E] [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Countable K] in
private lemma coupled_bundle (s : Finset K) (x : I → Ω) :
    coupled (bundle H s) x = (fun k : ↥s => coupled (H k) x) := by
  ext k
  simp only [coupled, orderedSum, Finset.sum_apply, bundle]

omit [NormedSpace ℝ E] [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Countable K] in
private lemma decoupled_bundle (s : Finset K) (y : I → Fin m → Ω) :
    decoupled (bundle H s) y = (fun k : ↥s => decoupled (H k) y) := by
  ext k
  simp only [decoupled, orderedSum, Finset.sum_apply, bundle]

variable {Φ : ℝ → ℝ} (hp : ∀ x, 0 ≤ x → 0 ≤ Φ x)
    (hm : MonotoneOn Φ (Set.Ici 0)) (hc : ConvexOn ℝ (Set.Ici 0) Φ)

include hm in
private lemma scaled {C : ℝ} (hC : 0 ≤ C) :
    MonotoneOn (fun x => ENNReal.ofReal (Φ (C * x))) (Set.Ici 0) :=
  fun _ ha _ hb hab => ENNReal.ofReal_le_ofReal (hm (mul_nonneg hC ha)
    (mul_nonneg hC hb) (mul_le_mul_of_nonneg_left hab hC))

include hH hp hm hc in
theorem forward (ho : 0 < m) :
    (∫⁻ x, ⨆ k, ENNReal.ofReal (Φ ‖coupled (H k) x‖) ∂Measure.pi P) ≤
    ∫⁻ y, ⨆ k, ENNReal.ofReal (Φ ((2 * (m : ℝ) - 1)^m * ‖decoupled (H k) y‖))
      ∂Measure.pi (fun a => Measure.pi fun _ : Fin m => P a) := by
  have hcst : 0 ≤ (2 * (m : ℝ) - 1)^m :=
    pow_nonneg (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast ho]) _
  rw [← one_mul (∫⁻ y, _ ∂Measure.pi (fun a => Measure.pi fun _ : Fin m => P a))]
  refine viaNorm (U := fun k => coupled (H k)) (D := fun k => decoupled (H k))
    _ _ (fun _ ha _ hb hab => ENNReal.ofReal_le_ofReal (hm ha hb hab)) (scaled hm hcst) ?_ ?_
  · intro k
    refine mf hm (Measurable.norm ?_) (fun _ => norm_nonneg _)
    unfold coupled orderedSum
    exact Finset.measurable_fun_sum _ fun i _ => (hH k i).comp
      (Measurable.of_eval fun j => measurable_pi_apply (i j))
  · intro s _
    simpa only [coupled_bundle, decoupled_bundle, one_mul] using
      convexDecoupling P (bundle H s) (bundle_measurable H hH s) hp hm hc ho

include hH hp hm hc in
theorem reverse (ho : 0 < m) (hs : ∀ k, SimultaneousSymmetry (H k)) :
    (∫⁻ y, ⨆ k, ENNReal.ofReal (Φ ‖decoupled (H k) y‖)
      ∂Measure.pi (fun a => Measure.pi fun _ : Fin m => P a)) ≤
    ∫⁻ x, ⨆ k, ENNReal.ofReal (Φ (reverseConstant m * ‖coupled (H k) x‖)) ∂Measure.pi P := by
  rw [← one_mul (∫⁻ x, _ ∂Measure.pi P)]
  refine viaNorm (U := fun k => decoupled (H k)) (D := fun k => coupled (H k))
    _ _ (fun _ ha _ hb hab => ENNReal.ofReal_le_ofReal (hm ha hb hab))
    (scaled hm (reverseConstant_pos ho).le) ?_ ?_
  · intro k
    refine mf hm (Measurable.norm ?_) (fun _ => norm_nonneg _)
    unfold decoupled orderedSum
    exact Finset.measurable_fun_sum _ fun i _ => (hH k i).comp
      (Measurable.of_eval fun j => (measurable_pi_apply j).comp (measurable_pi_apply (i j)))
  · intro s _
    have hsym : SimultaneousSymmetry (bundle H s) :=
      fun i x p => funext fun k => hs k i x p
    simpa only [coupled_bundle, decoupled_bundle, one_mul] using
      convexDecoupling_reverse P (bundle H s) (bundle_measurable H hH s) hsym hp hm hc ho

end Maxima

namespace Maxima

variable {K X Y : Type*} [Countable K] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {A : ℝ≥0∞} {C : ℝ}

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The event that some member exceeds the threshold is the increasing union
of the corresponding events for finite subfamilies. -/
theorem tails {U : K → X → E} {D : K → Y → E} {t : ℝ} (ht : 0 < t) (hC : 0 < C)
    (hle : ∀ s : Finset K, μ {x | t < ‖fun k : ↥s => U k x‖} ≤
      A * ν {y | t < C * ‖fun k : ↥s => D k y‖}) :
    μ {x | ∃ k, t < ‖U k x‖} ≤ A * ν {y | ∃ k, t < C * ‖D k y‖} := by
  let T (s : Finset K) := {x | t < ‖fun k : ↥s => U k x‖}
  have hm : Monotone T := by
    intro s s' h x hx
    change t < ‖fun k : ↥s => U k x‖ at hx
    change t < ‖fun k : ↥s' => U k x‖
    refine lt_of_lt_of_le hx ?_
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun k => norm_le_pi_norm (fun a : ↥s' => U a x) ⟨k, h k.property⟩
  calc
    _ ≤ μ (⋃ s, T s) := by
      apply measure_mono
      rintro x ⟨k, hk⟩
      exact Set.mem_iUnion.mpr ⟨{k}, hk.trans_le
        (norm_le_pi_norm (fun a : ↥({k} : Finset K) => U a x) ⟨k, mem_singleton_self _⟩)⟩
    _ ≤ _ := by
      rw [hm.measure_iUnion]
      refine iSup_le fun s => (hle s).trans (mul_le_mul_right (measure_mono ?_) _)
      intro y hy
      change t < C * ‖fun k : ↥s => D k y‖ at hy
      change ∃ k, t < C * ‖D k y‖
      by_contra hn
      exact (not_le.mpr hy) (by
        rw [← le_div_iff₀' hC, pi_norm_le_iff_of_nonneg (div_nonneg ht.le hC.le)]
        intro k
        exact (le_div_iff₀' hC).mpr (le_of_not_gt fun h => hn ⟨k.val, h⟩))

omit [NormedSpace ℝ E] in
/-- Integrate a tail comparison for the finite sup norm, then pass to the
countable class. This includes powers strictly between zero and one. -/
theorem moments {U : K → X → E} {D : K → Y → E} (hU : ∀ k, Measurable (U k))
    (hD : ∀ k, Measurable (D k)) (hA : A ≠ ∞) (hC : 0 < C) {p : ℝ} (hp : 0 < p)
    (hle : ∀ s : Finset K, ∀ t : ℝ, 0 < t → μ {x | t < ‖fun k : ↥s => U k x‖} ≤
      A * ν {y | t < C * ‖fun k : ↥s => D k y‖}) :
    (∫⁻ x, ⨆ k, ENNReal.ofReal (‖U k x‖ ^ p) ∂μ) ≤
      A * ∫⁻ y, ⨆ k, ENNReal.ofReal ((C * ‖D k y‖) ^ p) ∂ν := by
  refine viaNorm (U := U) (D := D) (fun x => ENNReal.ofReal (x^p))
    (fun x => ENNReal.ofReal ((C*x)^p))
    (fun _ ha _ _ hab => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ha hab hp.le))
    (fun _ ha _ _ hab => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_nonneg hC.le ha)
      (mul_le_mul_of_nonneg_left hab hC.le) hp.le))
    (fun k => ((hU k).norm.pow_const p).ennreal_ofReal) ?_
  intro s _
  let u (x : X) (k : ↥s) := U k x
  let d (y : Y) (k : ↥s) := D k y
  have hu : Measurable u := Measurable.of_eval fun k => hU k
  have hd : Measurable d := Measurable.of_eval fun k => hD k
  change (∫⁻ x, ENNReal.ofReal (‖u x‖^p) ∂μ) ≤
    A * ∫⁻ y, ENNReal.ofReal ((C * ‖d y‖)^p) ∂ν
  rw [lintegral_eq_lintegral_meas_lt μ (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        (hu.norm.pow_const p).aemeasurable,
      lintegral_eq_lintegral_meas_lt ν (.of_forall fun _ =>
        Real.rpow_nonneg (mul_nonneg hC.le (norm_nonneg _)) _)
        ((measurable_const.mul hd.norm).pow_const p).aemeasurable,
      ← lintegral_const_mul' _ _ hA]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  have ht' : 0 < t := ht
  have eq (x : ℝ) (hx : 0 ≤ x) : t < x ^ p ↔ t ^ p⁻¹ < x := by
    rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg ht'.le _) hx hp, Real.rpow_inv_rpow ht'.le hp.ne']
  simp only [eq _ (norm_nonneg _), eq _ (mul_nonneg hC.le (norm_nonneg _))]
  exact hle s _ (Real.rpow_pos_of_pos ht' _)

end Maxima

end SomeBounds.Decoupling

end

/-
A sum of terms that each read at most m independent uniform coordinates has
a fourth-moment bound independent of the number of coordinates. The alphabet
is arbitrary and finite. At one coordinate we use the conditional mean and
a remainder of order at most m - 1.
-/

open Finset
open scoped Classical BigOperators
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.FiniteOrder

variable {I J A : Type*} {m : ℕ}

/-- A finite sum of terms, each depending on at most m coordinates. -/
inductive OrderLE (m : ℕ) : ((I → A) → ℝ) → Prop
  | term (f : (I → A) → ℝ) (s : Finset I) (hs : s.card ≤ m)
      (hf : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) : OrderLE m f
  | add {f g : (I → A) → ℝ} (hf : OrderLE m f) (hg : OrderLE m g) :
      OrderLE m (fun x => f x + g x)

lemma OrderLE.const (c : ℝ) : OrderLE (I := I) (A := A) m (fun _ => c) :=
  .term _ ∅ (by simp) (by intros; rfl)

lemma OrderLE.sum {B : Type*} (s : Finset B) (f : B → (I → A) → ℝ)
    (hf : ∀ b ∈ s, OrderLE m (f b)) : OrderLE m (fun x => ∑ b ∈ s, f b x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (OrderLE.const (I := I) (A := A) (m := m) 0)
  | @insert b s hb ih =>
    simp only [sum_insert hb]
    exact .add (hf _ (mem_insert_self _ _)) (ih fun a ha => hf a (mem_insert_of_mem ha))

lemma OrderLE.order_zero {f : (I → A) → ℝ} (h : OrderLE 0 f) (x y : I → A) :
    f x = f y := by
  induction h with
  | term g s hs hg =>
    have he : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    exact hg x y (by simp [he])
  | add _ _ hf hg => exact congrArg₂ (· + ·) hf hg

lemma OrderLE.relabel {f : (I → A) → ℝ} (h : OrderLE m f) (e : I ≃ J) :
    OrderLE m (fun x : J → A => f (x ∘ e)) := by
  induction h with
  | term g s hs hg =>
    refine .term _ (s.map e.toEmbedding) (by simpa using hs) ?_
    intro x y hxy
    exact hg _ _ fun i hi => hxy _ (mem_map.mpr ⟨i, hi, rfl⟩)
  | add _ _ hf hg => exact .add hf hg

variable [Fintype A] [Nonempty A]

def join (a : A) (x : I → A) : Option I → A := fun i => Option.casesOn i a x

def mean (f : (Option I → A) → ℝ) (x : I → A) : ℝ := 𝔼 a, f (join a x)

def rest (f : (Option I → A) → ℝ) (a : A) (x : I → A) := f (join a x) - mean f x

variable [Fintype I]

omit [Nonempty A] in
/-- The remainder at the new coordinate loses one order, since the terms
that do not read that coordinate disappear. -/
lemma OrderLE.peel {f : (Option I → A) → ℝ} (h : OrderLE (m+1) f) :
    OrderLE (m+1) (mean f) ∧ ∀ a, OrderLE m (rest f a) := by
  induction h with
  | term g s hs hg =>
    let t := univ.filter fun i : I => some i ∈ s
    let e : I ↪ Option I := ⟨some, fun _ _ h => Option.some.inj h⟩
    have hsub : t.map e ⊆ s := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact (mem_filter.mp hj).2
    have hj (a : A) (x y : I → A) (hxy : ∀ i ∈ t, x i = y i) :
        g (join a x) = g (join a y) := by
      refine hg _ _ ?_
      rintro (_|i) hi
      · rfl
      · exact hxy i (mem_filter.mpr ⟨mem_univ i, hi⟩)
    have hmean (x y : I → A) (hxy : ∀ i ∈ t, x i = y i) : mean g x = mean g y :=
      expect_congr rfl fun a _ => hj a x y hxy
    refine ⟨.term _ t ?_ hmean, ?_⟩
    · simpa using (card_le_card hsub).trans hs
    intro a
    by_cases hn : none ∈ s
    · have hb : insert none (t.map e) ⊆ s := insert_subset hn hsub
      have hc := (card_le_card hb).trans hs
      have he : none ∉ t.map e := by simp [e]
      rw [card_insert_of_notMem he, card_map] at hc
      exact .term _ t (Nat.le_of_succ_le_succ hc) fun x y hxy =>
        congrArg₂ (· - ·) (hj a x y hxy) (hmean x y hxy)
    · have he (x : I → A) (b : A) : g (join b x) = g (join a x) := by
        refine hg _ _ ?_
        rintro (_|i) hi
        · exact (hn hi).elim
        · rfl
      refine .term _ ∅ (by simp) ?_
      intro x y _
      simp only [rest, mean, he]
      have ho : Nonempty A := ⟨a⟩
      rw [Fintype.expect_const, Fintype.expect_const, sub_self, sub_self]
  | @add f g _ _ hf hg =>
    have hfg : mean (fun x => f x + g x) = fun x => mean f x + mean g x :=
      funext fun x => expect_add_distrib _ _ _
    refine ⟨hfg.symm ▸ .add hf.1 hg.1, fun a => ?_⟩
    have hrest : rest (fun x => f x + g x) a = fun x => rest f a x + rest g a x := by
      funext x
      unfold rest
      rw [hfg]
      ring
    rw [hrest]
    exact .add (hf.2 a) (hg.2 a)

section Algebra
variable {X : Type*} [Fintype X] [Nonempty X]

def second (f : X → ℝ) : ℝ := 𝔼 x, (f x)^2
def fourth (f : X → ℝ) : ℝ := 𝔼 x, (f x)^4

omit [Nonempty X] in
lemma second_nn (f : X → ℝ) : 0 ≤ second f := expect_nonneg fun _ _ => sq_nonneg _

/-- At a single coordinate the linear term vanishes. -/
private lemma square_step (a : ℝ) (b : A → ℝ) (hz : 𝔼 i, b i = 0) :
    (𝔼 i, (a+b i)^2) = a^2 + 𝔼 i, (b i)^2 := by
  simp_rw [add_sq, expect_add_distrib, ← mul_expect, hz, Fintype.expect_const, mul_zero, add_zero]

private lemma fourth_step (a : ℝ) (b : A → ℝ) (hz : 𝔼 i, b i = 0) :
    (𝔼 i, (a+b i)^4) ≤ a^4 + (𝔼 i, 8 * (a^2 * (b i)^2)) + 𝔼 i, 3 * (b i)^4 := by
  calc
    _ ≤ 𝔼 i, (a^4 + (4*a^3) * b i + 8 * (a^2 * (b i)^2) + 3 * (b i)^4) := by
      apply expect_le_expect
      intro i _
      linarith only [sq_nonneg (a*b i - b i^2)]
    _ = _ := by
      simp only [expect_add_distrib, ← mul_expect, hz, Fintype.expect_const, mul_zero, add_zero]

omit [Nonempty X] in
private lemma cross {a b : X → ℝ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : fourth a ≤ u^2) (hb : fourth b ≤ v^2) :
    (𝔼 x, (a x)^2 * (b x)^2) ≤ u * v := by
  have ht := expect_mul_sq_le_sq_mul_sq univ (fun x => (a x)^2) (fun x => (b x)^2)
  simp only [← pow_mul, show 2*2 = 4 by rfl] at ht
  apply le_of_sq_le_sq _ (mul_nonneg hu hv)
  rw [mul_pow]
  exact ht.trans (mul_le_mul ha hb (expect_nonneg fun _ _ => by positivity) (sq_nonneg _))

omit [Nonempty A] in
private lemma bound_squares (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) :
    (𝔼 a, r a ^ 2) ≤ Fintype.card A * (𝔼 a, r a)^2 := by
  let z := 𝔼 a, r a
  have h (a) : r a ≤ Fintype.card A * z := by
    unfold z
    rw [Fintype.card_mul_expect]
    exact single_le_sum (fun i _ => hr i) (mem_univ a)
  calc
    _ ≤ 𝔼 a, (Fintype.card A * z) * r a :=
      expect_le_expect fun a _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (h a) (hr a)
    _ = _ := by rw [← mul_expect]; unfold z; ring

omit [Nonempty A] in
/-- Averages over a product can be taken in either order. -/
private lemma average_join (g : (Option I → A) → ℝ) :
    (𝔼 z, g z) = 𝔼 x : I → A, 𝔼 a, g (join a x) := by
  let e := Equiv.piOptionEquivProd (α := I) (β := fun _ => A)
  rw [← Fintype.expect_equiv e.symm (fun z => g (join z.1 z.2)) g (fun _ => rfl)]
  rw [← univ_product_univ, expect_product, expect_comm]

omit [Fintype I] in
private lemma rest_zero (f : (Option I → A) → ℝ) (x : I → A) :
    (𝔼 a, rest f a x) = 0 := by
  unfold rest
  rw [expect_sub_distrib, Fintype.expect_const]
  exact sub_self _

private lemma second_split (f : (Option I → A) → ℝ) :
    second f = second (mean f) + 𝔼 a, second (rest f a) := by
  unfold second
  rw [average_join, expect_comm (f := fun a x => rest f a x ^ 2), ← expect_add_distrib]
  apply expect_congr rfl
  intro x _
  have h := square_step (mean f x) (fun a => rest f a x) (rest_zero f x)
  simpa only [rest, add_sub_cancel] using h

private lemma fourth_split (f : (Option I → A) → ℝ) :
    fourth f ≤ fourth (mean f) +
      8 * (𝔼 a, 𝔼 x, mean f x ^ 2 * rest f a x ^ 2) + 3 * 𝔼 a, fourth (rest f a) := by
  unfold fourth
  rw [average_join, expect_comm (f := fun a x => mean f x ^ 2 * rest f a x ^ 2),
    expect_comm (f := fun a x => rest f a x ^ 4), mul_expect, mul_expect,
    ← expect_add_distrib, ← expect_add_distrib]
  apply expect_le_expect
  intro x _
  have h := fourth_step (mean f x) (fun a => rest f a x) (rest_zero f x)
  simpa only [rest, add_sub_cancel, ← mul_expect] using h

end Algebra

/-- The constant depends on the alphabet and the order alone. -/
def factor (A : Type*) [Fintype A] : ℝ := 4 * Fintype.card A

lemma factor_ge : 4 ≤ factor A := by
  have h : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  unfold factor
  linarith

lemma factor_pos : 0 < factor A := lt_of_lt_of_le (by norm_num) factor_ge

private lemma collect {n u v r : ℝ} (hn : 1 ≤ n) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    ((r * (4*n)) * u)^2 + 8 * (((r * (4*n)) * u) * r * v) + 3 * (r^2 * (n * v^2)) ≤
      ((r * (4*n)) * (u+v))^2 := by
  have h1 : 8 ≤ 2 * (4*n) := by linarith
  have h2 : 3 * n ≤ (4*n)^2 := by nlinarith
  have e := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ((r*(4*n))*u)*r*v by positivity)
  have g := mul_le_mul_of_nonneg_right h2 (show 0 ≤ r^2 * v^2 by positivity)
  linarith only [e,g]

private lemma join_bound (f : (Option I → A) → ℝ)
    (ha : fourth (mean f) ≤ (factor A^(m+1) * second (mean f))^2)
    (hb : ∀ i, fourth (rest f i) ≤ (factor A^m * second (rest f i))^2) :
    fourth f ≤ (factor A^(m+1) * second f)^2 := by
  let u := second (mean f)
  let v := fun i => second (rest f i)
  let r := factor A^m
  have hu := second_nn (mean f)
  have hv (i) : 0 ≤ v i := second_nn _
  have hr : 0 ≤ r := pow_nonneg factor_pos.le _
  have hc : (𝔼 i, 𝔼 x, mean f x ^ 2 * rest f i x ^ 2) ≤
      (factor A^(m+1) * u) * r * 𝔼 i, v i := by
    rw [mul_expect]
    refine expect_le_expect fun i _ => ?_
    rw [mul_assoc (factor A^(m+1) * u)]
    exact cross (mul_nonneg (pow_nonneg factor_pos.le _) hu) (mul_nonneg hr (hv i)) ha (hb i)
  have hd : (𝔼 i, fourth (rest f i)) ≤ r^2 * (Fintype.card A * (𝔼 i, v i)^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (bound_squares v hv) (sq_nonneg r))
    rw [mul_expect]
    exact expect_le_expect fun i _ => (hb i).trans_eq (mul_pow _ _ _)
  refine (fourth_split f).trans ?_
  rw [second_split]
  refine (add_le_add (add_le_add ha (mul_le_mul_of_nonneg_left hc (by norm_num)))
    (mul_le_mul_of_nonneg_left hd (by norm_num))).trans ?_
  rw [pow_succ]
  exact collect (show (1 : ℝ) ≤ Fintype.card A by exact_mod_cast Fintype.card_pos (α := A))
    hu (expect_nonneg fun i _ => hv i) hr

private lemma constant_bound {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) (m : ℕ) :
    fourth (fun _ : X => c) ≤ (factor A^m * second (fun _ : X => c))^2 := by
  have h : 1 ≤ factor A^m := one_le_pow₀ ((show (1 : ℝ) ≤ 4 by norm_num).trans factor_ge)
  simp only [fourth, second, Fintype.expect_const, mul_pow]
  simpa only [← pow_mul, one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ h (n := 2))
    (show 0 ≤ (c^2)^2 by positivity)

theorem fourth_le (f : (I → A) → ℝ) (hf : OrderLE m f) :
    fourth f ≤ (factor A^m * second f)^2 := by
  refine Fintype.induction_empty_option (P := fun J => ∀ (t : Fintype (J → A)) (k : ℕ) (g : (J → A) → ℝ),
    OrderLE k g → @fourth _ t g ≤ (factor A^k * @second _ t g)^2) ?_ ?_ ?_ I inferInstance m f hf
  · intro J K _ e ih t k g hg
    let := Fintype.ofEquiv _ e.symm
    let d := e.arrowCongr (Equiv.refl A)
    have h := ih inferInstance k _ (hg.relabel e.symm)
    unfold fourth second at h ⊢
    rw [← Fintype.expect_equiv d (fun x => g (x ∘ e.symm)^4) (fun x => g x^4) (fun _ => rfl),
        ← Fintype.expect_equiv d (fun x => g (x ∘ e.symm)^2) (fun x => g x^2) (fun _ => rfl)]
    exact h
  · intro t k g _
    let x : PEmpty → A := PEmpty.elim
    have he : g = fun _ => g x := funext fun y => congrArg g (Subsingleton.elim y x)
    rw [he]
    exact constant_bound _ _
  · intro J _ ih
    let std : Fintype (Option J → A) := inferInstance
    intro t k g hg
    rw [Subsingleton.elim t std]
    clear t
    cases k with
    | zero =>
      let x : Option J → A := fun _ => Classical.arbitrary A
      have he : g = fun _ => g x := funext fun y => hg.order_zero y x
      rw [he]
      exact constant_bound _ _
    | succ k =>
      obtain ⟨ha,hb⟩ := hg.peel
      exact join_bound g (ih inferInstance _ _ ha) (fun i => ih inferInstance _ _ (hb i))

def hit (t x : ℝ) : ℝ := if t < x then 1 else 0

lemma hit_mono {a b : ℝ} (t : ℝ) (h : a ≤ b) : hit t a ≤ hit t b := by
  unfold hit
  split_ifs with ha hb <;> first | exact le_rfl | exact zero_le_one | exact (hb (ha.trans_le h)).elim

lemma hit_nn (t x : ℝ) : 0 ≤ hit t x := by unfold hit; split <;> simp

def cost (A : Type*) [Fintype A] (m : ℕ) : ℝ := 4 * (factor A^m)^2

/-- A large second moment forces a nonvanishing fraction of large values.
The fraction is independent of the number of coordinates. -/
theorem lower (f : (I → A) → ℝ) (hf : OrderLE m f)
    {t : ℝ} (hs : 4*t^2 < second f) :
    1 ≤ cost A m * 𝔼 x, hit t |f x| := by
  let b := fun x => hit t |f x|
  have hb (x) : 0 ≤ b x := hit_nn _ _
  have he : 0 ≤ 𝔼 x, b x := expect_nonneg fun x _ => hb x
  have h : second f ≤ t^2 + 𝔼 x, (f x)^2 * b x := by
    rw [← Fintype.expect_const (ι := I → A) (t^2), ← expect_add_distrib]
    refine expect_le_expect fun x _ => ?_
    dsimp [b, hit]
    split
    · rw [mul_one]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rename_i hc
      rw [mul_zero, add_zero]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hc) 2
  have hsq : (second f / 2)^2 ≤ (𝔼 x, (f x)^2 * b x)^2 :=
    pow_le_pow_left₀ (div_nonneg (second_nn f) (by norm_num)) (by linarith [sq_nonneg t]) _
  have hcs := expect_mul_sq_le_sq_mul_sq univ (fun x => (f x)^2) b
  have hid (x) : b x ^ 2 = b x := by unfold b hit; split <;> simp
  simp only [hid, ← pow_mul, show 2*2 = 4 by rfl] at hcs
  have hu := hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right (fourth_le f hf) he))
  have hp : 0 < second f := lt_of_le_of_lt (by positivity) hs
  change 1 ≤ 4 * (factor A ^ m)^2 * (𝔼 x, b x)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hu]

theorem lower_mean (f : (I → A) → ℝ) (hf : OrderLE m f)
    {t : ℝ} (ht : 0 ≤ t) (hs : 2*t < 𝔼 x, f x) :
    1 ≤ cost A m * 𝔼 x, hit t |f x| := by
  have h := expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)
  simp only [mul_one, one_pow, Fintype.expect_const] at h
  exact lower f hf (lt_of_lt_of_le (by nlinarith) h)

end SomeBounds.Decoupling.FiniteOrder

open MeasureTheory
namespace SomeBounds.Decoupling.FiniteOrder
variable {I A B Z X Y E : Type*} [Fintype I] [Fintype A] [Fintype B] {m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def average {J : Type*} [Fintype J] (f : J → E) := (Fintype.card J : ℝ)⁻¹ • ∑ i, f i

/-- A norming functional reduces a single large vector average to a real average.
It can be chosen separately at each data set. -/
lemma lower_norm [Nonempty A] (v : (I → A) → E)
    (h : ∀ g : E →L[ℝ] ℝ, OrderLE m (fun i => g (v i)))
    {t : ℝ} (ht : 0 ≤ t) (hv : 2*t < ‖average v‖) :
    1 ≤ cost A m * 𝔼 i, hit t ‖v i‖ := by
  obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℝ (average v)
  change g (average v) = ‖average v‖ at he
  have hl : 2 * t < 𝔼 i, g (v i) := by
    rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul]
    rw [← he, average, map_smul, map_sum, smul_eq_mul] at hv
    exact hv
  refine (lower_mean _ (h g) ht hl).trans ?_
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun i _ => hit_mono _ ?_)
    (by unfold cost; positivity)
  rw [← Real.norm_eq_abs]
  exact (g.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hg)

variable [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Z} [IsProbabilityMeasure μ] {ν : Measure X} {ρ : Measure Y}

private lemma block_tail [Nonempty A] {D : Y → E} (hd : Measurable D)
    (T : (I → A) → Z → Y) (hT : ∀ i, MeasurePreserving (T i) μ ρ)
    (ho : ∀ z (g : E →L[ℝ] ℝ), OrderLE m (fun i => g (D (T i z))))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {z | 2*t < ‖average fun i => D (T i z)‖} ≤
      cost A m * ρ.real {y | t < ‖D y‖} := by
  let V (z : Z) := average fun i => D (T i z)
  let S := {z | 2*t < ‖V z‖}
  let R := {y | t < ‖D y‖}
  have hV : Measurable V := measurable_const.smul
    (Finset.measurable_fun_sum _ fun i _ => hd.comp (hT i).measurable)
  have hs : MeasurableSet S := measurableSet_lt measurable_const hV.norm
  have hr : MeasurableSet R := measurableSet_lt measurable_const hd.norm
  let F (i : I → A) := ((T i) ⁻¹' R).indicator (fun _ => (1 : ℝ))
  have hf (i) : Integrable (F i) μ :=
    (integrable_const _).indicator ((hT i).measurable hr)
  have hi (i) : (∫ z, F i z ∂μ) = ρ.real R :=
    (integral_indicator_one ((hT i).measurable hr)).trans ((hT i).measureReal_preimage hr.nullMeasurableSet)
  have hE : Integrable (fun z => 𝔼 i, F i z) μ := by
    simp only [expect_eq_sum_div_card]
    exact (integrable_finsetSum _ (fun i _ => hf i)).div_const _
  change μ.real S ≤ cost A m * ρ.real R
  rw [← integral_indicator_one hs]
  calc
    _ ≤ ∫ z, cost A m * (𝔼 i, F i z) ∂μ := by
      refine integral_mono ((integrable_const _).indicator hs) (hE.const_mul _) fun z => ?_
      by_cases h : z ∈ S
      · rw [Set.indicator_of_mem h]
        simpa only [F, R, Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq, Pi.one_apply, hit] using
          lower_norm (fun i => D (T i z)) (ho z) ht h
      · rw [Set.indicator_of_notMem h]
        exact mul_nonneg (by unfold cost; positivity)
          (expect_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    _ = _ := by
      rw [integral_const_mul]
      simp only [expect_eq_sum_div_card, integral_div, integral_finsetSum _ (fun i _ => hf i), hi]
      rw [← expect_eq_sum_div_card, Fintype.expect_const]

/-- Compare tails by a finite signed sum of uniform averages. The number
of averages and their alphabets can depend on the order but not on the sample size. -/
theorem compare {U : X → E} {D : Y → E} (hu : Measurable U) (hd : Measurable D)
    {π : Z → X} (hπ : MeasurePreserving π μ ν)
    {S : B → Type*} [∀ b, Fintype (S b)] (T : ∀ b, (I → S b) → Z → Y)
    (hT : ∀ b i, MeasurePreserving (T b i) μ ρ)
    (ho : ∀ b z (g : E →L[ℝ] ℝ), OrderLE m (fun i => g (D (T b i z))))
    (w : B → ℝ) (hw : ∀ b, w b ≠ 0 → Nonempty (S b))
    (he : ∀ z, U (π z) = ∑ b, w b • average (fun i => D (T b i z)))
    {t : ℝ} (ht : 0 ≤ t) :
    ν.real {x | (∑ b, |w b|) * (2*t) < ‖U x‖} ≤
      (∑ b, cost (S b) m) * ρ.real {y | t < ‖D y‖} := by
  let L (b : B) := {z | w b ≠ 0 ∧ 2*t < ‖average fun i => D (T b i z)‖}
  rw [← hπ.measureReal_preimage (measurableSet_lt measurable_const hu.norm).nullMeasurableSet]
  refine le_trans (measureReal_mono (s₂ := ⋃ b, L b) ?_) ?_
  · intro z hz
    by_contra hn
    change (∑ b, |w b|) * (2*t) < ‖U (π z)‖ at hz
    rw [he, sum_mul] at hz
    refine hz.not_ge ((norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_))
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hb : w b = 0
    · simp [hb]
    · exact mul_le_mul_of_nonneg_left
        (le_of_not_gt fun h => hn (Set.mem_iUnion.mpr ⟨b, hb, h⟩)) (abs_nonneg _)
  · rw [sum_mul]
    refine (measureReal_iUnion_fintype_le L).trans (sum_le_sum fun b _ => ?_)
    by_cases hb : w b = 0
    · have h : L b = ∅ := by simp [L, hb]
      rw [h, measureReal_empty]
      exact mul_nonneg (by unfold cost; positivity) measureReal_nonneg
    · let : Nonempty (S b) := hw b hb
      exact le_trans (measureReal_mono (s₁ := L b) (fun _ h => h.2)) (block_tail hd (T b) (hT b) (ho b) ht)

end SomeBounds.Decoupling.FiniteOrder

end

@[expose] public noncomputable section

namespace SomeBounds.Decoupling
open scoped Classical ENNReal

variable {I Ω E : Type*} [Fintype I] {m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common, deliberately loose constant for both tail inequalities. -/
def tailConstant (m : ℕ) : ℝ :=
  max (max (2 * (2 * (m : ℝ) - 1)^m) (2 * reverseConstant m))
    (max (∑ _ : Fin m → Bool, FiniteOrder.cost (Fin m) m)
      (∑ s : Finset (Fin m), FiniteOrder.cost ↥s m))

theorem tailConstant_pos (hm : 0 < m) : 0 < tailConstant m :=
  lt_of_lt_of_le (mul_pos (by norm_num) (reverseConstant_pos hm))
    ((le_max_right _ _).trans (le_max_left _ _))

private lemma standard_tail {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {u : X → ℝ} {d : Y → ℝ} {A B C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    (ha : 2 * A ≤ C) (hb : B ≤ C)
    (hle : ∀ r : ℝ, 0 ≤ r → μ.real {x | A * (2*r) < u x} ≤ B * ν.real {y | r < d y}) :
    μ {x | t < u x} ≤ ENNReal.ofReal C * ν {y | t < C * d y} := by
  have hw : A * (2 * (t/C)) ≤ t := by
    rw [← mul_assoc, mul_comm A, ← mul_div_assoc, div_le_iff₀ hC, mul_comm t]
    exact mul_le_mul_of_nonneg_right ha ht.le
  have he : {y | t/C < d y} = {y | t < C * d y} :=
    Set.ext fun _ => div_lt_iff₀' hC
  have h := hle (t/C) (div_nonneg ht.le hC.le)
  rw [he] at h
  have h' : μ.real {x | t < u x} ≤ C * ν.real {y | t < C * d y} :=
    le_trans (measureReal_mono (fun _ hx => hw.trans_lt hx))
      (h.trans (mul_le_mul_of_nonneg_right hb measureReal_nonneg))
  simpa only [measureReal_def, ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal h'

-- An arbitrary tuple touches at most m distinct rows of the assignment.
omit [NormedSpace ℝ E] in
private lemma tupleOrder {A : Type*} (F : (Fin m ↪ I) → (I → A) → E)
    (hF : ∀ i a b, (∀ j, a (i j) = b (i j)) → F i a = F i b)
    (g : E →+ ℝ) :
    FiniteOrder.OrderLE m (fun a => g (orderedSum fun i => F i a)) := by
  simp only [orderedSum, map_sum]
  refine FiniteOrder.OrderLE.sum univ (fun i a => g (F i a)) ?_
  intro i _
  refine .term _ (univ.image i) (card_image_le.trans (by simp)) ?_
  exact fun a b h => congrArg g (hF i a b (fun j => h _ (mem_image_of_mem _ (mem_univ j))))

variable [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : I → Measure Ω) [∀ a, IsProbabilityMeasure (P a)]
    (f : (Fin m ↪ I) → (Fin m → Ω) → E) (hf : ∀ i, Measurable (f i))

include hf in
theorem tailDecoupling (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    (Measure.pi P) {x | t < ‖coupled f x‖} ≤ ENNReal.ofReal (tailConstant m) *
      (Measure.pi (fun a => Measure.pi fun _ : Fin m => P a))
        {y | t < tailConstant m * ‖decoupled f y‖} := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let w := fun s : Mask m => ∏ j, coeff m (s j)
  have mass : ∑ s, |w s| = (2 * (m : ℝ) - 1)^m := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [w, abs_prod]
    rw [← Fintype.prod_sum (fun (_ : Fin m) s => |coeff m s|)]
    have e : (∑ s, |coeff m s|) = 2 * (m : ℝ) - 1 := by
      simp [coeff, abs_of_nonpos (sub_nonpos.mpr hm1)]
      ring
    simp only [e, prod_const, card_univ, Fintype.card_fin]
  refine standard_tail (u := fun x => ‖coupled f x‖) (d := fun y => ‖decoupled f y‖)
    (A := ∑ s, |w s|) (B := ∑ _ : Mask m, FiniteOrder.cost (Fin m) m)
    (tailConstant_pos hm) ht ?_ ((le_max_left _ _).trans (le_max_right _ _)) ?_
  · rw [mass]; exact (le_max_left _ _).trans (le_max_left _ _)
  intro r hr
  let μ := Measure.pi fun a => Measure.pi fun _ : Option (Fin m) => P a
  let b (s : Mask m) (c j : Fin m) := hit j c (s j)
  have hb (s : Mask m) (c j k : Fin m) (hj : b s c j = true) (hk : b s c k = true) : j = k := by
    unfold b hit at hj hk
    split_ifs at hj hk
    subst_vars
    rfl
  let T := fun s (a : I → Fin m) (z : I → Option (Fin m) → Ω) i =>
    z i ∘ select (b s (a i)) (hb _ _)
  have hT (s a) : MeasurePreserving (T s a) μ
      (Measure.pi fun i => Measure.pi fun _ : Fin m => P i) :=
    measurePreserving_pi _ _ fun i => projectLaw (fun _ => P i) (select _ (hb s (a i)))
  have hπ : MeasurePreserving (fun z : I → Option (Fin m) → Ω => fun i => z i none)
      μ (Measure.pi P) := measurePreserving_pi _ _ fun i =>
        measurePreserving_eval (fun _ => P i) none
  refine FiniteOrder.compare (U := coupled f) (D := decoupled f) (m := m)
    (I := I) (S := fun _ : Mask m => Fin m) ?_ ?_ hπ T hT ?_ w (fun _ _ => inferInstance) ?_ hr
  · unfold coupled orderedSum
    exact Finset.measurable_fun_sum _ fun i _ => (hf i).comp
      (Measurable.of_eval fun j => measurable_pi_apply (i j))
  · unfold decoupled orderedSum
    exact Finset.measurable_fun_sum _ fun i _ => (hf i).comp
      (Measurable.of_eval fun j => (measurable_pi_apply j).comp (measurable_pi_apply (i j)))
  · intro s z g
    refine tupleOrder (fun i a => f i (fun j => T s a z (i j) j)) ?_ g.toLinearMap.toAddMonoidHom
    intro i a a' h
    apply congrArg (f i)
    funext j
    unfold T
    rw [h j]
  · intro z
    unfold coupled decoupled orderedSum FiniteOrder.average
    simp only [smul_sum]
    simp_rw [sum_comm (γ := I → Fin m) (α := Fin m ↪ I)]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    let g := fun d : Mask m => f i (fun j => z (i j) (if d j then none else some j))
    let N := (Fintype.card (I → Fin m) : ℝ)
    change g (fun _ => true) = ∑ s, ∑ a : I → Fin m,
      w s • N⁻¹ • g (fun j => b s (a (i j)) j)
    rw [sum_comm]
    simp only [smul_comm (w _ : ℝ) N⁻¹, ← smul_sum]
    have e := restrictAvg i (fun a => ∑ s, w s • g (fun j => b s (a j) j))
    refine Eq.trans ?_ e.symm
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact (inv_smul_eq_iff₀ (show (m : ℝ)^m ≠ 0 by positivity)).2 (maskSum g) |>.symm

include hf in
theorem tailDecoupling_reverse (hm : 0 < m) (hs : SimultaneousSymmetry f)
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi (fun a => Measure.pi fun _ : Fin m => P a))
      {y | t < ‖decoupled f y‖} ≤ ENNReal.ofReal (tailConstant m) *
      (Measure.pi P) {x | t < tailConstant m * ‖coupled f x‖} := by
  let ν := Measure.pi (fun a => Measure.pi fun _ : Fin m => P a)
  let w := fun s : Finset (Fin m) => (-1 : ℝ)^sᶜ.card * (s.card : ℝ)^m / m.factorial
  have mass : (∑ s, |w s|) = reverseConstant m := by
    simp only [w, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, ← sum_div, reverseConstant]
  refine standard_tail (d := fun x => ‖coupled f x‖) (u := fun y => ‖decoupled f y‖)
    (A := ∑ s, |w s|) (B := ∑ s : Finset (Fin m), FiniteOrder.cost ↥s m)
    (tailConstant_pos hm) ht ?_ ((le_max_right _ _).trans (le_max_right _ _)) ?_
  · rw [mass]; exact (le_max_right _ _).trans (le_max_left _ _)
  intro r hr
  let T := fun (s : Finset (Fin m)) (a : I → ↥s) => Reverse.pick (I := I) (Ω := Ω) ⟨s,a⟩
  have hT (s a) : MeasurePreserving (T s a) ν (Measure.pi P) :=
    measurePreserving_pi _ _ fun i => measurePreserving_eval (fun _ => P i) (a i).val
  refine FiniteOrder.compare (U := decoupled f) (D := coupled f) (m := m)
    (I := I) (S := fun s : Finset (Fin m) => ↥s) ?_ ?_ (MeasurePreserving.id ν)
    T hT ?_ w ?_ ?_ hr
  · unfold decoupled orderedSum
    exact Finset.measurable_fun_sum _ fun i _ => (hf i).comp
      (Measurable.of_eval fun j => (measurable_pi_apply j).comp (measurable_pi_apply (i j)))
  · unfold coupled orderedSum
    exact Finset.measurable_fun_sum _ fun i _ => (hf i).comp
      (Measurable.of_eval fun j => measurable_pi_apply (i j))
  · intro s z g
    refine tupleOrder (fun i a => f i (fun j => T s a z (i j))) ?_ g.toLinearMap.toAddMonoidHom
    intro i a a' h
    apply congrArg (f i)
    funext j
    unfold T Reverse.pick
    simp only [h j]
  · intro s h
    by_contra hn
    have he : s = ∅ := not_nonempty_iff_eq_empty.mp fun hs => hn hs.to_subtype
    simp [w, he, zero_pow hm.ne'] at h
  · intro z
    have hp : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hi := Reverse.identity hm f hs z
    rw [Fintype.sum_sigma] at hi
    rw [id_eq, ← inv_smul_smul₀ hp.ne' (decoupled f z), ← hi, smul_sum]
    refine sum_congr rfl fun s _ => ?_
    change (m.factorial : ℝ)⁻¹ • (∑ a : I → ↥s,
      ((-1 : ℝ)^sᶜ.card * ((s.card : ℝ)^m * (Fintype.card (I → ↥s) : ℝ)⁻¹)) •
        coupled f (T s a z)) = _
    rw [← smul_sum, smul_smul]
    unfold w FiniteOrder.average
    rw [smul_smul]
    congr 1
    ring

namespace Maxima
variable {K : Type*} [Countable K] (H : K → (Fin m ↪ I) → (Fin m → Ω) → E)
    (hH : ∀ k i, Measurable (H k i))

omit [Countable K] in
include hH in
private lemma finite_tail (ho : 0 < m) (s : Finset K) (t : ℝ) (ht : 0 < t) :
    (Measure.pi P) {x | t < ‖fun k : ↥s => coupled (H k) x‖} ≤ ENNReal.ofReal (tailConstant m) *
      (Measure.pi (fun a => Measure.pi fun _ : Fin m => P a))
        {y | t < tailConstant m * ‖fun k : ↥s => decoupled (H k) y‖} := by
  simpa only [coupled_bundle, decoupled_bundle] using
    tailDecoupling P (bundle H s) (bundle_measurable H hH s) ho ht

omit [Countable K] in
include hH in
private lemma finite_tail_reverse (ho : 0 < m) (hs : ∀ k, SimultaneousSymmetry (H k))
    (s : Finset K) (t : ℝ) (ht : 0 < t) :
    (Measure.pi (fun a => Measure.pi fun _ : Fin m => P a))
      {y | t < ‖fun k : ↥s => decoupled (H k) y‖} ≤ ENNReal.ofReal (tailConstant m) *
      (Measure.pi P) {x | t < tailConstant m * ‖fun k : ↥s => coupled (H k) x‖} := by
  have hsym : SimultaneousSymmetry (bundle H s) :=
    fun i x p => funext fun k => hs k i x p
  simpa only [coupled_bundle, decoupled_bundle] using
    tailDecoupling_reverse P (bundle H s) (bundle_measurable H hH s) ho hsym ht

include hH in
theorem forward_tail (ho : 0 < m) {t : ℝ} (ht : 0 < t) :
    (Measure.pi P) {x | ∃ k, t < ‖coupled (H k) x‖} ≤ ENNReal.ofReal (tailConstant m) *
      (Measure.pi (fun a => Measure.pi fun _ : Fin m => P a))
        {y | ∃ k, t < tailConstant m * ‖decoupled (H k) y‖} :=
  tails (U := fun k => coupled (H k)) (D := fun k => decoupled (H k))
    ht (tailConstant_pos ho) (fun s => finite_tail P H hH ho s t ht)

include hH in
theorem reverse_tail (ho : 0 < m) (hs : ∀ k, SimultaneousSymmetry (H k))
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi (fun a => Measure.pi fun _ : Fin m => P a))
      {y | ∃ k, t < ‖decoupled (H k) y‖} ≤ ENNReal.ofReal (tailConstant m) *
      (Measure.pi P) {x | ∃ k, t < tailConstant m * ‖coupled (H k) x‖} :=
  tails (U := fun k => decoupled (H k)) (D := fun k => coupled (H k))
    ht (tailConstant_pos ho) (fun s => finite_tail_reverse P H hH ho hs s t ht)

omit [Countable K] [NormedSpace ℝ E] in
include hH in
private lemma muK (k : K) : Measurable (coupled (H k)) := by
  unfold coupled orderedSum
  exact Finset.measurable_fun_sum _ fun i _ => (hH k i).comp
    (Measurable.of_eval fun j => measurable_pi_apply (i j))

omit [Countable K] [NormedSpace ℝ E] in
include hH in
private lemma mdK (k : K) : Measurable (decoupled (H k)) := by
  unfold decoupled orderedSum
  exact Finset.measurable_fun_sum _ fun i _ => (hH k i).comp
    (Measurable.of_eval fun j => (measurable_pi_apply j).comp (measurable_pi_apply (i j)))

include hH in
theorem forward_moment (ho : 0 < m) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ⨆ k, ENNReal.ofReal (‖coupled (H k) x‖ ^ p) ∂Measure.pi P) ≤
      ENNReal.ofReal (tailConstant m) *
        ∫⁻ y, ⨆ k, ENNReal.ofReal ((tailConstant m * ‖decoupled (H k) y‖)^p)
          ∂Measure.pi (fun a => Measure.pi fun _ : Fin m => P a) :=
  moments (U := fun k => coupled (H k)) (D := fun k => decoupled (H k))
    (muK H hH) (mdK H hH) ENNReal.ofReal_ne_top (tailConstant_pos ho) hp
    (finite_tail P H hH ho)

include hH in
theorem reverse_moment (ho : 0 < m) (hs : ∀ k, SimultaneousSymmetry (H k))
    {p : ℝ} (hp : 0 < p) :
    (∫⁻ y, ⨆ k, ENNReal.ofReal (‖decoupled (H k) y‖ ^ p)
      ∂Measure.pi (fun a => Measure.pi fun _ : Fin m => P a)) ≤
      ENNReal.ofReal (tailConstant m) *
        ∫⁻ x, ⨆ k, ENNReal.ofReal ((tailConstant m * ‖coupled (H k) x‖)^p) ∂Measure.pi P :=
  moments (U := fun k => decoupled (H k)) (D := fun k => coupled (H k))
    (mdK H hH) (muK H hH) ENNReal.ofReal_ne_top (tailConstant_pos ho) hp
    (finite_tail_reverse P H hH ho hs)

end Maxima

end SomeBounds.Decoupling

@[expose] public noncomputable section
namespace SomeBounds.Decoupling
open scoped Classical
variable {I Ω E : Type*} [Fintype I] {m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
namespace Randomization

/-!
## Sign randomization for canonical kernels

The completely degenerate case of Giné, Theorem 2.6, with fixed signs
where the bound permits. For each pattern of signs on the slots, keep the entries with those
signs and resample the rest. Conditional expectation kills any tuple
with a resampled entry. Each tuple survives for exactly one pattern.
-/

def factor (a : Fin m → Bool) : ℝ := ∏ j, if a j then (1 : ℝ) else -1

def pattern (e : I → Fin m → Bool) (i : Fin m ↪ I) (j : Fin m) := e (i j) j

def signed (e : I → Fin m → Bool) (f : (Fin m ↪ I) → (Fin m → Ω) → E)
    (i : Fin m ↪ I) (x : Fin m → Ω) := factor (pattern e i) • f i x

lemma abs_factor (a : Fin m → Bool) : |factor a| = 1 := by
  have h (b : Bool) : |if b then (1 : ℝ) else -1| = 1 := by cases b <;> simp
  simp [factor, Finset.abs_prod, h]

omit [Fintype I] [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
lemma signed_twice (e : I → Fin m → Bool) (f : (Fin m ↪ I) → (Fin m → Ω) → E) :
    signed e (signed e f) = f := by
  funext i x
  have hh : factor (pattern e i) * factor (pattern e i) = 1 := by
    rw [← sq, ← sq_abs, abs_factor, one_pow]
  rw [signed, signed, smul_smul, hh, one_smul]

private abbrev ArrayOf (I Ω : Type*) (m : ℕ) := I → Fin m → Ω

private def fill (e : I → Fin m → Bool) (a : Fin m → Bool)
    (z : ArrayOf I Ω m × ArrayOf I Ω m) (i : I) :=
  mix (fun j => e i j = a j) (z.1 i) (z.2 i)

variable (P : I → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]

private lemma fill_law (e : I → Fin m → Bool) (a : Fin m → Bool) :
    MeasurePreserving (fill e a) ((rows P m).prod (rows P m)) (rows P m) :=
  (measurePreserving_pi _ _ (fun i => mixLaw (fun _ : Fin m => P i) (fun j => e i j = a j))).comp
    (measurePreserving_arrowProdEquivProdArrow (Fin m → Ω) (Fin m → Ω) I
      (fun i => Measure.pi fun _ : Fin m => P i) (fun i => Measure.pi fun _ : Fin m => P i)).symm

variable {n : ℕ} [CompleteSpace E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma tuple_mean (i : Fin (n+1) ↪ I) {g : (Fin (n+1) → Ω) → E}
    (fi : Integrable g (Measure.pi fun j => P (i j))) (fz : SlotZero (fun j => P (i j)) g)
    (e : I → Fin (n+1) → Bool) (a : Fin (n+1) → Bool) :
    ∀ᵐ x ∂rows P (n+1), (∫ y, g (fun j => fill e a (x,y) (i j) j) ∂rows P (n+1)) =
      if pattern e i = a then g (fun j => x (i j) j) else 0 := by
  let Q := fun j => P (i j)
  let b := fun j => e (i j) j = a j
  by_cases h : pattern e i = a
  · refine Filter.Eventually.of_forall fun x => ?_
    have hb (j) : e (i j) j = a j := congrFun h j
    simp [h, fill, mix, hb]
  simp only [ite_eq_right h]
  obtain ⟨j,hj⟩ : ∃ j, ¬ b j := not_forall.mp (fun h' => h (funext h'))
  have hi : Integrable (fun p : (Fin (n+1) → Ω) × (Fin (n+1) → Ω) =>
      g (mix b p.1 p.2)) ((Measure.pi Q).prod (Measure.pi Q)) :=
    ((mixLaw Q b).integrable_comp fi.1).2 fi
  have hx := diagonalLaw P i
  filter_upwards [hx.quasiMeasurePreserving.ae (mixZero Q fi fz b j hj),
    hx.quasiMeasurePreserving.ae hi.prod_right_ae] with x hz hix
  let u := fun y => g (mix b (fun k => x (i k) k) y)
  have ig : Integrable u (Measure.pi Q) := hix
  have he := integral_map (μ := rows P (n+1)) hx.measurable.aemeasurable
    (f := u) (by rw [hx.map_eq]; exact ig.1)
  rw [hx.map_eq] at he
  exact he.symm.trans hz
private def alternate (e : I → Fin (n+1) → Bool) (f : (Fin (n+1) ↪ I) → (Fin (n+1) → Ω) → E)
    (z : (ArrayOf I Ω (n+1)) × (I → Fin (n+1) → Ω)) :=
  ∑ c : Fin (n+1) → Bool, factor c • decoupled f (fill e c z)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma conditional (e : I → Fin (n+1) → Bool)
    (f : (Fin (n+1) ↪ I) → (Fin (n+1) → Ω) → E)
    (fi : ∀ i, Integrable (f i) (Measure.pi fun j => P (i j)))
    (fz : ∀ i, SlotZero (fun j => P (i j)) (f i)) :
    ∀ᵐ x ∂rows P (n+1), Integrable (fun y => alternate e f (x,y)) (rows P (n+1)) ∧
      (∫ y, alternate e f (x,y) ∂rows P (n+1)) = decoupled (signed e f) x := by
  let R := rows P (n+1)
  let H := fun (c : Fin (n+1) → Bool) (i : Fin (n+1) ↪ I)
      (z : (ArrayOf I Ω (n+1)) × (I → Fin (n+1) → Ω)) => f i (fun j => fill e c z (i j) j)
  have hi : ∀ᵐ x ∂rows P (n+1), ∀ c i, Integrable (fun y => H c i (x,y)) R := by
    refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun i => ?_
    have hci : Integrable (H c i) ((rows P (n+1)).prod R) :=
      (((diagonalLaw P i).comp (fill_law P e c)).integrable_comp (fi i).1).2 (fi i)
    exact hci.prod_right_ae
  have he : ∀ᵐ x ∂rows P (n+1), ∀ c i, (∫ y, H c i (x,y) ∂R) =
      if pattern e i = c then f i (fun j => x (i j) j) else 0 :=
    ae_all_iff.mpr fun c => ae_all_iff.mpr fun i => tuple_mean P i (fi i) (fz i) e c
  filter_upwards [hi, he] with x hx ex
  have hd (c) : Integrable (fun y => decoupled f (fill e c (x,y))) R :=
    integrable_finsetSum univ (fun i _ => hx c i)
  have hg (c) : Integrable (fun y => factor c • decoupled f (fill e c (x,y))) R :=
    (hd c).smul _
  refine ⟨integrable_finsetSum univ (fun c _ => hg c), ?_⟩
  unfold alternate
  rw [integral_finsetSum univ (fun c _ => hg c)]
  simp_rw [integral_smul]
  have hd' (c) : (∫ y, decoupled f (fill e c (x,y)) ∂R) =
      ∑ i : Fin (n+1) ↪ I, if pattern e i = c then f i (fun j => x (i j) j) else 0 := by
    exact (integral_finsetSum univ (fun i _ => hx c i)).trans
      (sum_congr rfl fun i _ => ex c i)
  change (∑ c, factor c • ∫ y, decoupled f (fill e c (x,y)) ∂R) = _
  simp_rw [hd', smul_sum]
  rw [sum_comm]
  unfold decoupled orderedSum
  refine sum_congr rfl fun i _ => ?_
  simp [signed]

variable {Φ : ℝ → ℝ} (hp : ∀ x, 0 ≤ x → 0 ≤ Φ x) (hm : MonotoneOn Φ (Set.Ici 0))
    (hc : ConvexOn ℝ (Set.Ici 0) Φ)

include hp hm hc in
/-- Arbitrary fixed signs on the entries of a fully decoupled canonical
sum cost at most two per slot, even for nonidentical observation laws. -/
theorem decoupled_bound (e : I → Fin (n+1) → Bool)
    (f : (Fin (n+1) ↪ I) → (Fin (n+1) → Ω) → E)
    (fm : ∀ i, Measurable (f i))
    (fi : ∀ i, Integrable (f i) (Measure.pi fun j => P (i j)))
    (fz : ∀ i, SlotZero (fun j => P (i j)) (f i)) :
    (∫⁻ x, ENNReal.ofReal (Φ ‖decoupled (signed e f) x‖) ∂Measure.pi (fun a => Measure.pi fun _ : Fin (n+1) => P a)) ≤
      ∫⁻ y, ENNReal.ofReal (Φ (2^(n+1) * ‖decoupled f y‖))
        ∂Measure.pi (fun a => Measure.pi fun _ : Fin (n+1) => P a) := by
  have hd : Measurable (decoupled f) := by
    unfold decoupled orderedSum
    exact Finset.measurable_fun_sum _ fun i _ => (fm i).comp
      (Measurable.of_eval fun j => (measurable_pi_apply j).comp (measurable_pi_apply (i j)))
  have hg : Measurable (alternate e f) := by
    unfold alternate
    exact Finset.measurable_fun_sum _ fun c _ =>
      measurable_const.smul (hd.comp (fill_law P e c).measurable)
  let μ := (rows P (n+1)).prod (rows P (n+1))
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (Φ ‖alternate e f z‖) ∂μ := by
      rw [lintegral_prod _ (mf hm hg.norm (fun _ => norm_nonneg _)).aemeasurable]
      refine lintegral_mono_ae ?_
      filter_upwards [conditional P e f fi fz] with x hx
      rw [← hx.2]
      exact meanBound hp hm hc (hg.comp measurable_prodMk_left) hx.1
    _ ≤ _ := by
      refine comparison hg hd hp hm hc (by positivity) (MeasurePreserving.id μ)
        (fill_law P e) factor ?_ (fun _ => rfl)
      simp [abs_factor]

/-- Centered in every slot, including for observation laws that depend on the label. -/
structure Canonical (f : (Fin (n+1) ↪ I) → (Fin (n+1) → Ω) → E) : Prop where
  measurable : ∀ i, Measurable (f i)
  integrable : ∀ i, Integrable (f i) (Measure.pi fun j => P (i j))
  centered : ∀ i, SlotZero (fun j => P (i j)) (f i)

variable {P} {f : (Fin (n+1) ↪ I) → (Fin (n+1) → Ω) → E}

omit [Fintype I] [MeasurableSpace Ω] [MeasurableSpace E] [SecondCountableTopology E]
  [BorelSpace E] [CompleteSpace E] in
lemma shared_symmetric (e : I → Bool) (hs : SimultaneousSymmetry f) :
    SimultaneousSymmetry (signed (fun i _ => e i) f) := by
  intro i x p
  have he : factor (pattern (fun i _ => e i) (p.toEmbedding.trans i)) =
      factor (pattern (fun i _ => e i) i) :=
    Equiv.prod_comp p (fun j => if e (i j) then (1 : ℝ) else -1)
  rw [signed, signed, he, hs i x p]

omit [Fintype I] [SecondCountableTopology E] [∀ i, IsProbabilityMeasure (P i)] [CompleteSpace E] in
lemma Canonical.signs (h : Canonical P f) (e : I → Fin (n+1) → Bool) :
    Canonical P (signed e f) := by
  refine ⟨fun i => (h.measurable i).const_smul _, fun i => (h.integrable i).smul _, ?_⟩
  intro i j
  filter_upwards [h.centered i j] with y hy
  simp only [signed, integral_smul, hy, smul_zero]

variable {p : ℝ}

def moment {X : Type*} [MeasurableSpace X] (p : ℝ) (μ : Measure X) (g : X → E) :=
  ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ p) ∂μ

def cost (p C : ℝ) := ENNReal.ofReal (C^p)

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
private lemma scale_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → E} (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C) :
    (∫⁻ x, ENNReal.ofReal ((C * ‖g x‖)^p) ∂μ) = cost p C * moment p μ g := by
  simp_rw [Real.mul_rpow hC (norm_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hC p)]
  exact lintegral_const_mul _ (hg.norm.pow_const p).ennreal_ofReal

private lemma powers (hp : 1 ≤ p) :
    MonotoneOn (fun x : ℝ => x ^ p) (Set.Ici 0) :=
  fun _ hx _ _ hxy => Real.rpow_le_rpow hx hxy (by linarith)

omit [∀ i, IsProbabilityMeasure (P i)] [CompleteSpace E] in
private lemma measurable_D (h : Canonical P f) : Measurable (decoupled f) := by
  unfold decoupled orderedSum
  exact Finset.measurable_fun_sum _ fun i _ => (h.measurable i).comp
    (Measurable.of_eval fun j => (measurable_pi_apply j).comp (measurable_pi_apply (i j)))

omit [∀ i, IsProbabilityMeasure (P i)] [CompleteSpace E] in
private lemma measurable_U (h : Canonical P f) : Measurable (coupled f) := by
  unfold coupled orderedSum
  exact Finset.measurable_fun_sum _ fun i _ => (h.measurable i).comp
    (Measurable.of_eval fun j => measurable_pi_apply (i j))

abbrev copies (P : I → Measure Ω) (m : ℕ) :=
  Measure.pi fun i => Measure.pi fun _ : Fin m => P i

theorem moment_D (h : Canonical P f) (hp : 1 ≤ p) (e : I → Fin (n+1) → Bool) :
    moment p (copies P (n+1)) (decoupled (signed e f)) ≤
      cost p (2^(n+1)) * moment p (copies P (n+1)) (decoupled f) := by
  rw [← scale_moment (measurable_D h) (by positivity)]
  exact decoupled_bound P (fun _ hx => Real.rpow_nonneg hx p) (powers hp)
    (convexOn_rpow hp) e f h.measurable h.integrable h.centered

theorem moment_D_reverse (h : Canonical P f) (hp : 1 ≤ p) (e : I → Fin (n+1) → Bool) :
    moment p (copies P (n+1)) (decoupled f) ≤
      cost p (2^(n+1)) * moment p (copies P (n+1)) (decoupled (signed e f)) := by
  simpa only [signed_twice] using moment_D (h.signs e) hp e

theorem forward (h : Canonical P f) (hp : 1 ≤ p) :
    moment p (Measure.pi P) (coupled f) ≤
      cost p (((n+1 : ℕ) : ℝ)^(n+1)) * moment p (copies P (n+1)) (decoupled f) := by
  rw [← scale_moment (measurable_D h) (by positivity)]
  exact convexDecoupling_canonical P (fun _ hx => Real.rpow_nonneg hx p) (powers hp)
    (convexOn_rpow hp) f h.measurable h.integrable h.centered

omit [CompleteSpace E] in
theorem backward (h : Canonical P f) (hs : SimultaneousSymmetry f) (hp : 1 ≤ p) :
    moment p (copies P (n+1)) (decoupled f) ≤
      cost p (reverseConstant (n+1)) * moment p (Measure.pi P) (coupled f) := by
  rw [← scale_moment (measurable_U h) (reverseConstant_pos (Nat.succ_pos _)).le]
  exact convexDecoupling_reverse P f h.measurable hs (fun _ hx => Real.rpow_nonneg hx p)
    (powers hp) (convexOn_rpow hp) (Nat.succ_pos _)

def coupledCost (p : ℝ) (m : ℕ) :=
  cost p ((m : ℝ)^m) * cost p (2^m) * cost p (reverseConstant m)

/-- Fixed signs may depend on both the label and the slot in the upper bound. -/
theorem moment_U (h : Canonical P f) (hs : SimultaneousSymmetry f)
    (hp : 1 ≤ p) (e : I → Fin (n+1) → Bool) :
    moment p (Measure.pi P) (coupled (signed e f)) ≤
      coupledCost p (n+1) * moment p (Measure.pi P) (coupled f) := by
  simp only [coupledCost, mul_assoc]
  exact (forward (h.signs e) hp).trans (mul_le_mul_right
    ((moment_D h hp e).trans (mul_le_mul_right (backward h hs hp) _)) _)

/-- Reusing each observation's sign in every slot preserves the symmetry.
Applying the comparison twice inverts the signs. -/
theorem moment_U_reverse (h : Canonical P f) (hs : SimultaneousSymmetry f)
    (hp : 1 ≤ p) (e : I → Bool) :
    moment p (Measure.pi P) (coupled f) ≤
      coupledCost p (n+1) * moment p (Measure.pi P) (coupled (signed (fun i _ => e i) f)) := by
  simpa only [signed_twice] using
    moment_U (h.signs (fun i _ => e i)) (shared_symmetric e hs) hp (fun i _ => e i)

def signCost (p : ℝ) (m : ℕ) := cost p ((2 * (m : ℝ) - 1)^m)

variable (Q : I → Measure Bool) [∀ i, IsProbabilityMeasure (Q i)]

-- Freeze the observations and decouple only the signs.
omit [MeasurableSpace Ω] [CompleteSpace E] in
private lemma split_signs (hp : 1 ≤ p) (x : I → Ω) :
    (∫⁻ e, ENNReal.ofReal (‖coupled (signed (fun i _ => e i) f) x‖^p) ∂Measure.pi Q) ≤
    signCost p (n+1) * ∫⁻ e, ENNReal.ofReal (‖coupled (signed e f) x‖^p) ∂copies Q (n+1) := by
  let g : (Fin (n+1) ↪ I) → (Fin (n+1) → Bool) → E :=
    fun i a => factor a • f i (x ∘ i)
  have hg (i) : Measurable (g i) := measurable_of_countable _
  have hd : Measurable (decoupled g) := measurable_of_countable _
  have he : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hq : 0 ≤ (2 * ((n+1 : ℕ) : ℝ) - 1)^(n+1) := pow_nonneg (by linarith) _
  change moment p _ (coupled g) ≤ cost p _ * moment p _ (decoupled g)
  rw [← scale_moment hd hq]
  exact convexDecoupling Q g hg (fun _ hx => Real.rpow_nonneg hx p) (powers hp)
    (convexOn_rpow hp) (Nat.succ_pos _)

omit [CompleteSpace E] in
private lemma swap_signs {R : Type*} [Countable R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] (e : R → I → Fin (n+1) → Bool)
    (h : Canonical P f) (p : ℝ) :
    (∫⁻ r, moment p (Measure.pi P) (coupled (signed (e r) f)) ∂ρ) =
      ∫⁻ x, ∫⁻ r, ENNReal.ofReal (‖coupled (signed (e r) f) x‖^p) ∂ρ ∂Measure.pi P := by
  exact lintegral_lintegral_swap
    (measurable_from_prod_countable_right fun r =>
      ((measurable_U (h.signs (e r))).norm.pow_const p).ennreal_ofReal).aemeasurable

lemma cost_ne_top (p C : ℝ) : cost p C ≠ ∞ := ENNReal.ofReal_ne_top

lemma coupledCost_ne_top (p : ℝ) (m : ℕ) : coupledCost p m ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (cost_ne_top _ _) (cost_ne_top _ _)) (cost_ne_top _ _)

/-- Average independently in each slot, with any law of signs per label. -/
theorem independent_reverse (h : Canonical P f) (hs : SimultaneousSymmetry f) (hp : 1 ≤ p) :
    moment p (Measure.pi P) (coupled f) ≤
      (coupledCost p (n+1) * signCost p (n+1)) *
        ∫⁻ e, moment p (Measure.pi P) (coupled (signed e f)) ∂copies Q (n+1) := by
  let C := coupledCost p (n+1)
  let F (e : I → Bool) := moment p (Measure.pi P) (coupled (signed (fun i _ => e i) f))
  calc
    _ = ∫⁻ _ : I → Bool, moment p (Measure.pi P) (coupled f) ∂Measure.pi Q := by simp
    _ ≤ ∫⁻ e, C * F e ∂Measure.pi Q := lintegral_mono fun e => moment_U_reverse h hs hp e
    _ = C * ∫⁻ e, F e ∂Measure.pi Q := lintegral_const_mul' _ _ (coupledCost_ne_top _ _)
    _ ≤ _ := by
      unfold F
      rw [swap_signs (Measure.pi Q) (fun e i _ => e i) h p,
        swap_signs (copies Q (n+1)) (fun e => e) h p, mul_assoc,
        ← lintegral_const_mul' _ _ (show signCost p (n+1) ≠ ∞ from cost_ne_top _ _)]
      exact mul_le_mul_right (lintegral_mono (fun x => split_signs (f := f) Q hp x)) _

theorem independent (h : Canonical P f) (hs : SimultaneousSymmetry f) (hp : 1 ≤ p) :
    (∫⁻ e, moment p (Measure.pi P) (coupled (signed e f)) ∂copies Q (n+1)) ≤
      coupledCost p (n+1) * moment p (Measure.pi P) (coupled f) := by
  refine (lintegral_mono (fun e => moment_U h hs hp e)).trans ?_
  simp

variable {K : Type*}
    {H : K → (Fin (n+1) ↪ I) → (Fin (n+1) → Ω) → E}

omit [Fintype I] [SecondCountableTopology E] [BorelSpace E] [∀ i, IsProbabilityMeasure (P i)] in
private lemma bundle_canonical (h : ∀ k, Canonical P (H k)) (s : Finset K) :
    Canonical P (Maxima.bundle H s) := by
  refine ⟨fun i => Measurable.of_eval fun k => (h k).measurable i,
    fun i => integrable_pi_iff.mpr fun k => (h k).integrable i, ?_⟩
  intro i j
  have he := ae_all_iff.mpr (fun k : ↥s => (h k).centered i j)
  filter_upwards [he] with y hy
  let G := fun t => Maxima.bundle H s i (j.insertNth t y)
  by_cases hi : Integrable G (P (i j))
  · funext k
    exact (eval_integral (integrable_pi_iff.mp hi) k).trans (hy k)
  · exact integral_undef hi

omit [Fintype I] [SecondCountableTopology E] [BorelSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace E] [CompleteSpace E] in
private lemma bundle_symm (hs : ∀ k, SimultaneousSymmetry (H k)) (s : Finset K) :
    SimultaneousSymmetry (Maxima.bundle H s) :=
  fun i x p => funext fun k => hs k i x p

variable [Countable K]

def process {X : Type*} [MeasurableSpace X] (p : ℝ) (μ : Measure X) (g : K → X → E) :=
  ∫⁻ x, ⨆ k, ENNReal.ofReal (‖g k x‖ ^ p) ∂μ

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
private lemma lift {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {A : ℝ≥0∞} {U : K → X → E} {V : K → Y → E}
    (hp : 1 ≤ p) (hm : ∀ k, Measurable (U k))
    (hb : ∀ s : Finset K,
      moment p μ (fun x k => U (k : ↥s) x) ≤ A * moment p ν (fun y k => V (k : ↥s) y)) :
    process p μ U ≤ A * process p ν V := by
  let L := fun x : ℝ => ENNReal.ofReal (x^p)
  have hL : MonotoneOn L (Set.Ici 0) := fun _ hx _ hy hxy =>
    ENNReal.ofReal_le_ofReal (powers hp hx hy hxy)
  exact Maxima.viaNorm (U := U) (D := V) L L hL hL
    (fun k => ((hm k).norm.pow_const p).ennreal_ofReal) (fun s _ => hb s)

omit [Fintype I] [Countable K] [SecondCountableTopology E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace E] [CompleteSpace E] in
private lemma bundle_signed (s : Finset K) (e : I → Fin (n+1) → Bool) :
    signed e (Maxima.bundle H s) = Maxima.bundle (fun k => signed e (H k)) s := rfl

/-- Countable classes, with the same constant as for one kernel. -/
theorem process_D (h : ∀ k, Canonical P (H k)) (hp : 1 ≤ p) (e : I → Fin (n+1) → Bool) :
    process p (copies P (n+1)) (fun k => decoupled (signed e (H k))) ≤
      cost p (2^(n+1)) * process p (copies P (n+1)) (fun k => decoupled (H k)) := by
  refine lift hp (fun k => measurable_D ((h k).signs e)) (fun s => ?_)
  simpa only [moment, bundle_signed, Maxima.decoupled_bundle] using
    moment_D (bundle_canonical h s) hp e

theorem process_D_reverse (h : ∀ k, Canonical P (H k)) (hp : 1 ≤ p)
    (e : I → Fin (n+1) → Bool) :
    process p (copies P (n+1)) (fun k => decoupled (H k)) ≤
      cost p (2^(n+1)) * process p (copies P (n+1)) (fun k => decoupled (signed e (H k))) := by
  simpa only [signed_twice] using process_D (fun k => (h k).signs e) hp e

theorem process_U (h : ∀ k, Canonical P (H k)) (hs : ∀ k, SimultaneousSymmetry (H k))
    (hp : 1 ≤ p) (e : I → Fin (n+1) → Bool) :
    process p (Measure.pi P) (fun k => coupled (signed e (H k))) ≤
      coupledCost p (n+1) * process p (Measure.pi P) (fun k => coupled (H k)) := by
  refine lift hp (fun k => measurable_U ((h k).signs e)) (fun s => ?_)
  simpa only [moment, bundle_signed, Maxima.coupled_bundle] using
    moment_U (bundle_canonical h s) (bundle_symm hs s) hp e

theorem process_U_reverse (h : ∀ k, Canonical P (H k)) (hs : ∀ k, SimultaneousSymmetry (H k))
    (hp : 1 ≤ p) (e : I → Bool) :
    process p (Measure.pi P) (fun k => coupled (H k)) ≤
      coupledCost p (n+1) * process p (Measure.pi P) (fun k => coupled (signed (fun i _ => e i) (H k))) := by
  simpa only [signed_twice] using process_U (fun k => (h k).signs (fun i _ => e i))
    (fun k => shared_symmetric e (hs k)) hp (fun i _ => e i)

omit [CompleteSpace E] [∀ i, IsProbabilityMeasure (P i)] in
private lemma measurable_independent (h : Canonical P f) :
    Measurable (fun z : (I → Fin (n+1) → Bool) × (I → Ω) => coupled (signed z.1 f) z.2) :=
  measurable_from_prod_countable_right fun e => measurable_U (h.signs e)

omit [CompleteSpace E] [∀ i, IsProbabilityMeasure (Q i)] in
private lemma integrate_signs (h : Canonical P f) (p : ℝ) :
    moment p ((copies Q (n+1)).prod (Measure.pi P)) (fun z => coupled (signed z.1 f) z.2) =
      ∫⁻ e, moment p (Measure.pi P) (coupled (signed e f)) ∂copies Q (n+1) :=
  lintegral_prod _ (((measurable_independent h).norm.pow_const p).ennreal_ofReal).aemeasurable

theorem process_independent_reverse (h : ∀ k, Canonical P (H k))
    (hs : ∀ k, SimultaneousSymmetry (H k)) (hp : 1 ≤ p) :
    process p (Measure.pi P) (fun k => coupled (H k)) ≤
      (coupledCost p (n+1) * signCost p (n+1)) * process p ((copies Q (n+1)).prod (Measure.pi P))
        (fun k z => coupled (signed z.1 (H k)) z.2) := by
  refine lift hp (fun k => measurable_U (h k)) (fun s => ?_)
  have hb := independent_reverse Q (bundle_canonical h s) (bundle_symm hs s) hp
  rw [← integrate_signs Q (bundle_canonical h s)] at hb
  simpa only [moment, bundle_signed, Maxima.coupled_bundle] using hb

theorem process_independent (h : ∀ k, Canonical P (H k))
    (hs : ∀ k, SimultaneousSymmetry (H k)) (hp : 1 ≤ p) :
    process p ((copies Q (n+1)).prod (Measure.pi P))
        (fun k z => coupled (signed z.1 (H k)) z.2) ≤
      coupledCost p (n+1) * process p (Measure.pi P) (fun k => coupled (H k)) := by
  refine lift hp (fun k => measurable_independent (h k)) (fun s => ?_)
  have hb := independent Q (bundle_canonical h s) (bundle_symm hs s) hp
  rw [← integrate_signs Q (bundle_canonical h s)] at hb
  simpa only [moment, bundle_signed, Maxima.coupled_bundle] using hb

/-- Compare the signed sum on independent copies directly to the original process. -/
theorem copies_to_original (h : ∀ k, Canonical P (H k))
    (hs : ∀ k, SimultaneousSymmetry (H k)) (hp : 1 ≤ p) (e : I → Fin (n+1) → Bool) :
    process p (copies P (n+1)) (fun k => decoupled (signed e (H k))) ≤
      (cost p (2^(n+1)) * cost p (reverseConstant (n+1))) *
        process p (Measure.pi P) (fun k => coupled (H k)) := by
  rw [mul_assoc]
  refine (process_D h hp e).trans <| mul_le_mul_right ?_ _
  refine lift hp (fun k => measurable_D (h k)) (fun s => ?_)
  simpa only [moment, Maxima.decoupled_bundle, Maxima.coupled_bundle] using
    backward (bundle_canonical h s) (bundle_symm hs s) hp

theorem original_to_copies (h : ∀ k, Canonical P (H k))
    (hp : 1 ≤ p) (e : I → Fin (n+1) → Bool) :
    process p (Measure.pi P) (fun k => coupled (H k)) ≤
      (cost p (((n+1 : ℕ) : ℝ)^(n+1)) * cost p (2^(n+1))) *
        process p (copies P (n+1)) (fun k => decoupled (signed e (H k))) := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (process_D_reverse h hp e) _)
  refine lift hp (fun k => measurable_U (h k)) (fun s => ?_)
  simpa only [moment, Maxima.decoupled_bundle, Maxima.coupled_bundle] using
    forward (bundle_canonical h s) hp

end Randomization
end SomeBounds.Decoupling
