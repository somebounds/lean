import Mathlib
import SomeBounds.Concentration.PositiveReplacement

/-!
# Independent processes

The signed positive-square variance estimate in this
module implies the unsigned square bound by termwise comparison.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace SomeBounds.IndependentProcesses

/-- The Rademacher sign `ς = ±1` encoded by a Boolean. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

lemma sgn_not (b : Bool) : sgn (!b) = - sgn b := by cases b <;> simp [sgn]

/-- The empirical average `Pₙ f = n⁻¹ ∑ᵢ f i`. -/
noncomputable def Pn {n : ℕ} (f : Fin n → ℝ) : ℝ := (∑ i, f i) / n

/-- Swap the two coordinates of a paired observation when the Boolean is `true`. -/
def swapRec {α : Type*} (b : Bool) (q : α × α) : α × α := if b then q.swap else q

variable {R : Type*} [MeasurableSpace R] {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

lemma integrable_iSup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ι → Ω → ℝ}
    (hf : ∀ j, Integrable (f j) μ) : Integrable (fun x => ⨆ j, f j x) μ := by
  apply (integrable_finsetSum Finset.univ (fun i _ => (hf i).norm)).mono'
  · exact (AEMeasurable.iSup (fun i => (hf i).aemeasurable)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => f j x)
    rw [← hj]
    exact Finset.single_le_sum (fun i _ => norm_nonneg (f i x)) (Finset.mem_univ j)

omit [Nonempty ι] in
lemma measurable_supPn {Ω : Type*} [MeasurableSpace Ω] {F : ι → Fin n → Ω → ℝ}
    (hF : ∀ h i, Measurable (F h i)) : Measurable fun x => ⨆ h, Pn fun i => F h i x :=
  Measurable.iSup fun h => (Finset.measurable_sum _ fun i _ => hF h i).div_const _

lemma Pn_add (f g : Fin n → ℝ) : (Pn fun i => f i + g i) = Pn f + Pn g := by
  unfold Pn; rw [Finset.sum_add_distrib, add_div]

/-- **Step (1).** Ghost-sample symmetrization with a convex nondecreasing test, finite index set.
For independent units `U_i ∼ P i` and any integrable `Ψ_{h,i}`,
`E φ{max_h (Pₙ − P)Ψ_h(U)} ≤ E_ς E φ{2 max_h Pₙ ςΨ_h(U)}`. -/
theorem ghost_convex (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (Ψ : ι → Fin n → R → ℝ) (hm : ∀ h i, Measurable (Ψ h i))
    (hi : ∀ h i, Integrable (Ψ h i) (P i))
    (φ : ℝ → ℝ) (hφc : ConvexOn ℝ Set.univ φ) (hφm : Monotone φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫⁻ x, ENNReal.ofReal (φ (⨆ h, Pn fun i => Ψ h i (x i) - ∫ z, Ψ h i z ∂P i))
        ∂Measure.pi P ≤
      (∑ b : Fin n → Bool, ∫⁻ x, ENNReal.ofReal
        (φ (2 * ⨆ h, Pn fun i => sgn (b i) * Ψ h i (x i))) ∂Measure.pi P) / 2 ^ n := by
  classical
  set μ := Measure.pi P with hμ
  have hφcont : Continuous φ := continuousOn_univ.mp (hφc.continuousOn isOpen_univ)
  have hφmeas : Measurable φ := hφcont.measurable
  have hxm (h : ι) (i : Fin n) : Measurable fun x : Fin n → R => Ψ h i (x i) :=
    (hm h i).comp (measurable_pi_apply i)
  have hxi (h : ι) (i : Fin n) : Integrable (fun x : Fin n → R => Ψ h i (x i)) μ :=
    (measurePreserving_eval P i).integrable_comp_of_integrable (hi h i)
  have hev (h : ι) (i : Fin n) : ∫ y, Ψ h i (y i) ∂μ = ∫ z, Ψ h i z ∂P i := by
    rw [← (measurePreserving_eval P i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable (hm h i).aestronglyMeasurable]
  -- the ghost-sample difference process
  let G : (Fin n → R) → (Fin n → R) → ℝ := fun x y => ⨆ h, Pn fun i => Ψ h i (x i) - Ψ h i (y i)
  have hGm : Measurable fun p : (Fin n → R) × (Fin n → R) => G p.1 p.2 :=
    measurable_supPn fun h i => ((hxm h i).comp measurable_fst).sub ((hxm h i).comp measurable_snd)
  -- (a) Jensen over the ghost copy, pointwise in the sample
  have step1 (x : Fin n → R) :
      ENNReal.ofReal (φ (⨆ h, Pn fun i => Ψ h i (x i) - ∫ z, Ψ h i z ∂P i)) ≤
        ∫⁻ y, ENNReal.ofReal (φ (G x y)) ∂μ := by
    have hGxm : Measurable (G x) :=
      measurable_supPn fun h i => measurable_const.sub (hxm h i)
    have hD (h : ι) : Integrable (fun y => Pn fun i => Ψ h i (x i) - Ψ h i (y i)) μ :=
      (integrable_finsetSum _ fun i _ => (integrable_const _).sub (hxi h i)).div_const _
    have hGi : Integrable (G x) μ := integrable_iSup hD
    have hmean (h : ι) : (Pn fun i => Ψ h i (x i) - ∫ z, Ψ h i z ∂P i) =
        ∫ y, (Pn fun i => Ψ h i (x i) - Ψ h i (y i)) ∂μ := by
      simp only [Pn]
      rw [integral_div, integral_finsetSum (f := fun i (y : Fin n → R) => Ψ h i (x i) - Ψ h i (y i))
        Finset.univ fun i _ => (integrable_const (Ψ h i (x i))).sub (hxi h i)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sub (integrable_const _) (hxi h i), hev h i]
      simp
    have hsup : (⨆ h, Pn fun i => Ψ h i (x i) - ∫ z, Ψ h i z ∂P i) ≤ ∫ y, G x y ∂μ := by
      refine ciSup_le fun h => ?_
      rw [hmean h]
      exact integral_mono (hD h) hGi fun y =>
        le_ciSup (f := fun h => Pn fun i => Ψ h i (x i) - Ψ h i (y i)) (Set.finite_range _).bddAbove h
    by_cases hint : Integrable (fun y => φ (G x y)) μ
    · calc ENNReal.ofReal (φ (⨆ h, Pn fun i => Ψ h i (x i) - ∫ z, Ψ h i z ∂P i))
          ≤ ENNReal.ofReal (φ (∫ y, G x y ∂μ)) := ENNReal.ofReal_le_ofReal (hφm hsup)
        _ ≤ ENNReal.ofReal (∫ y, φ (G x y) ∂μ) := ENNReal.ofReal_le_ofReal
            (hφc.map_integral_le hφcont.continuousOn isClosed_univ
              (Eventually.of_forall fun _ => Set.mem_univ _) hGi hint)
        _ = ∫⁻ y, ENNReal.ofReal (φ (G x y)) ∂μ :=
            ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => hφ0 _)
    · have htop : ∫⁻ y, ENNReal.ofReal (φ (G x y)) ∂μ = ⊤ := by
        by_contra hne
        apply hint
        refine ⟨(hφmeas.comp hGxm).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => hφ0 _)]
        exact lt_top_iff_ne_top.mpr hne
      rw [htop]; exact le_top
  -- (b) integrate over the sample: a product integral
  have hHm : Measurable fun p : (Fin n → R) × (Fin n → R) => ENNReal.ofReal (φ (G p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (hφmeas.comp hGm)
  have step2 : ∫⁻ x, ENNReal.ofReal (φ (⨆ h, Pn fun i => Ψ h i (x i) - ∫ z, Ψ h i z ∂P i)) ∂μ ≤
      ∫⁻ p, ENNReal.ofReal (φ (G p.1 p.2)) ∂μ.prod μ := by
    rw [lintegral_prod _ hHm.aemeasurable]
    exact lintegral_mono fun x => step1 x
  -- (c) pass to paired coordinates q_i = (U_i, U_i')
  let ν := Measure.pi fun i => (P i).prod (P i)
  have hp := measurePreserving_arrowProdEquivProdArrow R R (Fin n) P P
  let K : (Fin n → R × R) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (φ (⨆ h, Pn fun i => Ψ h i (q i).1 - Ψ h i (q i).2))
  have step3 : ∫⁻ p, ENNReal.ofReal (φ (G p.1 p.2)) ∂μ.prod μ = ∫⁻ q, K q ∂ν := by
    rw [← hp.lintegral_comp hHm]; rfl
  have hKm : Measurable K :=
    ENNReal.measurable_ofReal.comp (hφmeas.comp (measurable_supPn fun h i =>
      ((hm h i).comp (measurable_fst.comp (measurable_pi_apply i))).sub
        ((hm h i).comp (measurable_snd.comp (measurable_pi_apply i)))))
  -- (d) sign swaps preserve the law of the pairs
  have signed (b : Fin n → Bool) : ∫⁻ q, K q ∂ν = ∫⁻ q, ENNReal.ofReal
      (φ (⨆ h, Pn fun i => sgn (b i) * (Ψ h i (q i).1 - Ψ h i (q i).2))) ∂ν := by
    have hT : MeasurePreserving (fun (q : Fin n → R × R) i => swapRec (b i) (q i)) ν ν := by
      apply measurePreserving_pi
      intro i
      cases b i
      · exact MeasurePreserving.id _
      · exact Measure.measurePreserving_swap
    rw [← hT.lintegral_comp hKm]
    have eqq (q : Fin n → R × R) (h : ι) :
        (Pn fun i => Ψ h i (swapRec (b i) (q i)).1 - Ψ h i (swapRec (b i) (q i)).2) =
          Pn fun i => sgn (b i) * (Ψ h i (q i).1 - Ψ h i (q i).2) := by
      unfold Pn; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hb : b i <;> simp [swapRec, sgn, hb]
    simp only [K, eqq]
  -- (e) φ(a + c) ≤ ½φ(2a) + ½φ(2c), then (−ς, U') has the law of (ς, U)
  let A : (Fin n → Bool) → (Fin n → R) → ℝ≥0∞ := fun b x =>
    ENNReal.ofReal (φ (2 * ⨆ h, Pn fun i => sgn (b i) * Ψ h i (x i)))
  have hAm (b : Fin n → Bool) : Measurable (A b) :=
    ENNReal.measurable_ofReal.comp (hφmeas.comp ((measurable_supPn fun h i =>
      measurable_const.mul (hxm h i)).const_mul 2))
  let nb : (Fin n → Bool) → Fin n → Bool := fun b i => !(b i)
  have point (b : Fin n → Bool) (q : Fin n → R × R) :
      2 * ENNReal.ofReal (φ (⨆ h, Pn fun i => sgn (b i) * (Ψ h i (q i).1 - Ψ h i (q i).2))) ≤
        A b (fun i => (q i).1) + A (nb b) (fun i => (q i).2) := by
    set a := ⨆ h, Pn fun i => sgn (b i) * Ψ h i (q i).1
    set c := ⨆ h, Pn fun i => sgn (nb b i) * Ψ h i (q i).2
    have hs : (⨆ h, Pn fun i => sgn (b i) * (Ψ h i (q i).1 - Ψ h i (q i).2)) ≤ a + c := by
      refine ciSup_le fun h => ?_
      have e : (Pn fun i => sgn (b i) * (Ψ h i (q i).1 - Ψ h i (q i).2)) =
          (Pn fun i => sgn (b i) * Ψ h i (q i).1) + Pn fun i => sgn (nb b i) * Ψ h i (q i).2 := by
        rw [← Pn_add]; congr 1; funext i; simp only [nb, sgn_not]; ring
      rw [e]
      exact add_le_add
        (le_ciSup (f := fun h => Pn fun i => sgn (b i) * Ψ h i (q i).1) (Set.finite_range _).bddAbove h)
        (le_ciSup (f := fun h => Pn fun i => sgn (nb b i) * Ψ h i (q i).2) (Set.finite_range _).bddAbove h)
    have hconv : φ (a + c) ≤ (1 / 2) * φ (2 * a) + (1 / 2) * φ (2 * c) := by
      have := hφc.2 (Set.mem_univ (2 * a)) (Set.mem_univ (2 * c))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      convert this using 2; ring
    have hreal : 2 * φ (⨆ h, Pn fun i => sgn (b i) * (Ψ h i (q i).1 - Ψ h i (q i).2)) ≤
        φ (2 * a) + φ (2 * c) := by
      have := hφm hs; linarith
    calc 2 * ENNReal.ofReal (φ (⨆ h, Pn fun i => sgn (b i) * (Ψ h i (q i).1 - Ψ h i (q i).2)))
        = ENNReal.ofReal (2 * φ (⨆ h, Pn fun i => sgn (b i) * (Ψ h i (q i).1 - Ψ h i (q i).2))) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (φ (2 * a) + φ (2 * c)) := ENNReal.ofReal_le_ofReal hreal
      _ = A b (fun i => (q i).1) + A (nb b) (fun i => (q i).2) :=
          ENNReal.ofReal_add (hφ0 _) (hφ0 _)
  have hfst : MeasurePreserving (fun (q : Fin n → R × R) i => (q i).1) ν μ :=
    measurePreserving_pi _ _ fun i => measurePreserving_fst
  have hsnd : MeasurePreserving (fun (q : Fin n → R × R) i => (q i).2) ν μ :=
    measurePreserving_pi _ _ fun i => measurePreserving_snd
  have each (b : Fin n → Bool) :
      2 * ∫⁻ q, K q ∂ν ≤ (∫⁻ x, A b x ∂μ) + ∫⁻ x, A (nb b) x ∂μ := by
    rw [signed b, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    calc _ ≤ ∫⁻ q, A b (fun i => (q i).1) + A (nb b) (fun i => (q i).2) ∂ν :=
          lintegral_mono fun q => point b q
      _ = (∫⁻ q, A b (fun i => (q i).1) ∂ν) + ∫⁻ q, A (nb b) (fun i => (q i).2) ∂ν :=
          lintegral_add_left ((hAm b).comp hfst.measurable) _
      _ = _ := by rw [hfst.lintegral_comp (hAm b), hsnd.lintegral_comp (hAm (nb b))]
  -- (f) average over the 2ⁿ sign vectors
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨nb, nb, (fun b => by funext i; simp [nb]), (fun b => by funext i; simp [nb])⟩
  have hsum : (2 : ℝ≥0∞) * (2 ^ n * ∫⁻ q, K q ∂ν) ≤ 2 * ∑ b : Fin n → Bool, ∫⁻ x, A b x ∂μ := by
    have hc : (∑ _b : Fin n → Bool, 2 * ∫⁻ q, K q ∂ν) = 2 ^ n * (2 * ∫⁻ q, K q ∂ν) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp
    calc (2 : ℝ≥0∞) * (2 ^ n * ∫⁻ q, K q ∂ν) = ∑ _b : Fin n → Bool, 2 * ∫⁻ q, K q ∂ν := by
          rw [hc]; ring
      _ ≤ ∑ b : Fin n → Bool, ((∫⁻ x, A b x ∂μ) + ∫⁻ x, A (nb b) x ∂μ) :=
          Finset.sum_le_sum fun b _ => each b
      _ = 2 * ∑ b : Fin n → Bool, ∫⁻ x, A b x ∂μ := by
          rw [Finset.sum_add_distrib, show (∑ b, ∫⁻ x, A (nb b) x ∂μ) = ∑ b, ∫⁻ x, A b x ∂μ from
            e.sum_comp (fun b => ∫⁻ x, A b x ∂μ), two_mul]
  have hJ : 2 ^ n * ∫⁻ q, K q ∂ν ≤ ∑ b : Fin n → Bool, ∫⁻ x, A b x ∂μ :=
    (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp hsum
  have hJ' : ∫⁻ q, K q ∂ν ≤ (∑ b : Fin n → Bool, ∫⁻ x, A b x ∂μ) / 2 ^ n := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), mul_comm]
    exact hJ
  calc _ ≤ _ := step2
    _ = _ := step3
    _ ≤ _ := hJ'

/-- **Step (1), centered form**, with `c_S = 1` and
`D° = D`, for a finite index set: for any deterministic centerings `c_{h,i}`,
`E φ{max_h (Pₙ − P)ψ_h(U)} ≤ E_ς E φ{2 max_h Pₙ ς(ψ_h(U) − c_h)}`. -/
theorem ghost_convex_centered (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (ψ : ι → Fin n → R → ℝ) (hm : ∀ h i, Measurable (ψ h i))
    (hi : ∀ h i, Integrable (ψ h i) (P i)) (c : ι → Fin n → ℝ)
    (φ : ℝ → ℝ) (hφc : ConvexOn ℝ Set.univ φ) (hφm : Monotone φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫⁻ x, ENNReal.ofReal (φ (⨆ h, Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i))
        ∂Measure.pi P ≤
      (∑ b : Fin n → Bool, ∫⁻ x, ENNReal.ofReal
        (φ (2 * ⨆ h, Pn fun i => sgn (b i) * (ψ h i (x i) - c h i))) ∂Measure.pi P) / 2 ^ n := by
  have key := ghost_convex P (fun h i z => ψ h i z - c h i)
    (fun h i => (hm h i).sub measurable_const) (fun h i => (hi h i).sub (integrable_const _))
    φ hφc hφm hφ0
  have e (h : ι) (i : Fin n) (x : Fin n → R) :
      (ψ h i (x i) - c h i) - ∫ z, (ψ h i z - c h i) ∂P i = ψ h i (x i) - ∫ z, ψ h i z ∂P i := by
    rw [integral_sub (hi h i) (integrable_const _)]; simp
  simpa only [e] using key

/-! ### Step (4): the absolute-value form -/

lemma sgn_false : sgn false = 1 := rfl
lemma sgn_true : sgn true = -1 := rfl

omit [Nonempty ι] in
lemma Pn_smul (s : ℝ) (f : Fin n → ℝ) : (Pn fun i => s * f i) = s * Pn f := by
  unfold Pn; rw [← Finset.mul_sum, mul_div_assoc]

/-- `max_{(h,s)} s·a_h = max_h |a_h|`. -/
lemma iSup_sgn_abs (a : ι → ℝ) : (⨆ p : ι × Bool, sgn p.2 * a p.1) = ⨆ h, |a h| := by
  apply le_antisymm
  · refine ciSup_le fun p => ?_
    have : sgn p.2 * a p.1 ≤ |a p.1| := by
      rcases p with ⟨h, _ | _⟩
      · simpa [sgn] using le_abs_self (a h)
      · simpa [sgn] using neg_le_abs (a h)
    exact this.trans (le_ciSup (f := fun h => |a h|) (Set.finite_range _).bddAbove p.1)
  · refine ciSup_le fun h => ?_
    have h1 : sgn false * a h ≤ ⨆ p : ι × Bool, sgn p.2 * a p.1 :=
      le_ciSup (f := fun p : ι × Bool => sgn p.2 * a p.1) (Set.finite_range _).bddAbove (h, false)
    have h2 : sgn true * a h ≤ ⨆ p : ι × Bool, sgn p.2 * a p.1 :=
      le_ciSup (f := fun p : ι × Bool => sgn p.2 * a p.1) (Set.finite_range _).bddAbove (h, true)
    rw [sgn_false, one_mul] at h1
    rw [sgn_true, neg_one_mul] at h2
    exact abs_le'.2 ⟨h1, h2⟩

lemma iSup_abs_nonneg (a : ι → ℝ) : 0 ≤ ⨆ h, |a h| :=
  le_ciSup_of_le (Set.finite_range _).bddAbove (Classical.arbitrary ι) (abs_nonneg _)

lemma max_iSup_abs (a : ι → ℝ) : max (⨆ h, |a h|) 0 = ⨆ h, |a h| :=
  max_eq_left (iSup_abs_nonneg a)

lemma max_two_iSup_abs (a : ι → ℝ) : max (2 * ⨆ h, |a h|) 0 = 2 * ⨆ h, |a h| :=
  max_eq_left (mul_nonneg zero_le_two (iSup_abs_nonneg a))

/-- A convex nondecreasing `φ : [0,∞) → [0,∞)` extended by `t ↦ φ(max t 0)` is convex and
nondecreasing on `ℝ`. -/
lemma extend_convex (φ : ℝ → ℝ) (hφc : ConvexOn ℝ (Set.Ici 0) φ)
    (hφm : MonotoneOn φ (Set.Ici 0)) :
    ConvexOn ℝ Set.univ (fun t => φ (max t 0)) ∧ Monotone (fun t => φ (max t 0)) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, fun x y hxy => ?_⟩
  · have hx : (0 : ℝ) ≤ max x 0 := le_max_right _ _
    have hy : (0 : ℝ) ≤ max y 0 := le_max_right _ _
    have hle : max (a • x + b • y) 0 ≤ a • max x 0 + b • max y 0 := by
      simp only [smul_eq_mul]
      apply max_le
      · have := mul_nonneg ha (sub_nonneg.2 (le_max_left x 0))
        have := mul_nonneg hb (sub_nonneg.2 (le_max_left y 0))
        nlinarith
      · exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    calc φ (max (a • x + b • y) 0) ≤ φ (a • max x 0 + b • max y 0) :=
          hφm (Set.mem_Ici.mpr (le_max_right _ _))
            (Set.mem_Ici.mpr (by simp only [smul_eq_mul]; exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))) hle
      _ ≤ a • φ (max x 0) + b • φ (max y 0) :=
          hφc.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) ha hb hab
  · exact hφm (Set.mem_Ici.mpr (le_max_right _ _)) (Set.mem_Ici.mpr (le_max_right _ _))
      (max_le_max hxy le_rfl)

/-- **Step (4).** Absolute-value comparison, finite index set, `c_S = 1`:
for convex nondecreasing `φ : [0,∞) → [0,∞)`,
`E φ{max_h |(Pₙ − P)ψ_h(U)|} ≤ E_ς E φ{2 max_h |Pₙ ς(ψ_h(U) − c_h)|}`.
Proved by applying step (1) on `ℋ × {±1}` to `(h, s) ↦ sψ_h`. -/
theorem ghost_convex_abs (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (ψ : ι → Fin n → R → ℝ) (hm : ∀ h i, Measurable (ψ h i))
    (hi : ∀ h i, Integrable (ψ h i) (P i)) (c : ι → Fin n → ℝ)
    (φ : ℝ → ℝ) (hφc : ConvexOn ℝ (Set.Ici 0) φ) (hφm : MonotoneOn φ (Set.Ici 0))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) :
    ∫⁻ x, ENNReal.ofReal (φ (⨆ h, |Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i|))
        ∂Measure.pi P ≤
      (∑ b : Fin n → Bool, ∫⁻ x, ENNReal.ofReal
        (φ (2 * ⨆ h, |Pn fun i => sgn (b i) * (ψ h i (x i) - c h i)|)) ∂Measure.pi P) / 2 ^ n := by
  obtain ⟨hφt, hφtm⟩ := extend_convex φ hφc hφm
  have key := ghost_convex_centered (ι := ι × Bool) P (fun p i z => sgn p.2 * ψ p.1 i z)
    (fun p i => (hm p.1 i).const_mul _) (fun p i => (hi p.1 i).const_mul _)
    (fun p i => sgn p.2 * c p.1 i) (fun t => φ (max t 0)) hφt hφtm
    (fun t => hφ0 _ (le_max_right _ _))
  have eL (x : Fin n → R) :
      (⨆ p : ι × Bool, Pn fun i => sgn p.2 * ψ p.1 i (x i) - ∫ z, sgn p.2 * ψ p.1 i z ∂P i) =
        ⨆ h, |Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i| := by
    rw [← iSup_sgn_abs]; congr 1; funext p; rw [← Pn_smul]; congr 1; funext i
    rw [integral_const_mul]; ring
  have eR (b : Fin n → Bool) (x : Fin n → R) :
      (⨆ p : ι × Bool, Pn fun i => sgn (b i) * (sgn p.2 * ψ p.1 i (x i) - sgn p.2 * c p.1 i)) =
        ⨆ h, |Pn fun i => sgn (b i) * (ψ h i (x i) - c h i)| := by
    rw [← iSup_sgn_abs]; congr 1; funext p; rw [← Pn_smul]; congr 1; funext i; ring
  have L : (∫⁻ x, ENNReal.ofReal (φ (⨆ h, |Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i|))
        ∂Measure.pi P) = ∫⁻ x, ENNReal.ofReal (φ (max (⨆ p : ι × Bool,
          Pn fun i => sgn p.2 * ψ p.1 i (x i) - ∫ z, sgn p.2 * ψ p.1 i z ∂P i) 0)) ∂Measure.pi P :=
    lintegral_congr fun x => by rw [eL x, max_iSup_abs]
  have Rt : (∑ b : Fin n → Bool, ∫⁻ x, ENNReal.ofReal
        (φ (2 * ⨆ h, |Pn fun i => sgn (b i) * (ψ h i (x i) - c h i)|)) ∂Measure.pi P) =
      ∑ b : Fin n → Bool, ∫⁻ x, ENNReal.ofReal (φ (max (2 * ⨆ p : ι × Bool,
        Pn fun i => sgn (b i) * (sgn p.2 * ψ p.1 i (x i) - sgn p.2 * c p.1 i)) 0)) ∂Measure.pi P :=
    Finset.sum_congr rfl fun b _ => lintegral_congr fun x => by rw [eR b x, max_two_iSup_abs]
  rw [L, Rt]
  exact key

/-! ### Step (2): the countable passage (monotone convergence along prefixes) -/

/-- Encoding check: for a countable index set enumerated by `ℕ`, the prefix limit
`sup_m φ(max_{j ≤ m} F_j)` used below equals `φ(sup_j F_j)` whenever the supremum is finite. -/
lemma prefix_sup_eq (φ : ℝ → ℝ) (hφc : Continuous φ) (hφm : Monotone φ) (F : ℕ → ℝ)
    (hb : BddAbove (Set.range F)) :
    (⨆ m : ℕ, ENNReal.ofReal (φ (⨆ j : Fin (m + 1), F j))) = ENNReal.ofReal (φ (⨆ j, F j)) := by
  let M := fun m : ℕ => ⨆ j : Fin (m + 1), F j
  have mono : Monotone M := fun m l h => ciSup_le fun j =>
    le_ciSup (f := fun i : Fin (l + 1) => F i) (Set.finite_range _).bddAbove ⟨j, by omega⟩
  have bM : BddAbove (Set.range M) := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, Set.forall_mem_range.2 fun m => ciSup_le fun j => hB (Set.mem_range_self _)⟩
  have eq : (⨆ m, M m) = ⨆ j, F j := le_antisymm
    (ciSup_le fun m => ciSup_le fun j => le_ciSup hb j.val)
    (ciSup_le fun j => (le_ciSup (f := fun i : Fin (j + 1) => F i) (Set.finite_range _).bddAbove
      ⟨j, by omega⟩).trans (le_ciSup bM j))
  have lim : Tendsto M atTop (𝓝 (⨆ j, F j)) := eq ▸ tendsto_atTop_ciSup mono bM
  have lim2 : Tendsto (fun m => ENNReal.ofReal (φ (M m))) atTop
      (𝓝 (ENNReal.ofReal (φ (⨆ j, F j)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((hφc.tendsto _).comp lim)
  exact tendsto_nhds_unique
    (tendsto_atTop_iSup fun m l h => ENNReal.ofReal_le_ofReal (hφm (mono h))) lim2

/-- **Step (2), one-sided.** Countable index set `ℋ = {0, 1, 2, …}` with the integrability assumption `E|ψ_{h,i}(U_i)| < ∞`.
Encoding: `E φ{sup_h …}` is the lower integral of the prefix limit `sup_m φ(max_{h ≤ m} …)`, which is
`φ(sup_h …)` when that supremum is finite (`prefix_sup_eq`) and `lim φ` when it is `+∞`. -/
theorem ghost_convex_countable (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (ψ : ℕ → Fin n → R → ℝ) (hm : ∀ h i, Measurable (ψ h i))
    (hi : ∀ h i, Integrable (ψ h i) (P i)) (c : ℕ → Fin n → ℝ)
    (φ : ℝ → ℝ) (hφc : ConvexOn ℝ Set.univ φ) (hφm : Monotone φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫⁻ x, (⨆ m : ℕ, ENNReal.ofReal
        (φ (⨆ h : Fin (m + 1), Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i))) ∂Measure.pi P ≤
      (∑ b : Fin n → Bool, ∫⁻ x, ⨆ m : ℕ, ENNReal.ofReal
        (φ (2 * ⨆ h : Fin (m + 1), Pn fun i => sgn (b i) * (ψ h i (x i) - c h i)))
          ∂Measure.pi P) / 2 ^ n := by
  have hφmeas : Measurable φ := (continuousOn_univ.mp (hφc.continuousOn isOpen_univ)).measurable
  have hmeas (m : ℕ) : Measurable fun x : Fin n → R => ENNReal.ofReal
      (φ (⨆ h : Fin (m + 1), Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i)) :=
    ENNReal.measurable_ofReal.comp (hφmeas.comp (measurable_supPn fun h i =>
      ((hm h i).comp (measurable_pi_apply i)).sub measurable_const))
  have hmono : Monotone fun (m : ℕ) (x : Fin n → R) => ENNReal.ofReal
      (φ (⨆ h : Fin (m + 1), Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i)) := by
    intro m l hml x
    exact ENNReal.ofReal_le_ofReal (hφm (ciSup_le fun j =>
      le_ciSup (f := fun h : Fin (l + 1) => Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i)
        (Set.finite_range _).bddAbove ⟨j, by omega⟩))
  rw [lintegral_iSup hmeas hmono]
  refine iSup_le fun m => ?_
  refine (ghost_convex_centered P (fun (h : Fin (m + 1)) i z => ψ h i z) (fun h i => hm h i)
    (fun h i => hi h i) (fun h i => c h i) φ hφc hφm hφ0).trans ?_
  gcongr with b x
  exact le_iSup (fun m : ℕ => ENNReal.ofReal
    (φ (2 * ⨆ h : Fin (m + 1), Pn fun i => sgn (b i) * (ψ h i (x i) - c h i)))) m

/-- **Step (2), absolute-value form**, countable index set; same encoding as
`ghost_convex_countable`, with `φ : [0,∞) → [0,∞)` convex nondecreasing. -/
theorem ghost_convex_abs_countable (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (ψ : ℕ → Fin n → R → ℝ) (hm : ∀ h i, Measurable (ψ h i))
    (hi : ∀ h i, Integrable (ψ h i) (P i)) (c : ℕ → Fin n → ℝ)
    (φ : ℝ → ℝ) (hφc : ConvexOn ℝ (Set.Ici 0) φ) (hφm : MonotoneOn φ (Set.Ici 0))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) :
    ∫⁻ x, (⨆ m : ℕ, ENNReal.ofReal
        (φ (⨆ h : Fin (m + 1), |Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i|))) ∂Measure.pi P ≤
      (∑ b : Fin n → Bool, ∫⁻ x, ⨆ m : ℕ, ENNReal.ofReal
        (φ (2 * ⨆ h : Fin (m + 1), |Pn fun i => sgn (b i) * (ψ h i (x i) - c h i)|))
          ∂Measure.pi P) / 2 ^ n := by
  obtain ⟨hφt, hφtm⟩ := extend_convex φ hφc hφm
  have hφmeas : Measurable fun t => φ (max t 0) :=
    (continuousOn_univ.mp (hφt.continuousOn isOpen_univ)).measurable
  have e (m : ℕ) (x : Fin n → R) :
      φ (⨆ h : Fin (m + 1), |Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i|) =
        (fun t => φ (max t 0)) (⨆ h : Fin (m + 1), |Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i|) := by
    simp only [max_iSup_abs]
  have hmeas (m : ℕ) : Measurable fun x : Fin n → R => ENNReal.ofReal
      (φ (⨆ h : Fin (m + 1), |Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i|)) := by
    simp only [e]
    exact ENNReal.measurable_ofReal.comp (hφmeas.comp (Measurable.iSup fun h =>
      ((Finset.measurable_sum _ fun i _ => ((hm h i).comp (measurable_pi_apply i)).sub
        measurable_const).div_const _).abs))
  have hmono : Monotone fun (m : ℕ) (x : Fin n → R) => ENNReal.ofReal
      (φ (⨆ h : Fin (m + 1), |Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i|)) := by
    intro m l hml x
    exact ENNReal.ofReal_le_ofReal (hφm (Set.mem_Ici.mpr (iSup_abs_nonneg _))
      (Set.mem_Ici.mpr (iSup_abs_nonneg _)) (ciSup_le fun j =>
      le_ciSup (f := fun h : Fin (l + 1) => |Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i|)
        (Set.finite_range _).bddAbove ⟨j, by omega⟩))
  rw [lintegral_iSup hmeas hmono]
  refine iSup_le fun m => ?_
  refine (ghost_convex_abs P (fun (h : Fin (m + 1)) i z => ψ h i z) (fun h i => hm h i)
    (fun h i => hi h i) (fun h i => c h i) φ hφc hφm hφ0).trans ?_
  gcongr with b x
  exact le_iSup (fun m : ℕ => ENNReal.ofReal
    (φ (2 * ⨆ h : Fin (m + 1), |Pn fun i => sgn (b i) * (ψ h i (x i) - c h i)|))) m

/-! ### Step (3): the Efron–Stein bound with `c_V = 4`, finite index set

Encoding as in step (1); `Var` is `ProbabilityTheory.variance` under the product law, and the
right-hand side is a lower integral (possibly `∞`). Hypothesis: `E ψ_{h,i}(U_i)² < ∞` for each
`h, i`. Below, `memLp_of_rhs` deduces this moment condition when the right-hand side is finite.
The Efron–Stein inequality used is
`PositiveReplacement.variance_le_paired` (shared library). -/

lemma posSq_mono {s t : ℝ} (h : s ≤ t) : (max s 0) ^ 2 ≤ (max t 0) ^ 2 :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) 2

lemma posSq_add (a b : ℝ) : (max (a + b) 0) ^ 2 ≤ 2 * (max a 0) ^ 2 + 2 * (max b 0) ^ 2 := by
  have h1 : max (a + b) 0 ≤ max a 0 + max b 0 :=
    max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have := pow_le_pow_left₀ (le_max_right _ _) h1 2
  nlinarith [sq_nonneg (max a 0 - max b 0)]

omit [Nonempty ι] in
lemma Pn_mono {f g : Fin n → ℝ} (h : ∀ i, f i ≤ g i) : Pn f ≤ Pn g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

omit [Nonempty ι] in
lemma Pn_nonneg {f : Fin n → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ Pn f :=
  div_nonneg (Finset.sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

lemma iSup_Pn_nonneg (f : ι → Fin n → ℝ) (h : ∀ k i, 0 ≤ f k i) : 0 ≤ ⨆ k, Pn (f k) :=
  le_ciSup_of_le (Set.finite_range _).bddAbove (Classical.arbitrary ι) (Pn_nonneg (h _))

omit [MeasurableSpace R] in
/-- The replacement step at the maximizer: one coordinate changes, so `F` drops by at most
`n⁻¹(G_{ĥ,i}(x_i) − G_{ĥ,i}(y_i))₊`, with `ĥ` the maximizer at `x`; summed over `i`, this is
`n⁻¹ max_h Pₙ(G_h(x) − G_h(y))₊²`. -/
lemma replacement_sum (G : ι → Fin n → R → ℝ) (x y : Fin n → R) :
    (∑ i, (max ((⨆ h, Pn fun j => G h j (x j)) -
        ⨆ h, Pn fun j => G h j (Function.update x i (y i) j)) 0) ^ 2) ≤
      (1 / n) * ⨆ h, Pn fun j => (max (G h j (x j) - G h j (y j)) 0) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  obtain ⟨g, hg⟩ := exists_eq_ciSup_of_finite (f := fun h => Pn fun j => G h j (x j))
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have each (i : Fin n) : (max ((⨆ h, Pn fun j => G h j (x j)) -
      ⨆ h, Pn fun j => G h j (Function.update x i (y i) j)) 0) ^ 2 ≤
        (max (G g i (x i) - G g i (y i)) 0) ^ 2 / n ^ 2 := by
    have hle : (Pn fun j => G g j (Function.update x i (y i) j)) ≤
        ⨆ h, Pn fun j => G h j (Function.update x i (y i) j) :=
      le_ciSup (f := fun h => Pn fun j => G h j (Function.update x i (y i) j))
        (Set.finite_range _).bddAbove g
    have hdiff : (Pn fun j => G g j (x j)) - (Pn fun j => G g j (Function.update x i (y i) j)) =
        (G g i (x i) - G g i (y i)) / n := by
      unfold Pn
      rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [Function.update_self]
      · intro j _ hj; simp [Function.update_of_ne hj]
      · simp
    have hd : (⨆ h, Pn fun j => G h j (x j)) -
        (⨆ h, Pn fun j => G h j (Function.update x i (y i) j)) ≤
          (G g i (x i) - G g i (y i)) / n := by
      rw [← hg]; linarith
    calc _ ≤ (max ((G g i (x i) - G g i (y i)) / n) 0) ^ 2 := posSq_mono hd
      _ = _ := by
        rw [show (0 : ℝ) = 0 / n by simp, max_div_div_right hnR.le, div_pow]
        simp
  calc _ ≤ ∑ i, (max (G g i (x i) - G g i (y i)) 0) ^ 2 / n ^ 2 :=
        Finset.sum_le_sum fun i _ => each i
    _ = (1 / n) * Pn fun j => (max (G g j (x j) - G g j (y j)) 0) ^ 2 := by
        unfold Pn; rw [← Finset.sum_div]; field_simp
    _ ≤ _ := by
        gcongr
        exact le_ciSup (f := fun h => Pn fun j => (max (G h j (x j) - G h j (y j)) 0) ^ 2)
          (Set.finite_range _).bddAbove g

/-- **Step (3).** Variance bound for independent units with `c_V = 4`, finite index set:
`Var{max_h (Pₙ − P)ψ_h(U)} ≤ (4/n) E_ς E max_h Pₙ[ς(ψ_h(U) − c_h)]₊²`. -/
theorem efron_stein_family (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (ψ : ι → Fin n → R → ℝ) (hm : ∀ h i, Measurable (ψ h i))
    (hL : ∀ h i, MemLp (ψ h i) 2 (P i)) (c : ι → Fin n → ℝ) :
    ENNReal.ofReal (variance (fun x => ⨆ h, Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i)
        (Measure.pi P)) ≤
      (∑ b : Fin n → Bool, ∫⁻ x, ENNReal.ofReal
        (4 / n * ⨆ h, Pn fun i => (max (sgn (b i) * (ψ h i (x i) - c h i)) 0) ^ 2)
          ∂Measure.pi P) / 2 ^ n := by
  classical
  set μ := Measure.pi P with hμ
  let ν := Measure.pi fun i => (P i).prod (P i)
  let G : ι → Fin n → R → ℝ := fun h i z => ψ h i z - ∫ z, ψ h i z ∂P i
  let F : (Fin n → R) → ℝ := fun x => ⨆ h, Pn fun i => G h i (x i)
  have hGm (h : ι) (i : Fin n) : Measurable (G h i) := (hm h i).sub measurable_const
  have hFm : Measurable F := measurable_supPn fun h i => (hGm h i).comp (measurable_pi_apply i)
  -- F ∈ L²
  have hGL (h : ι) : MemLp (fun x : Fin n → R => Pn fun i => G h i (x i)) 2 μ := by
    have e : (fun x : Fin n → R => Pn fun i => G h i (x i)) =
        fun x => (n : ℝ)⁻¹ * ∑ i, G h i (x i) := by
      funext x; simp [Pn, div_eq_inv_mul]
    rw [e]
    exact (memLp_finsetSum _ fun i _ => ((hL h i).sub (memLp_const _)).comp_measurePreserving
      (measurePreserving_eval P i)).const_mul _
  have hFL : MemLp F 2 μ := by
    refine (memLp_finsetSum (μ := μ) Finset.univ fun h _ => (hGL h).norm).of_le
      hFm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    obtain ⟨g, hg⟩ := exists_eq_ciSup_of_finite (f := fun h => Pn fun i => G h i (x i))
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun h _ => norm_nonneg _)]
    show ‖⨆ h, Pn fun i => G h i (x i)‖ ≤ _
    rw [← hg]
    exact Finset.single_le_sum (f := fun h => ‖Pn fun i => G h i (x i)‖)
      (fun h _ => norm_nonneg _) (Finset.mem_univ g)
  -- (a) one-sided Efron–Stein on paired coordinates
  have es := PositiveReplacement.variance_le_paired P F hFL
  let f : Fin n → (Fin n → R × R) → ℝ := fun i q =>
    (max (F (fun j => (q j).1) - F (Function.update (fun j => (q j).1) i (q i).2)) 0) ^ 2
  have hfst : Measurable fun q : Fin n → R × R => fun j => (q j).1 :=
    measurable_pi_iff.mpr fun j => measurable_fst.comp (measurable_pi_apply j)
  have hfm (i : Fin n) : Measurable (f i) := by
    have hu : Measurable fun q : Fin n → R × R => Function.update (fun j => (q j).1) i (q i).2 :=
      measurable_update'.comp (hfst.prodMk (measurable_snd.comp (measurable_pi_apply i)))
    exact (((hFm.comp hfst).sub (hFm.comp hu)).max measurable_const).pow_const 2
  have hf0 (i : Fin n) (q : Fin n → R × R) : 0 ≤ f i q := sq_nonneg _
  have stepA : ENNReal.ofReal (variance F μ) ≤ ∫⁻ q, ∑ i, ENNReal.ofReal (f i q) ∂ν := by
    rw [lintegral_finsetSum (f := fun i q => ENNReal.ofReal (f i q)) _
      fun i _ => ENNReal.measurable_ofReal.comp (hfm i)]
    calc ENNReal.ofReal (variance F μ) ≤ ENNReal.ofReal (∑ i, ∫ q, f i q ∂ν) :=
          ENNReal.ofReal_le_ofReal es
      _ = ∑ i, ENNReal.ofReal (∫ q, f i q ∂ν) :=
          ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg (hf0 i)
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hf0 i))
            (hfm i).aestronglyMeasurable]
          exact ENNReal.ofReal_toReal_le
  -- (b) replacement at the maximizer
  let K : (Fin n → R × R) → ℝ≥0∞ := fun q => ENNReal.ofReal ((1 / n) *
    ⨆ h, Pn fun j => (max (G h j (q j).1 - G h j (q j).2) 0) ^ 2)
  have stepB : ∫⁻ q, ∑ i, ENNReal.ofReal (f i q) ∂ν ≤ ∫⁻ q, K q ∂ν := by
    refine lintegral_mono fun q => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hf0 i q]
    refine ENNReal.ofReal_le_ofReal ?_
    have := replacement_sum G (fun j => (q j).1) (fun j => (q j).2)
    exact this
  have hKm : Measurable K :=
    ENNReal.measurable_ofReal.comp ((measurable_supPn fun h j =>
      ((((hGm h j).comp (measurable_fst.comp (measurable_pi_apply j))).sub
        ((hGm h j).comp (measurable_snd.comp (measurable_pi_apply j)))).max
          measurable_const).pow_const 2).const_mul _)
  -- (c) sign swaps
  have signed (b : Fin n → Bool) : ∫⁻ q, K q ∂ν = ∫⁻ q, ENNReal.ofReal ((1 / n) *
      ⨆ h, Pn fun j => (max (sgn (b j) * (G h j (q j).1 - G h j (q j).2)) 0) ^ 2) ∂ν := by
    have hT : MeasurePreserving (fun (q : Fin n → R × R) i => swapRec (b i) (q i)) ν ν := by
      apply measurePreserving_pi
      intro i
      cases b i
      · exact MeasurePreserving.id _
      · exact Measure.measurePreserving_swap
    rw [← hT.lintegral_comp hKm]
    have eqq (q : Fin n → R × R) (h : ι) :
        (Pn fun j => (max (G h j (swapRec (b j) (q j)).1 - G h j (swapRec (b j) (q j)).2) 0) ^ 2) =
          Pn fun j => (max (sgn (b j) * (G h j (q j).1 - G h j (q j).2)) 0) ^ 2 := by
      unfold Pn; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hb : b j <;> simp [swapRec, sgn, hb]
    simp only [K, eqq]
  -- (d) (a + b)₊² ≤ 2a₊² + 2b₊² and (−ς, U') has the law of (ς, U)
  let A : (Fin n → Bool) → (Fin n → R) → ℝ≥0∞ := fun b x => ENNReal.ofReal ((1 / n) *
    ⨆ h, Pn fun j => (max (sgn (b j) * (ψ h j (x j) - c h j)) 0) ^ 2)
  have hAm (b : Fin n → Bool) : Measurable (A b) :=
    ENNReal.measurable_ofReal.comp ((measurable_supPn fun h j =>
      ((measurable_const.mul (((hm h j).comp (measurable_pi_apply j)).sub measurable_const)).max
        measurable_const).pow_const 2).const_mul _)
  let nb : (Fin n → Bool) → Fin n → Bool := fun b i => !(b i)
  have point (b : Fin n → Bool) (q : Fin n → R × R) :
      ENNReal.ofReal ((1 / n) *
        ⨆ h, Pn fun j => (max (sgn (b j) * (G h j (q j).1 - G h j (q j).2)) 0) ^ 2) ≤
        2 * A b (fun j => (q j).1) + 2 * A (nb b) (fun j => (q j).2) := by
    set a := ⨆ h, Pn fun j => (max (sgn (b j) * (ψ h j (q j).1 - c h j)) 0) ^ 2
    set d := ⨆ h, Pn fun j => (max (sgn (nb b j) * (ψ h j (q j).2 - c h j)) 0) ^ 2
    have ha : 0 ≤ a := iSup_Pn_nonneg _ fun _ _ => sq_nonneg _
    have hd : 0 ≤ d := iSup_Pn_nonneg _ fun _ _ => sq_nonneg _
    have hs : (⨆ h, Pn fun j => (max (sgn (b j) * (G h j (q j).1 - G h j (q j).2)) 0) ^ 2) ≤
        2 * a + 2 * d := by
      refine ciSup_le fun h => ?_
      have e (j : Fin n) : sgn (b j) * (G h j (q j).1 - G h j (q j).2) =
          sgn (b j) * (ψ h j (q j).1 - c h j) + sgn (nb b j) * (ψ h j (q j).2 - c h j) := by
        simp only [G, nb, sgn_not]; ring
      calc (Pn fun j => (max (sgn (b j) * (G h j (q j).1 - G h j (q j).2)) 0) ^ 2)
          ≤ Pn fun j => 2 * (max (sgn (b j) * (ψ h j (q j).1 - c h j)) 0) ^ 2 +
              2 * (max (sgn (nb b j) * (ψ h j (q j).2 - c h j)) 0) ^ 2 :=
            Pn_mono fun j => by rw [e j]; exact posSq_add _ _
        _ = 2 * (Pn fun j => (max (sgn (b j) * (ψ h j (q j).1 - c h j)) 0) ^ 2) +
              2 * Pn fun j => (max (sgn (nb b j) * (ψ h j (q j).2 - c h j)) 0) ^ 2 := by
            rw [Pn_add, Pn_smul, Pn_smul]
        _ ≤ 2 * a + 2 * d := by
            gcongr
            · exact le_ciSup (f := fun h => Pn fun j =>
                (max (sgn (b j) * (ψ h j (q j).1 - c h j)) 0) ^ 2) (Set.finite_range _).bddAbove h
            · exact le_ciSup (f := fun h => Pn fun j =>
                (max (sgn (nb b j) * (ψ h j (q j).2 - c h j)) 0) ^ 2) (Set.finite_range _).bddAbove h
    have hn0 : (0 : ℝ) ≤ 1 / n := by positivity
    calc ENNReal.ofReal ((1 / n) *
          ⨆ h, Pn fun j => (max (sgn (b j) * (G h j (q j).1 - G h j (q j).2)) 0) ^ 2)
        ≤ ENNReal.ofReal (2 * ((1 / n) * a) + 2 * ((1 / n) * d)) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [mul_le_mul_of_nonneg_left hs hn0]
      _ = 2 * A b (fun j => (q j).1) + 2 * A (nb b) (fun j => (q j).2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hpf : MeasurePreserving (fun (q : Fin n → R × R) i => (q i).1) ν μ :=
    measurePreserving_pi _ _ fun i => measurePreserving_fst
  have hps : MeasurePreserving (fun (q : Fin n → R × R) i => (q i).2) ν μ :=
    measurePreserving_pi _ _ fun i => measurePreserving_snd
  have each (b : Fin n → Bool) :
      ∫⁻ q, K q ∂ν ≤ 2 * (∫⁻ x, A b x ∂μ) + 2 * ∫⁻ x, A (nb b) x ∂μ := by
    rw [signed b]
    calc _ ≤ ∫⁻ q, 2 * A b (fun j => (q j).1) + 2 * A (nb b) (fun j => (q j).2) ∂ν :=
          lintegral_mono fun q => point b q
      _ = (∫⁻ q, 2 * A b (fun j => (q j).1) ∂ν) + ∫⁻ q, 2 * A (nb b) (fun j => (q j).2) ∂ν :=
          lintegral_add_left (((hAm b).comp hpf.measurable).const_mul _) _
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            hpf.lintegral_comp (hAm b), hps.lintegral_comp (hAm (nb b))]
  -- (e) average over the 2ⁿ sign vectors
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨nb, nb, (fun b => by funext i; simp [nb]), (fun b => by funext i; simp [nb])⟩
  have hsum : 2 ^ n * ∫⁻ q, K q ∂ν ≤ 4 * ∑ b : Fin n → Bool, ∫⁻ x, A b x ∂μ := by
    have hc : (∑ _b : Fin n → Bool, ∫⁻ q, K q ∂ν) = 2 ^ n * ∫⁻ q, K q ∂ν := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp
    calc 2 ^ n * ∫⁻ q, K q ∂ν = ∑ _b : Fin n → Bool, ∫⁻ q, K q ∂ν := hc.symm
      _ ≤ ∑ b : Fin n → Bool, (2 * (∫⁻ x, A b x ∂μ) + 2 * ∫⁻ x, A (nb b) x ∂μ) :=
          Finset.sum_le_sum fun b _ => each b
      _ = 4 * ∑ b : Fin n → Bool, ∫⁻ x, A b x ∂μ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            show (∑ b, ∫⁻ x, A (nb b) x ∂μ) = ∑ b, ∫⁻ x, A b x ∂μ from
              e.sum_comp (fun b => ∫⁻ x, A b x ∂μ), ← add_mul]
          norm_num
  have hJ : ∫⁻ q, K q ∂ν ≤ (4 * ∑ b : Fin n → Bool, ∫⁻ x, A b x ∂μ) / 2 ^ n := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), mul_comm]
    exact hsum
  have hfinal : 4 * ∑ b : Fin n → Bool, ∫⁻ x, A b x ∂μ = ∑ b : Fin n → Bool, ∫⁻ x, ENNReal.ofReal
      (4 / n * ⨆ h, Pn fun i => (max (sgn (b i) * (ψ h i (x i) - c h i)) 0) ^ 2) ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine lintegral_congr fun x => ?_
    simp only [A]
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
    congr 2; ring
  calc ENNReal.ofReal (variance (fun x => ⨆ h, Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i) μ)
      = ENNReal.ofReal (variance F μ) := rfl
    _ ≤ _ := stepA
    _ ≤ _ := stepB
    _ ≤ _ := hJ
    _ = _ := by rw [hfinal]

/-! ### Finite right-hand side ⇒ L², via `x² = 2 E_ς[ςx]₊²` -/

omit [Nonempty ι] in
lemma Pn_sum_comm {β : Type*} (t : Finset β) (f : β → Fin n → ℝ) :
    (∑ b ∈ t, Pn (f b)) = Pn fun i => ∑ b ∈ t, f b i := by
  unfold Pn; rw [← Finset.sum_div, Finset.sum_comm]

lemma posSq_pair (t : ℝ) : (max t 0) ^ 2 + (max (-t) 0) ^ 2 = t ^ 2 := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]; ring
  · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]; ring

/-- Averaging over the signs: `∑_b (ς_j t)₊² = 2ⁿ t² / 2`, i.e. `t² = 2 E_ς[ςt]₊²`. -/
lemma sum_signs_posSq (j : Fin n) (t : ℝ) :
    (∑ b : Fin n → Bool, (max (sgn (b j) * t) 0) ^ 2) = 2 ^ n * t ^ 2 / 2 := by
  classical
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun b => Function.update b j (!b j), fun b => Function.update b j (!b j),
     fun b => by
      funext k; by_cases hk : k = j
      · subst hk; simp
      · simp [Function.update_of_ne hk],
     fun b => by
      funext k; by_cases hk : k = j
      · subst hk; simp
      · simp [Function.update_of_ne hk]⟩
  have hflip : (∑ b : Fin n → Bool, (max (sgn (b j) * t) 0) ^ 2) =
      ∑ b : Fin n → Bool, (max (sgn (!b j) * t) 0) ^ 2 := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [e]
  have hp (x : Bool) : (max (sgn x * t) 0) ^ 2 + (max (sgn (!x) * t) 0) ^ 2 = t ^ 2 := by
    have := posSq_pair t
    cases x <;> simp [sgn] <;> linarith
  have hcard : (∑ _b : Fin n → Bool, t ^ 2) = 2 ^ n * t ^ 2 := by simp
  have h2 : 2 * (∑ b : Fin n → Bool, (max (sgn (b j) * t) 0) ^ 2) = 2 ^ n * t ^ 2 := by
    rw [two_mul]
    nth_rewrite 2 [hflip]
    rw [← Finset.sum_add_distrib, ← hcard]
    exact Finset.sum_congr rfl fun b _ => hp (b j)
  linarith

omit [Nonempty ι] in
lemma Pn_sq_le (f : Fin n → ℝ) : (Pn f) ^ 2 ≤ Pn fun i => f i ^ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [Pn]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold Pn
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := f)
  rw [Finset.card_univ, Fintype.card_fin] at this
  rw [div_pow, div_le_div_iff₀ (by positivity) hnR]
  nlinarith [mul_le_mul_of_nonneg_right this hnR.le]

omit [Nonempty ι] in
/-- `Pₙ Ψ_h² ≤ (2/2ⁿ) ∑_b max_k Pₙ[ς Ψ_k]₊²`. -/
lemma sq_le_signs (Ψ : ι → Fin n → ℝ) (h : ι) :
    (Pn fun i => Ψ h i ^ 2) ≤
      2 / 2 ^ n * ∑ b : Fin n → Bool, ⨆ k, Pn fun i => (max (sgn (b i) * Ψ k i) 0) ^ 2 := by
  have e : (∑ b : Fin n → Bool, Pn fun i => (max (sgn (b i) * Ψ h i) 0) ^ 2) =
      2 ^ n / 2 * Pn fun i => Ψ h i ^ 2 := by
    rw [Pn_sum_comm, ← Pn_smul]; congr 1; funext i; rw [sum_signs_posSq]; ring
  have hle : (∑ b : Fin n → Bool, Pn fun i => (max (sgn (b i) * Ψ h i) 0) ^ 2) ≤
      ∑ b : Fin n → Bool, ⨆ k, Pn fun i => (max (sgn (b i) * Ψ k i) 0) ^ 2 :=
    Finset.sum_le_sum fun b _ => le_ciSup
      (f := fun k => Pn fun i => (max (sgn (b i) * Ψ k i) 0) ^ 2) (Set.finite_range _).bddAbove h
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  calc (Pn fun i => Ψ h i ^ 2) = 2 / 2 ^ n * (2 ^ n / 2 * Pn fun i => Ψ h i ^ 2) := by
        field_simp
    _ = 2 / 2 ^ n * ∑ b : Fin n → Bool, Pn fun i => (max (sgn (b i) * Ψ h i) 0) ^ 2 := by rw [e]
    _ ≤ _ := by gcongr

/-- **Finite right-hand side ⇒ L².** If the sum over signs in the variance bound
with constant `4` is finite, then every `ψ_{h,i}(U_i)` is square-integrable.
The key identity is `x² = 2 E_ς[ςx]₊²`. -/
theorem memLp_of_rhs (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (ψ : ι → Fin n → R → ℝ) (hm : ∀ h i, Measurable (ψ h i)) (c : ι → Fin n → ℝ)
    (hT : (∑ b : Fin n → Bool, ∫⁻ x, ENNReal.ofReal
        (4 / n * ⨆ h, Pn fun i => (max (sgn (b i) * (ψ h i (x i) - c h i)) 0) ^ 2)
          ∂Measure.pi P) ≠ ⊤) :
    ∀ h i, MemLp (ψ h i) 2 (P i) := by
  classical
  intro h0 j
  have hn : 0 < n := Fin.pos j
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set μ := Measure.pi P with hμ
  let u : (Fin n → Bool) → (Fin n → R) → ℝ := fun b x =>
    4 / n * ⨆ h, Pn fun i => (max (sgn (b i) * (ψ h i (x i) - c h i)) 0) ^ 2
  have hu0 (b : Fin n → Bool) (x : Fin n → R) : 0 ≤ u b x :=
    mul_nonneg (by positivity) (iSup_Pn_nonneg _ fun _ _ => sq_nonneg _)
  have hum (b : Fin n → Bool) : Measurable fun x => ENNReal.ofReal (u b x) :=
    ENNReal.measurable_ofReal.comp ((measurable_supPn fun h i =>
      ((measurable_const.mul (((hm h i).comp (measurable_pi_apply i)).sub measurable_const)).max
        measurable_const).pow_const 2).const_mul _)
  set K : ℝ := n ^ 2 / (2 * 2 ^ n) with hK
  have hK0 : 0 ≤ K := by positivity
  have point (x : Fin n → R) : (ψ h0 j (x j) - c h0 j) ^ 2 ≤ K * ∑ b, u b x := by
    have s1 : (ψ h0 j (x j) - c h0 j) ^ 2 ≤ n * Pn fun i => (ψ h0 i (x i) - c h0 i) ^ 2 := by
      unfold Pn
      rw [mul_div_cancel₀ _ hnR.ne']
      exact Finset.single_le_sum (f := fun i => (ψ h0 i (x i) - c h0 i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have s2 := sq_le_signs (fun h i => ψ h i (x i) - c h i) h0
    have e : K * ∑ b, u b x = n * (2 / 2 ^ n * ∑ b : Fin n → Bool,
        ⨆ h, Pn fun i => (max (sgn (b i) * (ψ h i (x i) - c h i)) 0) ^ 2) := by
      simp only [u, ← Finset.mul_sum, hK]
      field_simp
      ring
    rw [e]
    exact s1.trans (mul_le_mul_of_nonneg_left s2 hnR.le)
  have hint : ∫⁻ x, ENNReal.ofReal ((ψ h0 j (x j) - c h0 j) ^ 2) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := K)) hT) ?_
    calc _ ≤ ∫⁻ x, ENNReal.ofReal K * ∑ b, ENNReal.ofReal (u b x) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => hu0 b x, ← ENNReal.ofReal_mul hK0]
          exact ENNReal.ofReal_le_ofReal (point x)
      _ = ENNReal.ofReal K * ∑ b, ∫⁻ x, ENNReal.ofReal (u b x) ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum (f := fun b x => ENNReal.ofReal (u b x)) _ fun b _ => hum b]
  have hmj : Measurable fun z => (ψ h0 j z - c h0 j) ^ 2 :=
    ((hm h0 j).sub measurable_const).pow_const 2
  have heq : ∫⁻ z, ENNReal.ofReal ((ψ h0 j z - c h0 j) ^ 2) ∂P j =
      ∫⁻ x, ENNReal.ofReal ((ψ h0 j (x j) - c h0 j) ^ 2) ∂μ :=
    ((measurePreserving_eval P j).lintegral_comp (ENNReal.measurable_ofReal.comp hmj)).symm
  have hI : Integrable (fun z => (ψ h0 j z - c h0 j) ^ 2) (P j) := by
    refine ⟨hmj.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _), heq]
    exact lt_top_iff_ne_top.mpr hint
  have hL : MemLp (fun z => ψ h0 j z - c h0 j) 2 (P j) :=
    (memLp_two_iff_integrable_sq_norm ((hm h0 j).sub measurable_const).aestronglyMeasurable).2
      (by simpa [Real.norm_eq_abs, sq_abs] using hI)
  have e : ((fun z => ψ h0 j z - c h0 j) + fun _ => c h0 j) = ψ h0 j := by
    funext z; simp
  exact e ▸ hL.add (memLp_const (c h0 j))

/-- **Step (3), general form.** Finite index set, `c_V = 4`, with no
moment hypothesis: when the right-hand side is infinite the inequality is trivial, and when it is
finite `memLp_of_rhs` supplies the L² hypothesis of `efron_stein_family`. -/
theorem efron_stein_family_printed (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (ψ : ι → Fin n → R → ℝ) (hm : ∀ h i, Measurable (ψ h i)) (c : ι → Fin n → ℝ) :
    ENNReal.ofReal (variance (fun x => ⨆ h, Pn fun i => ψ h i (x i) - ∫ z, ψ h i z ∂P i)
        (Measure.pi P)) ≤
      (∑ b : Fin n → Bool, ∫⁻ x, ENNReal.ofReal
        (4 / n * ⨆ h, Pn fun i => (max (sgn (b i) * (ψ h i (x i) - c h i)) 0) ^ 2)
          ∂Measure.pi P) / 2 ^ n := by
  by_cases hT : (∑ b : Fin n → Bool, ∫⁻ x, ENNReal.ofReal
      (4 / n * ⨆ h, Pn fun i => (max (sgn (b i) * (ψ h i (x i) - c h i)) 0) ^ 2)
        ∂Measure.pi P) = ⊤
  · rw [hT, ENNReal.div_eq_top.mpr (Or.inr ⟨rfl, ENNReal.pow_ne_top ENNReal.ofNat_ne_top⟩)]
    exact le_top
  · exact efron_stein_family P ψ hm (memLp_of_rhs P ψ hm c hT) c

/-! ### Countable index sets `ℋ = 𝒦 × 𝒯` with `𝒯` enumerated by `ℕ`

Prefixes are `𝒦 × {0, …, m}`. As in step (2), `E φ{max_k sup_g …}` is the lower integral of the
prefix limit `sup_m φ(max over the prefix)`, equal to `φ(sup)` where the supremum is finite. -/

/-- Prefix maxima converge to the supremum when it is finite. -/
lemma prefix_tendsto_prod (f : ι × ℕ → ℝ) (hb : BddAbove (Set.range f)) :
    Tendsto (fun m : ℕ => ⨆ q : ι × Fin (m + 1), f (q.1, q.2)) atTop (𝓝 (⨆ p, f p)) := by
  let M := fun m : ℕ => ⨆ q : ι × Fin (m + 1), f (q.1, q.2)
  have mono : Monotone M := fun m l h => ciSup_le fun q =>
    le_ciSup (f := fun r : ι × Fin (l + 1) => f (r.1, r.2)) (Set.finite_range _).bddAbove
      (q.1, ⟨q.2, by have := q.2.isLt; omega⟩)
  have bM : BddAbove (Set.range M) := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, Set.forall_mem_range.2 fun m => ciSup_le fun q => hB (Set.mem_range_self _)⟩
  have eq : (⨆ m, M m) = ⨆ p, f p := le_antisymm
    (ciSup_le fun m => ciSup_le fun q => le_ciSup hb _)
    (ciSup_le fun p => (le_ciSup (f := fun r : ι × Fin (p.2 + 1) => f (r.1, r.2))
      (Set.finite_range _).bddAbove (p.1, ⟨p.2, by omega⟩)).trans (le_ciSup bM p.2))
  exact eq ▸ tendsto_atTop_ciSup mono bM

/-- **(ii) one-sided, countable `𝒦 × 𝒯`.** -/
theorem ghost_convex_countable_prod (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (ψ : ι → ℕ → Fin n → R → ℝ) (hm : ∀ k g i, Measurable (ψ k g i))
    (hi : ∀ k g i, Integrable (ψ k g i) (P i)) (c : ι → ℕ → Fin n → ℝ)
    (φ : ℝ → ℝ) (hφc : ConvexOn ℝ Set.univ φ) (hφm : Monotone φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫⁻ x, (⨆ m : ℕ, ENNReal.ofReal (φ (⨆ q : ι × Fin (m + 1),
        Pn fun i => ψ q.1 q.2 i (x i) - ∫ z, ψ q.1 q.2 i z ∂P i))) ∂Measure.pi P ≤
      (∑ b : Fin n → Bool, ∫⁻ x, ⨆ m : ℕ, ENNReal.ofReal (φ (2 * ⨆ q : ι × Fin (m + 1),
        Pn fun i => sgn (b i) * (ψ q.1 q.2 i (x i) - c q.1 q.2 i))) ∂Measure.pi P) / 2 ^ n := by
  have hφmeas : Measurable φ := (continuousOn_univ.mp (hφc.continuousOn isOpen_univ)).measurable
  have hmeas (m : ℕ) : Measurable fun x : Fin n → R => ENNReal.ofReal (φ (⨆ q : ι × Fin (m + 1),
      Pn fun i => ψ q.1 q.2 i (x i) - ∫ z, ψ q.1 q.2 i z ∂P i)) :=
    ENNReal.measurable_ofReal.comp (hφmeas.comp (measurable_supPn fun q i =>
      ((hm q.1 q.2 i).comp (measurable_pi_apply i)).sub measurable_const))
  have hmono : Monotone fun (m : ℕ) (x : Fin n → R) => ENNReal.ofReal (φ (⨆ q : ι × Fin (m + 1),
      Pn fun i => ψ q.1 q.2 i (x i) - ∫ z, ψ q.1 q.2 i z ∂P i)) := by
    intro m l hml x
    exact ENNReal.ofReal_le_ofReal (hφm (ciSup_le fun q =>
      le_ciSup (f := fun r : ι × Fin (l + 1) =>
        Pn fun i => ψ r.1 r.2 i (x i) - ∫ z, ψ r.1 r.2 i z ∂P i)
        (Set.finite_range _).bddAbove (q.1, ⟨q.2, by have := q.2.isLt; omega⟩)))
  rw [lintegral_iSup hmeas hmono]
  refine iSup_le fun m => ?_
  refine (ghost_convex_centered P (fun (q : ι × Fin (m + 1)) i z => ψ q.1 q.2 i z)
    (fun q i => hm q.1 q.2 i) (fun q i => hi q.1 q.2 i) (fun q i => c q.1 q.2 i)
    φ hφc hφm hφ0).trans ?_
  gcongr with b x
  exact le_iSup (fun m : ℕ => ENNReal.ofReal (φ (2 * ⨆ q : ι × Fin (m + 1),
    Pn fun i => sgn (b i) * (ψ q.1 q.2 i (x i) - c q.1 q.2 i)))) m

/-- **(ii) absolute-value form, countable `𝒦 × 𝒯`.** -/
theorem ghost_convex_abs_countable_prod (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (ψ : ι → ℕ → Fin n → R → ℝ) (hm : ∀ k g i, Measurable (ψ k g i))
    (hi : ∀ k g i, Integrable (ψ k g i) (P i)) (c : ι → ℕ → Fin n → ℝ)
    (φ : ℝ → ℝ) (hφc : ConvexOn ℝ (Set.Ici 0) φ) (hφm : MonotoneOn φ (Set.Ici 0))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) :
    ∫⁻ x, (⨆ m : ℕ, ENNReal.ofReal (φ (⨆ q : ι × Fin (m + 1),
        |Pn fun i => ψ q.1 q.2 i (x i) - ∫ z, ψ q.1 q.2 i z ∂P i|))) ∂Measure.pi P ≤
      (∑ b : Fin n → Bool, ∫⁻ x, ⨆ m : ℕ, ENNReal.ofReal (φ (2 * ⨆ q : ι × Fin (m + 1),
        |Pn fun i => sgn (b i) * (ψ q.1 q.2 i (x i) - c q.1 q.2 i)|)) ∂Measure.pi P) / 2 ^ n := by
  obtain ⟨hφt, hφtm⟩ := extend_convex φ hφc hφm
  have hφmeas : Measurable fun t => φ (max t 0) :=
    (continuousOn_univ.mp (hφt.continuousOn isOpen_univ)).measurable
  have e (m : ℕ) (x : Fin n → R) :
      φ (⨆ q : ι × Fin (m + 1), |Pn fun i => ψ q.1 q.2 i (x i) - ∫ z, ψ q.1 q.2 i z ∂P i|) =
        (fun t => φ (max t 0)) (⨆ q : ι × Fin (m + 1),
          |Pn fun i => ψ q.1 q.2 i (x i) - ∫ z, ψ q.1 q.2 i z ∂P i|) := by
    simp only [max_iSup_abs]
  have hmeas (m : ℕ) : Measurable fun x : Fin n → R => ENNReal.ofReal (φ (⨆ q : ι × Fin (m + 1),
      |Pn fun i => ψ q.1 q.2 i (x i) - ∫ z, ψ q.1 q.2 i z ∂P i|)) := by
    simp only [e]
    exact ENNReal.measurable_ofReal.comp (hφmeas.comp (Measurable.iSup fun q =>
      ((Finset.measurable_sum _ fun i _ => ((hm q.1 q.2 i).comp (measurable_pi_apply i)).sub
        measurable_const).div_const _).abs))
  have hmono : Monotone fun (m : ℕ) (x : Fin n → R) => ENNReal.ofReal (φ (⨆ q : ι × Fin (m + 1),
      |Pn fun i => ψ q.1 q.2 i (x i) - ∫ z, ψ q.1 q.2 i z ∂P i|)) := by
    intro m l hml x
    exact ENNReal.ofReal_le_ofReal (hφm (Set.mem_Ici.mpr (iSup_abs_nonneg _))
      (Set.mem_Ici.mpr (iSup_abs_nonneg _)) (ciSup_le fun q =>
      le_ciSup (f := fun r : ι × Fin (l + 1) =>
        |Pn fun i => ψ r.1 r.2 i (x i) - ∫ z, ψ r.1 r.2 i z ∂P i|)
        (Set.finite_range _).bddAbove (q.1, ⟨q.2, by have := q.2.isLt; omega⟩)))
  rw [lintegral_iSup hmeas hmono]
  refine iSup_le fun m => ?_
  refine (ghost_convex_abs P (fun (q : ι × Fin (m + 1)) i z => ψ q.1 q.2 i z)
    (fun q i => hm q.1 q.2 i) (fun q i => hi q.1 q.2 i) (fun q i => c q.1 q.2 i)
    φ hφc hφm hφ0).trans ?_
  gcongr with b x
  exact le_iSup (fun m : ℕ => ENNReal.ofReal (φ (2 * ⨆ q : ι × Fin (m + 1),
    |Pn fun i => sgn (b i) * (ψ q.1 q.2 i (x i) - c q.1 q.2 i)|))) m

/-- **(iii), countable `𝒦 × 𝒯`, `c_V = 4`, with signed positive squares.** No moment hypothesis: if the right-hand
side is finite, `memLp_of_rhs` gives `ψ ∈ L²`, `Q = E sup_h Pₙ Ψ_h² < ∞`, the supremum on the left is
finite a.e., and dominated convergence along the prefixes with the square envelope
`(sup_h Pₙ Ψ_h²)^{1/2} + Q^{1/2}` passes the finite-prefix bound to the limit. On the left, the
real `⨆` over `𝒦 × ℕ` is the supremum wherever it is finite, which holds a.e. in this case. -/
theorem efron_stein_countable (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (ψ : ι → ℕ → Fin n → R → ℝ) (hm : ∀ k g i, Measurable (ψ k g i))
    (c : ι → ℕ → Fin n → ℝ) :
    ENNReal.ofReal (variance (fun x => ⨆ p : ι × ℕ,
        Pn fun i => ψ p.1 p.2 i (x i) - ∫ z, ψ p.1 p.2 i z ∂P i) (Measure.pi P)) ≤
      (∑ b : Fin n → Bool, ∫⁻ x, ⨆ m : ℕ, ENNReal.ofReal (4 / n * ⨆ q : ι × Fin (m + 1),
        Pn fun i => (max (sgn (b i) * (ψ q.1 q.2 i (x i) - c q.1 q.2 i)) 0) ^ 2)
          ∂Measure.pi P) / 2 ^ n := by
  classical
  set μ := Measure.pi P with hμ
  let T : (Fin n → Bool) → ℕ → (Fin n → R) → ℝ := fun b m x => ⨆ q : ι × Fin (m + 1),
    Pn fun i => (max (sgn (b i) * (ψ q.1 q.2 i (x i) - c q.1 q.2 i)) 0) ^ 2
  let Rb : (Fin n → Bool) → (Fin n → R) → ℝ≥0∞ := fun b x =>
    ⨆ m : ℕ, ENNReal.ofReal (4 / n * T b m x)
  change ENNReal.ofReal _ ≤ (∑ b : Fin n → Bool, ∫⁻ x, Rb b x ∂μ) / 2 ^ n
  by_cases hT : (∑ b : Fin n → Bool, ∫⁻ x, Rb b x ∂μ) = ⊤
  · rw [hT, ENNReal.div_eq_top.mpr (Or.inr ⟨rfl, ENNReal.pow_ne_top ENNReal.ofNat_ne_top⟩)]
    exact le_top
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : (fun x : Fin 0 → R => ⨆ p : ι × ℕ,
        Pn fun i => ψ p.1 p.2 i (x i) - ∫ z, ψ p.1 p.2 i z ∂P i) = 0 := by
      funext x; simp [Pn]
    rw [h0]; simp [variance, evariance_zero]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hTm (b : Fin n → Bool) (m : ℕ) (x : Fin n → R) : 0 ≤ T b m x :=
    iSup_Pn_nonneg _ fun _ _ => sq_nonneg _
  have hTmeas (b : Fin n → Bool) (m : ℕ) : Measurable (T b m) :=
    measurable_supPn fun q i => ((measurable_const.mul (((hm q.1 q.2 i).comp
      (measurable_pi_apply i)).sub measurable_const)).max measurable_const).pow_const 2
  have hRm (b : Fin n → Bool) : Measurable (Rb b) :=
    Measurable.iSup fun m => ENNReal.measurable_ofReal.comp ((hTmeas b m).const_mul _)
  -- every prefix right-hand side is finite, so ψ ∈ L²
  have hpre (m : ℕ) : (∑ b : Fin n → Bool, ∫⁻ x, ENNReal.ofReal (4 / n * T b m x) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hT (Finset.sum_le_sum fun b _ => lintegral_mono fun x =>
      le_iSup (fun m => ENNReal.ofReal (4 / n * T b m x)) m)
  have hL (k : ι) (g : ℕ) (i : Fin n) : MemLp (ψ k g i) 2 (P i) := by
    have := memLp_of_rhs (ι := ι × Fin (g + 1)) P (fun q i z => ψ q.1 q.2 i z)
      (fun q i => hm q.1 q.2 i) (fun q i => c q.1 q.2 i) (hpre g) (k, Fin.last g) i
    simpa using this
  -- the prefix problems
  let a : ι × ℕ → (Fin n → R) → ℝ := fun p x =>
    Pn fun i => ψ p.1 p.2 i (x i) - ∫ z, ψ p.1 p.2 i z ∂P i
  let Fm : ℕ → (Fin n → R) → ℝ := fun m x => ⨆ q : ι × Fin (m + 1), a (q.1, q.2) x
  let Finf : (Fin n → R) → ℝ := fun x => ⨆ p, a p x
  have ham (p : ι × ℕ) : Measurable (a p) :=
    (Finset.measurable_sum _ fun i _ => ((hm p.1 p.2 i).comp (measurable_pi_apply i)).sub
      measurable_const).div_const _
  have hFmm (m : ℕ) : Measurable (Fm m) := Measurable.iSup fun q => ham _
  have hFinfm : Measurable Finf := Measurable.iSup fun p => ham p
  have hvar_m (m : ℕ) : ENNReal.ofReal (variance (Fm m) μ) ≤
      (∑ b : Fin n → Bool, ∫⁻ x, Rb b x ∂μ) / 2 ^ n := by
    refine (efron_stein_family (ι := ι × Fin (m + 1)) P (fun q i z => ψ q.1 q.2 i z)
      (fun q i => hm q.1 q.2 i) (fun q i => hL q.1 q.2 i) (fun q i => c q.1 q.2 i)).trans ?_
    gcongr with b x
    exact le_iSup (fun m => ENNReal.ofReal (4 / n * T b m x)) m
  -- the square envelope: S = sup_h Pₙ Ψ_h², Q = E S
  let Sm : ℕ → (Fin n → R) → ℝ := fun m x => ⨆ q : ι × Fin (m + 1),
    Pn fun i => (ψ q.1 q.2 i (x i) - c q.1 q.2 i) ^ 2
  let Sinf : (Fin n → R) → ℝ≥0∞ := fun x => ⨆ m, ENNReal.ofReal (Sm m x)
  have hSmm (m : ℕ) : Measurable (Sm m) := measurable_supPn fun q i =>
    (((hm q.1 q.2 i).comp (measurable_pi_apply i)).sub measurable_const).pow_const 2
  have hSinfm : Measurable Sinf := Measurable.iSup fun m => ENNReal.measurable_ofReal.comp (hSmm m)
  set C : ℝ := n / (2 * 2 ^ n) with hC
  have hC0 : 0 ≤ C := by positivity
  have hSpoint (m : ℕ) (x : Fin n → R) : Sm m x ≤ C * ∑ b : Fin n → Bool, 4 / n * T b m x := by
    refine ciSup_le fun q => (sq_le_signs (ι := ι × Fin (m + 1))
      (fun q i => ψ q.1 q.2 i (x i) - c q.1 q.2 i) q).trans_eq ?_
    simp only [T, ← Finset.mul_sum, hC]
    field_simp
    ring
  have hSinf_le (x : Fin n → R) : Sinf x ≤ ENNReal.ofReal C * ∑ b : Fin n → Bool, Rb b x := by
    refine iSup_le fun m => ?_
    calc ENNReal.ofReal (Sm m x) ≤ ENNReal.ofReal (C * ∑ b : Fin n → Bool, 4 / n * T b m x) :=
          ENNReal.ofReal_le_ofReal (hSpoint m x)
      _ = ENNReal.ofReal C * ∑ b : Fin n → Bool, ENNReal.ofReal (4 / n * T b m x) := by
          rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_sum_of_nonneg fun b _ =>
            mul_nonneg (by positivity) (hTm b m x)]
      _ ≤ _ := by
          gcongr with b
          exact le_iSup (fun m => ENNReal.ofReal (4 / n * T b m x)) m
  have hQ : ∫⁻ x, Sinf x ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hT) ?_
    calc _ ≤ ∫⁻ x, ENNReal.ofReal C * ∑ b : Fin n → Bool, Rb b x ∂μ := lintegral_mono hSinf_le
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum (f := Rb) _ fun b _ => hRm b]
  have hfin : ∀ᵐ x ∂μ, Sinf x < ⊤ := ae_lt_top' hSinfm.aemeasurable hQ
  let sx : (Fin n → R) → ℝ := fun x => (Sinf x).toReal
  have hs_int : Integrable sx μ := integrable_toReal_of_lintegral_ne_top hSinfm.aemeasurable hQ
  set q : ℝ := ∫ x, sx x ∂μ with hq
  -- Pₙ Ψ_p² ≤ S on the good set
  let g : ι × ℕ → (Fin n → R) → ℝ := fun p x => Pn fun i => ψ p.1 p.2 i (x i) - c p.1 p.2 i
  have hsq_le (x : Fin n → R) (hx : Sinf x < ⊤) (p : ι × ℕ) :
      (Pn fun i => (ψ p.1 p.2 i (x i) - c p.1 p.2 i) ^ 2) ≤ sx x := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hx.ne]
    refine le_trans ?_ (le_iSup (fun m => ENNReal.ofReal (Sm m x)) p.2)
    exact ENNReal.ofReal_le_ofReal (le_ciSup (f := fun r : ι × Fin (p.2 + 1) =>
      Pn fun i => (ψ r.1 r.2 i (x i) - c r.1 r.2 i) ^ 2) (Set.finite_range _).bddAbove
        (p.1, Fin.last p.2))
  have hg_sq (x : Fin n → R) (hx : Sinf x < ⊤) (p : ι × ℕ) : (g p x) ^ 2 ≤ sx x :=
    (Pn_sq_le _).trans (hsq_le x hx p)
  -- |PΨ_p| ≤ Q^{1/2}
  have hgL (p : ι × ℕ) : MemLp (g p) 2 μ := by
    have e : g p = fun x => (n : ℝ)⁻¹ * ∑ i, (ψ p.1 p.2 i (x i) - c p.1 p.2 i) := by
      funext x; simp [g, Pn, div_eq_inv_mul]
    rw [e]
    exact (memLp_finsetSum _ fun i _ => ((hL p.1 p.2 i).sub (memLp_const _)).comp_measurePreserving
      (measurePreserving_eval P i)).const_mul _
  let PΨ : ι × ℕ → ℝ := fun p => Pn fun i => (∫ z, ψ p.1 p.2 i z ∂P i) - c p.1 p.2 i
  have hPΨ (p : ι × ℕ) : ∫ x, g p x ∂μ = PΨ p := by
    have hint (i : Fin n) : Integrable (fun x : Fin n → R => ψ p.1 p.2 i (x i) - c p.1 p.2 i) μ :=
      ((measurePreserving_eval P i).integrable_comp_of_integrable
        ((hL p.1 p.2 i).integrable one_le_two)).sub (integrable_const _)
    simp only [g, PΨ, Pn]
    rw [integral_div, integral_finsetSum (f := fun i (x : Fin n → R) => ψ p.1 p.2 i (x i) - c p.1 p.2 i)
      Finset.univ fun i _ => hint i]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : Integrable (fun x : Fin n → R => ψ p.1 p.2 i (x i)) μ :=
      (measurePreserving_eval P i).integrable_comp_of_integrable
        ((hL p.1 p.2 i).integrable one_le_two)
    have hev : ∫ x, ψ p.1 p.2 i (x i) ∂μ = ∫ z, ψ p.1 p.2 i z ∂P i := by
      rw [← (measurePreserving_eval P i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable (hm p.1 p.2 i).aestronglyMeasurable]
    rw [integral_sub hxi (integrable_const _), hev]
    simp
  have hPΨ_le (p : ι × ℕ) : |PΨ p| ≤ Real.sqrt q := by
    refine Real.abs_le_sqrt ?_
    rw [← hPΨ p]
    have hv := variance_nonneg (g p) μ
    rw [variance_eq_sub (hgL p)] at hv
    have hmono : ∫ x, (g p ^ 2) x ∂μ ≤ q :=
      integral_mono_ae ((hgL p).integrable_sq) hs_int (hfin.mono fun x hx => hg_sq x hx p)
    linarith
  -- the envelope (sup_h Pₙ Ψ_h²)^{1/2} + Q^{1/2}
  let env : (Fin n → R) → ℝ := fun x => Real.sqrt (sx x) + Real.sqrt q
  have ha_eq (p : ι × ℕ) (x : Fin n → R) : a p x = g p x - PΨ p := by
    simp only [a, g, PΨ, Pn]; rw [← sub_div, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have ha_le (x : Fin n → R) (hx : Sinf x < ⊤) (p : ι × ℕ) : |a p x| ≤ env x := by
    rw [ha_eq]
    exact (abs_sub _ _).trans (add_le_add (Real.abs_le_sqrt (hg_sq x hx p)) (hPΨ_le p))
  have hbFm (m : ℕ) : ∀ᵐ x ∂μ, ‖Fm m x‖ ≤ env x := hfin.mono fun x hx => by
    obtain ⟨r, hr⟩ := exists_eq_ciSup_of_finite (f := fun r : ι × Fin (m + 1) => a (r.1, r.2) x)
    rw [Real.norm_eq_abs]
    show |⨆ r : ι × Fin (m + 1), a (r.1, r.2) x| ≤ env x
    rw [← hr]; exact ha_le x hx _
  have hgood : ∀ᵐ x ∂μ, ‖Finf x‖ ≤ env x ∧ Tendsto (fun m => Fm m x) atTop (𝓝 (Finf x)) :=
    hfin.mono fun x hx => by
      have hb : BddAbove (Set.range fun p => a p x) :=
        ⟨env x, Set.forall_mem_range.2 fun p => (le_abs_self _).trans (ha_le x hx p)⟩
      refine ⟨?_, prefix_tendsto_prod (fun p => a p x) hb⟩
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have := ha_le x hx (Classical.arbitrary _)
        have h2 := le_ciSup hb (Classical.arbitrary (ι × ℕ))
        linarith [neg_abs_le (a (Classical.arbitrary (ι × ℕ)) x)]
      · exact ciSup_le fun p => (le_abs_self _).trans (ha_le x hx p)
  have hsqrtL : MemLp (fun x => Real.sqrt (sx x)) 2 μ := by
    have hmeas : Measurable fun x => Real.sqrt (sx x) :=
      Real.continuous_sqrt.measurable.comp (ENNReal.measurable_toReal.comp hSinfm)
    refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 ?_
    refine hs_int.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  have hE : MemLp env 2 μ := hsqrtL.add (memLp_const _)
  have henv0 (x : Fin n → R) : 0 ≤ env x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- dominated convergence for the first two moments
  have h1 : Tendsto (fun m => ∫ x, Fm m x ∂μ) atTop (𝓝 (∫ x, Finf x ∂μ)) :=
    tendsto_integral_of_dominated_convergence env (fun m => (hFmm m).aestronglyMeasurable)
      (hE.integrable one_le_two) hbFm (hgood.mono fun x hx => hx.2)
  have h2 : Tendsto (fun m => ∫ x, Fm m x ^ 2 ∂μ) atTop (𝓝 (∫ x, Finf x ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => env x ^ 2)
      (fun m => ((hFmm m).pow_const 2).aestronglyMeasurable) hE.integrable_sq
      (fun m => (hbFm m).mono fun x hx => ?_) (hgood.mono fun x hx => hx.2.pow 2)
    rw [Real.norm_eq_abs] at hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hFmL (m : ℕ) : MemLp (Fm m) 2 μ :=
    hE.of_le (hFmm m).aestronglyMeasurable ((hbFm m).mono fun x hx => by
      rwa [Real.norm_of_nonneg (henv0 x)])
  have hFinfL : MemLp Finf 2 μ :=
    hE.of_le hFinfm.aestronglyMeasurable (hgood.mono fun x hx => by
      rw [Real.norm_of_nonneg (henv0 x)]; exact hx.1)
  have hvar : Tendsto (fun m => variance (Fm m) μ) atTop (𝓝 (variance Finf μ)) := by
    have e1 (m : ℕ) : variance (Fm m) μ = (∫ x, Fm m x ^ 2 ∂μ) - (∫ x, Fm m x ∂μ) ^ 2 := by
      rw [variance_eq_sub (hFmL m)]; rfl
    have e2 : variance Finf μ = (∫ x, Finf x ^ 2 ∂μ) - (∫ x, Finf x ∂μ) ^ 2 := by
      rw [variance_eq_sub hFinfL]; rfl
    simp only [e1, e2]
    exact h2.sub (h1.pow 2)
  exact le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hvar) hvar_m

end SomeBounds.IndependentProcesses
