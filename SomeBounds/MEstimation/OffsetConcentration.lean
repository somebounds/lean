module

public import SomeBounds.MEstimation.OffsetRadius
public import Mathlib.Probability.Moments.Variance

/-! # Concentration by comparison at three radii

Adapted from *A Trivial Generalization of Chatterjee’s Offset Method*. -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace SomeBounds.MEstimation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem mean_concave {X : ℝ → Ω → ℝ} (hint : ∀ r, 0 ≤ r → Integrable (X r) μ)
    (hs : ∀ᵐ ω ∂μ, ConcaveOn ℝ (Ici 0) (fun r => X r ω)) :
    ConcaveOn ℝ (Ici 0) (fun r => ∫ ω, X r ω ∂μ) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint _ hx).const_mul a)
    ((hint _ hy).const_mul b)]
  apply integral_mono_ae (((hint _ hx).const_mul a).add ((hint _ hy).const_mul b))
    (hint _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)))
  filter_upwards [hs] with ω hω using hω.2 hx hy ha hb hab

private theorem bracket {f : ℝ → ℝ} {l c h m : ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hlc : l < c) (hch : c < h)
    (hmax : ∀ r, 0 ≤ r → f r ≤ f m) (hleft : f l < f c) (hright : f h < f c) :
    l < m ∧ m < h := by
  have hc := hl.trans hlc.le
  constructor
  · by_contra! h
    rcases h.lt_or_eq with h | rfl
    · have hseg : l ∈ openSegment ℝ m c := by
        rw [openSegment_eq_Ioo (h.trans hlc)]
        exact ⟨h,hlc⟩
      exact (hf.left_lt_of_lt_right hm hc hseg hleft).not_ge
        (hleft.le.trans (hmax c hc))
    · exact hleft.not_ge (hmax c hc)
  · by_contra! h'
    rcases h'.lt_or_eq with h' | rfl
    · have hseg : h ∈ openSegment ℝ c m := by
        rw [openSegment_eq_Ioo (hch.trans h')]
        exact ⟨hch,h'⟩
      exact (hf.lt_right_of_left_lt hc hm hseg hright).not_ge
        (hright.le.trans (hmax c hc))
    · exact hright.not_ge (hmax c hc)

/-- If the three fluctuations are strictly below half the gap, the maximizer
lies strictly between the outer radii. The factor 4 comes from comparing at half the quadratic gap. -/
theorem three_radii {X : ℝ → Ω → ℝ} {fit : Ω → ℝ} {r₀ u : ℝ}
    (hr : 0 < r₀) (hu : 0 < u) (hu' : u < 1)
    (hc : ∀ᵐ ω ∂μ, ConcaveOn ℝ (Ici 0) (fun r => X r ω-r^2))
    (hf : ∀ᵐ ω ∂μ, 0 ≤ fit ω)
    (hmax : ∀ᵐ ω ∂μ, ∀ r, 0 ≤ r → X r ω-r^2 ≤ X (fit ω) ω-(fit ω)^2)
    (hmean : ConcaveOn ℝ (Ici 0) (fun r => ∫ ω, X r ω ∂μ))
    (hm : ∀ r, 0 ≤ r → (∫ ω, X r ω ∂μ)-r^2 ≤ (∫ ω, X r₀ ω ∂μ)-r₀^2)
    (hL : ∀ r ∈ ({(1-u)*r₀,r₀,(1+u)*r₀} : Set ℝ), MemLp (X r) 2 μ)
    (C : ℝ := 4) (hC : 4 ≤ C := by norm_num) :
    μ.real {ω | u*r₀ ≤ |fit ω-r₀|} ≤
      C/(u^4*r₀^4)*(variance (X ((1-u)*r₀)) μ + variance (X r₀) μ +
        variance (X ((1+u)*r₀)) μ) := by
  let δ := u^2*r₀^2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let bad (r : ℝ) := {ω | δ/2 ≤ |X r ω-(∫ t, X r t ∂μ)|}
  let l := (1-u)*r₀
  let h := (1+u)*r₀
  have hl : 0 ≤ l := mul_nonneg (by linarith) hr.le
  have hh : 0 ≤ h := mul_nonneg (by linarith) hr.le
  have hsub : {ω | u*r₀ ≤ |fit ω-r₀|} ≤ᵐ[μ] bad l ∪ bad r₀ ∪ bad h := by
    filter_upwards [hc, hf, hmax] with ω conc fit_nonneg peak hdev
    by_contra hn
    simp only [mem_union, bad, mem_ofPred_eq, not_or, not_le] at hn
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hn
    have hcmp (r : ℝ) (hr' : 0 ≤ r) (he : (r-r₀)^2=δ)
        (hd : |X r ω-(∫ t, X r t ∂μ)| < δ/2) : X r ω-r^2 < X r₀ ω-r₀^2 := by
      have gap := comparison_gap hmean hr.le hr' hm
      rw [he] at gap
      linarith [(abs_lt.mp hd).2, (abs_lt.mp h₂).1]
    have hp := mul_pos hu hr
    have hb := bracket conc hl fit_nonneg (show l < r₀ by dsimp [l]; linarith)
      (show r₀ < h by dsimp [h]; linarith) peak
      (hcmp l hl (by dsimp [l,δ]; ring) h₁) (hcmp h hh (by dsimp [h,δ]; ring) h₃)
    change u*r₀ ≤ |fit ω-r₀| at hdev
    apply (not_lt_of_ge hdev)
    dsimp [l,h] at hb
    exact abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hbnd (r : ℝ) (hX : MemLp (X r) 2 μ) : μ.real (bad r) ≤ variance (X r) μ / (δ/2)^2 := by
    have hb := meas_ge_le_variance_div_sq hX (show 0 < δ/2 by positivity)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg (X r) μ) (sq_nonneg _)))
  have b₁ := hbnd l (hL _ (by simp [l]))
  have b₂ := hbnd r₀ (hL _ (by simp))
  have b₃ := hbnd h (hL _ (by simp [h]))
  calc
    _ ≤ μ.real (bad l ∪ bad r₀ ∪ bad h) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ (μ.real (bad l)+μ.real (bad r₀))+μ.real (bad h) :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ _ := by
      calc
        _ ≤ _ := add_le_add (add_le_add b₁ b₂) b₃
        _ = 4/(u^4*r₀^4)*(variance (X l) μ + variance (X r₀) μ + variance (X h) μ) := by
          dsimp [δ]; field_simp [hu.ne',hr.ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC (by positivity))
          (add_nonneg (add_nonneg (variance_nonneg _ _) (variance_nonneg _ _)) (variance_nonneg _ _))

set_option maxHeartbeats 1200000 in
/-- Transfer from a fixed class on an event where the anchor and containment
give 0 ≤ X ≤ Y. MemLp of X² is exactly the fourth-moment requirement. -/
theorem variance_transfer {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (h4 : MemLp (fun ω => X ω ^ 2) 2 μ) {A : Set Ω} (hA : MeasurableSet A)
    (hon : ∀ ω ∈ A, 0 ≤ X ω ∧ X ω ≤ Y ω) {p v : ℝ} (hp : μ.real Aᶜ ≤ p)
    (hvar : variance Y μ ≤ v) :
    variance X μ ≤ v + (∫ ω, Y ω ∂μ)^2 - (∫ ω, X ω ∂μ)^2 +
      Real.sqrt (p * ∫ ω, (X ω)^4 ∂μ) := by
  have hgood : (∫ ω in A, X ω^2 ∂μ) ≤ ∫ ω, Y ω^2 ∂μ := by
    refine le_trans ?_ (setIntegral_le_integral (s := A) hY.integrable_sq
      (Eventually.of_forall fun ω => sq_nonneg (Y ω)))
    apply setIntegral_mono_on hX.integrable_sq.integrableOn hY.integrable_sq.integrableOn hA
    exact fun ω hω => pow_le_pow_left₀ (hon ω hω).1 (hon ω hω).2 _
  have hconj : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict Aᶜ)
    (f := fun ω => X ω ^ 2) (g := fun _ => (1:ℝ)) hconj
    (Eventually.of_forall fun ω => sq_nonneg (X ω)) (Eventually.of_forall fun _ => zero_le_one)
    (by simpa using h4.mono_measure (Measure.restrict_le_self (s := Aᶜ)))
    (memLp_const 1)
  have hfour : Integrable (fun ω => X ω^4) μ := by
    simpa only [← pow_mul] using h4.integrable_sq
  have hcs' : (∫ ω in Aᶜ, X ω^2 ∂μ) ≤
      Real.sqrt (∫ ω in Aᶜ, X ω^4 ∂μ) * Real.sqrt (μ.real Aᶜ) := by
    simpa [Real.sqrt_eq_rpow,Real.rpow_two,← pow_mul,measureReal_restrict_apply_univ] using hcs
  have hbad : (∫ ω in Aᶜ, X ω^2 ∂μ) ≤ Real.sqrt (p * ∫ ω, X ω^4 ∂μ) := by
    apply hcs'.trans
    rw [Real.sqrt_mul (measureReal_nonneg.trans hp),mul_comm (Real.sqrt p)]
    exact mul_le_mul (Real.sqrt_le_sqrt (setIntegral_le_integral hfour
      (Eventually.of_forall fun ω => by positivity))) (Real.sqrt_le_sqrt hp)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [variance_eq_sub hX]
  rw [variance_eq_sub hY] at hvar
  change (∫ ω, Y ω ^ 2 ∂μ) - _ ≤ v at hvar
  change (∫ ω, X ω ^ 2 ∂μ) - _ ≤ _
  linarith [integral_add_compl hA hX.integrable_sq]

/-- A uniform quadratic-cost comparison on a fixed population ball bounds
the random ball in both directions. The sample anchor is strictly interior. -/
theorem norm_comparison_on_event {S : Type*} [AddCommGroup S] [Module ℝ S]
    (P E : S → ℝ) (q : S) (r δ : ℝ) (hδ : 0 ≤ δ)
    (hq : P q < (1-δ)*r^2) (hE : ConvexOn ℝ univ E)
    (cont : ∀ f, ContinuousOn (fun t : ℝ => P ((1-t) • q + t • f)) (Icc 0 1))
    (uniform : ∀ f, P f ≤ (1+δ)*r^2 → |P f-E f| ≤ δ*r^2) :
    {f | P f ≤ (1-δ)*r^2} ⊆ {f | E f ≤ r^2} ∧
      {f | E f ≤ r^2} ⊆ {f | P f ≤ (1+δ)*r^2} ∧ E q < r^2 := by
  have hδr := mul_nonneg hδ (sq_nonneg r)
  have hqout : P q < (1+δ)*r^2 := by linarith
  have hqin : E q < r^2 := by linarith [(abs_le.mp (uniform q hqout.le)).1]
  refine ⟨?_,?_,hqin⟩
  · intro f hf
    change P f ≤ (1-δ)*r^2 at hf
    change E f ≤ r^2
    linarith [(abs_le.mp (uniform f (by linarith))).1]
  · intro f hf
    change E f ≤ r^2 at hf
    change P f ≤ (1+δ)*r^2
    by_contra! hbad
    let path (t : ℝ) := (1-t) • q+t • f
    have hends : (1+δ)*r^2 ∈ Icc (P (path 0)) (P (path 1)) := by
      simpa [path] using And.intro hqout.le hbad.le
    obtain ⟨t,ht,hval⟩ := intermediate_value_Icc zero_le_one (cont f) hends
    change P (path t)=(1+δ)*r^2 at hval
    have hlt : t < 1 := lt_of_le_of_ne ht.2 (fun h => by
      subst t; simp [path] at hval; linarith)
    have hc := hE.2 (mem_univ q) (mem_univ f) (sub_nonneg.mpr ht.2) ht.1 (show 1-t+t=1 by ring)
    change E (path t) ≤ (1-t)*E q+t*E f at hc
    have hsmall := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hqin (sub_pos.mpr hlt))
      (mul_le_mul_of_nonneg_left hf ht.1)
    have hcmp := (abs_le.mp (uniform (path t) hval.le)).2
    nlinarith only [hsmall,hcmp,hval,hc]

/-- The squared-mean enlargement bound also covers a zero comparison mean. -/
theorem enlargement_slack {m x c e₁ e₂ : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h₁ : 0 ≤ e₁) (h₂ : 0 ≤ e₂) (hx : c*m-c*e₁-e₂ ≤ x) :
    m^2-x^2 ≤ (1-c^2)*m^2 + 2*m*(e₁+e₂) := by
  have hcm : c*m ≤ m := mul_le_of_le_one_left hm hc'
  have hce : c*e₁ ≤ e₁ := mul_le_of_le_one_left h₁ hc'
  have herr := mul_le_mul hcm (add_le_add hce (le_refl e₂)) (add_nonneg (mul_nonneg hc h₁) h₂) hm
  nlinarith only [sq_nonneg (x-c*m), mul_le_mul_of_nonneg_left hx (mul_nonneg hc hm), herr]

end SomeBounds.MEstimation
