module

public import SomeBounds.Decoupling.FixedPartition
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Approximation

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.FixedPartition

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I B : Type*} [Fintype I] [Fintype B] {b : B → ℕ} {m : ℕ}
variable {A : Type*} [Fintype A] [Nonempty A] {L : ℝ → ℝ}

theorem jensenAvg (hL : ConvexOn ℝ Set.univ L) (x : A → ℝ) :
    L (avg x) ≤ avg (fun i => L (x i)) := by
  let w := fun _ : A => (Fintype.card A : ℝ)⁻¹
  have h : ∑ i, w i = 1 := by
    simp [w, Fintype.card_ne_zero]
  have hn (i : A) (_ : i ∈ Finset.univ) : 0 ≤ w i := by unfold w; positivity
  have he := hL.map_sum_le hn h (fun i _ => Set.mem_univ (x i))
  simpa only [w, smul_eq_mul, ← Finset.mul_sum, avg, div_eq_inv_mul] using he

theorem centerJensen (hL : ConvexOn ℝ Set.univ L) {X : A → Ω → ℝ}
    (hX : ∀ i, Integrable (X i) μ) (ω : Ω) :
    L (avg (fun i => X i ω) - (∫ z, avg (fun i => X i z) ∂μ)) ≤
      avg (fun i => L (X i ω - ∫ z, X i z ∂μ)) := by
  rw [integral_avg hX]
  simpa only [avg, Finset.sum_sub_distrib, sub_div] using
    jensenAvg hL (fun i => X i ω - ∫ z, X i z ∂μ)

/-- A finite convex function has a lower bound with at most linear growth.
This allows signed losses and only requires integrability on the split side. -/
theorem slopeLower (hL : ConvexOn ℝ Set.univ L) (x : ℝ) :
    L 0 + min ((L 0-L (-1))*x) ((L 1-L 0)*x) ≤ L x := by
  rcases lt_trichotomy x 0 with h|h|h
  · have q := hL.slope_mono_adjacent (Set.mem_univ x) (Set.mem_univ 1) h zero_lt_one
    rw [sub_zero, div_one, div_le_iff₀ (by linarith : 0 < 0-x)] at q
    linarith [min_le_right ((L 0-L (-1))*x) ((L 1-L 0)*x)]
  · simp [h]
  · have q := hL.slope_mono_adjacent (Set.mem_univ (-1)) (Set.mem_univ x) neg_one_lt_zero h
    rw [zero_sub, neg_neg, div_one, sub_zero, le_div_iff₀ h] at q
    linarith [min_le_left ((L 0-L (-1))*x) ((L 1-L 0)*x)]

def risk (μ : Measure Ω) (L : ℝ → ℝ) (X : Ω → ℝ) :=
  ∫ ω, L (X ω - ∫ z, X z ∂μ) ∂μ

variable [IsProbabilityMeasure μ]

theorem riskAvg (hL : ConvexOn ℝ Set.univ L) {X : A → Ω → ℝ}
    (hX : ∀ i, Integrable (X i) μ)
    (hY : ∀ i, Integrable (fun ω => L (X i ω - ∫ z, X i z ∂μ)) μ) :
    Integrable (fun ω => L (avg (fun i => X i ω) - ∫ z, avg (fun i => X i z) ∂μ)) μ ∧
    risk μ L (fun ω => avg (fun i => X i ω)) ≤ avg (fun i => risk μ L (X i)) := by
  let U := fun ω => avg (fun i => X i ω)
  let Z := fun ω => U ω - ∫ z, U z ∂μ
  let Y := fun i ω => L (X i ω - ∫ z, X i z ∂μ)
  have hu : Integrable U μ := (integrable_finsetSum _ (f := X) (fun i _ => hX i)).div_const _
  have hz : Integrable Z μ := hu.sub (integrable_const _)
  have hy : Integrable (fun ω => avg (fun i => Y i ω)) μ :=
    (integrable_finsetSum _ (f := Y) (fun i _ => hY i)).div_const _
  have cont : Continuous L := continuousOn_univ.mp (hL.continuousOn isOpen_univ)
  have hz' : Integrable (fun ω => L (Z ω)) μ :=
    integrable_of_le_of_le (cont.measurable.comp_aemeasurable hz.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => slopeLower hL (Z ω))
      (Filter.Eventually.of_forall (centerJensen hL hX))
      ((integrable_const _).add ((hz.const_mul _).inf (hz.const_mul _))) hy
  refine ⟨hz', ?_⟩
  unfold risk
  rw [← integral_avg (X := Y) hY]
  exact integral_mono hz' hy (centerJensen hL hX)

omit [Fintype B] [IsProbabilityMeasure μ] in
theorem splitInt {f : (Fin m ↪ I) → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (p : Part I b) (t : Fin m ↪ B) :
    Integrable (fun ω => split p t (fun i => f i ω)) μ :=
  (integrable_finsetSum _ (f := fun i : Aligned p.val t => f i.val)
    (fun i _ => hf i.val)).div_const _

theorem convexSplit (hL : ConvexOn ℝ Set.univ L) (hb : ∀ c, 0 < b c)
    (hs : ∑ c, b c = Fintype.card I) (t : Fin m ↪ B)
    {f : (Fin m ↪ I) → Ω → ℝ}
    (hx : ∀ p : Part I b, Integrable (fun ω => split p t (fun i => f i ω)) μ)
    (hl : ∀ p : Part I b, Integrable (fun ω => L (split p t (fun i => f i ω) -
      ∫ z, split p t (fun i => f i z) ∂μ)) μ) :
    Integrable (fun ω => L (full (fun i => f i ω) - ∫ z, full (fun i => f i z) ∂μ)) μ ∧
    risk μ L (fun ω => full (fun i => f i ω)) ≤
      avg (fun p : Part I b => risk μ L (fun ω => split p t (fun i => f i ω))) := by
  let : Nonempty (Part I b) := available hs
  simp_rw [← normalized hb hs t]
  exact riskAvg hL (X := fun p ω => split p t (fun i => f i ω))
    hx hl

/-- With independent identically distributed data use just one partition.
The loss need only be integrable for that partition. -/
theorem convexFixed {S : Type*} [MeasurableSpace S] {O : I → Ω → S}
    (hL : ConvexOn ℝ Set.univ L) (hb : ∀ c, 0 < b c) (hs : ∑ c, b c = Fintype.card I)
    (p : Part I b) (t : Fin m ↪ B)
    (ho : iIndepFun O μ) (hi : ∀ i j, IdentDistrib (O i) (O j) μ μ)
    {h : (Fin m → S) → ℝ} (hm : Measurable h)
    (hx : Integrable (fun ω => statistic p t h (fun i => O i ω)) μ)
    (hl : Integrable (fun ω => L (statistic p t h (fun i => O i ω) -
      ∫ z, statistic p t h (fun i => O i z) ∂μ)) μ) :
    let U := fun ω => full (fun i : Fin m ↪ I => h (fun j => O (i j) ω))
    Integrable (fun ω => L (U ω - ∫ z, U z ∂μ)) μ ∧
    risk μ L U ≤
      risk μ L (fun ω => statistic p t h (fun i => O i ω)) := by
  let : Nonempty (Part I b) := ⟨p⟩
  let X (q : Part I b) (ω : Ω) := statistic q t h (fun i => O i ω)
  let Y (q : Part I b) (ω : Ω) := L (X q ω - ∫ z, X q z ∂μ)
  let f (i : Fin m ↪ I) (ω : Ω) := h (fun j => O (i j) ω)
  have law (q : Part I b) : IdentDistrib (X q) (X p) μ μ := split_law q p t ho hi hm
  have cont : Continuous L := continuousOn_univ.mp (hL.continuousOn isOpen_univ)
  have dist (q : Part I b) : IdentDistrib (Y q) (Y p) μ μ := by
    dsimp only [Y]
    rw [(law q).integral_eq]
    exact (law q).comp (u := fun x => L (x - ∫ z, X p z ∂μ))
      (cont.measurable.comp (measurable_id.sub measurable_const))
  have hy (q : Part I b) : Integrable (Y q) μ := (dist q).integrable_iff.mpr hl
  have hX (q : Part I b) : Integrable (X q) μ := (law q).integrable_iff.mpr hx
  have he := convexSplit hL hb hs t (f := f) hX hy
  refine ⟨he.1, he.2.trans ?_⟩
  change avg (fun q => ∫ z, Y q z ∂μ) ≤ ∫ z, Y p z ∂μ
  simp_rw [fun q => (dist q).integral_eq, avg_const]
  exact le_rfl

section Convex
variable {P : Type*} [Fintype P] [Nonempty P] {L : ℝ → ℝ} {X : P → Ω → ℝ}

def center (μ : Measure Ω) (Y : Ω → ℝ) (ω : Ω) := Y ω - ∫ z, Y z ∂μ

omit [IsProbabilityMeasure μ] [Nonempty P] in
private theorem centerAvg (h : ∀ p, Integrable (X p) μ) (ω : Ω) :
    center μ (fun y => avg fun p => X p y) ω = avg fun p => center μ (X p) ω := by
  unfold center
  rw [integral_avg h]
  simp only [avg, Finset.sum_sub_distrib, sub_div]

/-- An integrable affine minorant controls every negative part, even if the
positive part has infinite integral. -/
theorem minorant (hL : ConvexOn ℝ Set.univ L) :
    ∃ c d : ℝ, ∀ x, c * x + d ≤ L x := by
  obtain ⟨c,d,hd⟩ := hL.exists_affine_le_real isClosed_univ
    (hL.continuousOn isOpen_univ).lowerSemicontinuousOn
  exact ⟨c,d,fun x => hd x (Set.mem_univ _)⟩

/-- Subtracting an affine minorant changes all the centered expectations by
the same constant. The remaining integrals can take the value infinity. -/
theorem extendedCentered (hL : ConvexOn ℝ Set.univ L) (h : ∀ p, Integrable (X p) μ)
    (c d : ℝ) (hd : ∀ x, c * x + d ≤ L x) :
    let G := fun x => L x - (c * x + d)
    let U := fun y => avg fun p => X p y
    (∫⁻ ω, ENNReal.ofReal (G (center μ U ω)) ∂μ) ≤
      (∑ p, ∫⁻ ω, ENNReal.ofReal (G (center μ (X p) ω)) ∂μ) / Fintype.card P := by
  intro G U
  have hg (x) : 0 ≤ G x := sub_nonneg.mpr (hd x)
  have hc : Continuous L := continuousOn_univ.mp (hL.continuousOn isOpen_univ)
  have cg : Continuous G := hc.sub ((continuous_const.mul continuous_id).add continuous_const)
  let Y (p : P) (ω : Ω) := G (center μ (X p) ω)
  have hm (p : P) : AEMeasurable (fun ω => ENNReal.ofReal (Y p ω)) μ :=
    (cg.comp_aestronglyMeasurable ((h p).sub (integrable_const
      (∫ z, X p z ∂μ))).aestronglyMeasurable).aemeasurable.ennreal_ofReal
  have hj (ω) : G (center μ U ω) ≤ avg fun p => Y p ω := by
    let x := fun p => center μ (X p) ω
    have he : avg (fun p => Y p ω) = avg (fun p => L (x p)) - (c * avg x + d) := by
      change avg (fun p => L (x p) - (c * x p + d)) = _
      have hd' := avg_const (A := P) d
      simp only [avg, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        sub_div, add_div, mul_div_assoc] at hd' ⊢
      rw [hd']
    rw [he, show center μ U ω = avg x from centerAvg h ω]
    exact sub_le_sub (jensenAvg hL x) le_rfl
  calc
    _ ≤ ∫⁻ ω, (∑ p, ENNReal.ofReal (Y p ω)) * (Fintype.card P : ENNReal)⁻¹ ∂μ := by
      apply lintegral_mono
      intro ω
      apply (ENNReal.ofReal_le_ofReal (hj ω)).trans_eq
      unfold avg
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (Finset.sum_nonneg fun p _ => hg _),
        ENNReal.ofReal_sum_of_nonneg (fun p _ => hg _), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_natCast]
    _ = _ := by
      rw [lintegral_mul_const' _ _ (by simp [Fintype.card_ne_zero]), lintegral_finsetSum' _ (fun i _ => hm i),
        div_eq_mul_inv]

end Convex

/-- Each centered statistic subtracts exactly the same mean d. -/
theorem affine_integral {Y : Ω → ℝ} (h : Integrable Y μ) (c d : ℝ) :
    (∫ ω, c * center μ Y ω + d ∂μ) = d := by
  have hi : Integrable (center μ Y) μ := h.sub (integrable_const _)
  rw [integral_add (hi.const_mul c) (integrable_const d), integral_const_mul]
  unfold center
  rw [integral_sub h (integrable_const _)]
  simp

/-- No moment assumption on L(X). Center each split separately. Subtract
the same affine function before taking the nonnegative extended integrals. -/
theorem convexSplitExtended (hb : ∀ c, 0 < b c) (hs : ∑ c, b c = Fintype.card I)
    (t : Fin m ↪ B) {f : (Fin m ↪ I) → Ω → ℝ}
    (hx : ∀ p : Part I b, Integrable (fun ω => split p t (fun i => f i ω)) μ)
    (hL : ConvexOn ℝ Set.univ L) :
    ∃ c d : ℝ, (∀ x, c*x+d ≤ L x) ∧
    let H := fun x => ENNReal.ofReal (L x - (c*x+d))
    let U := fun ω => full (fun i => f i ω)
    (∫⁻ ω, H (center μ U ω) ∂μ) ≤
      (∑ p : Part I b, ∫⁻ ω, H (center μ (fun z => split p t (fun i => f i z)) ω) ∂μ) /
        Fintype.card (Part I b) := by
  let : Nonempty (Part I b) := available hs
  have e : (fun ω => full (fun i => f i ω)) =
      fun ω => avg (fun p : Part I b => split p t (fun i => f i ω)) :=
    funext fun ω => (normalized hb hs t _).symm
  obtain ⟨c,d,hd⟩ := minorant hL
  refine ⟨c,d,hd,?_⟩
  rw [e]
  exact extendedCentered hL (X := fun p ω => split p t (fun i => f i ω))
    hx c d hd

/-- With a common kernel and i.i.d. inputs it suffices that the statistic
for one fixed partition be integrable. Its centered loss may have infinite mean. -/
theorem convexFixedExtended {S : Type*} [MeasurableSpace S] {O : I → Ω → S}
    (hL : ConvexOn ℝ Set.univ L) (hb : ∀ c, 0 < b c) (hs : ∑ c, b c = Fintype.card I)
    (p : Part I b) (t : Fin m ↪ B)
    (ho : iIndepFun O μ) (hi : ∀ i j, IdentDistrib (O i) (O j) μ μ)
    {h : (Fin m → S) → ℝ} (hm : Measurable h)
    (hx : Integrable (fun ω => statistic p t h (fun i => O i ω)) μ) :
    ∃ c d : ℝ, (∀ x, c*x+d ≤ L x) ∧
    let H := fun x => ENNReal.ofReal (L x - (c*x+d))
    let U := fun ω => full (fun i : Fin m ↪ I => h (fun j => O (i j) ω))
    (∫⁻ ω, H (center μ U ω) ∂μ) ≤
      ∫⁻ ω, H (center μ (fun z => statistic p t h (fun i => O i z)) ω) ∂μ := by
  let : Nonempty (Part I b) := ⟨p⟩
  let X (q : Part I b) (ω : Ω) := statistic q t h (fun i => O i ω)
  have law (q : Part I b) : IdentDistrib (X q) (X p) μ μ := split_law q p t ho hi hm
  obtain ⟨c,d,hd,hle⟩ := convexSplitExtended hb hs t (f := fun i ω => h (fun j => O (i j) ω))
    (fun q => (law q).integrable_iff.mpr hx) hL
  refine ⟨c,d,hd,?_⟩
  intro H U
  have hc : Continuous L := continuousOn_univ.mp (hL.continuousOn isOpen_univ)
  have hH : Measurable H :=
    (hc.measurable.sub ((measurable_const.mul measurable_id).add measurable_const)).ennreal_ofReal
  have eq (q) : (∫⁻ ω, H (center μ (X q) ω) ∂μ) = ∫⁻ ω, H (center μ (X p) ω) ∂μ := by
    unfold center
    rw [(law q).integral_eq]
    exact ((law q).comp (u := fun x => H (x - ∫ z, X p z ∂μ))
      (hH.comp (measurable_id.sub_const _))).lintegral_eq
  refine le_trans hle ?_
  change (∑ q, ∫⁻ ω, H (center μ (X q) ω) ∂μ) / (Fintype.card (Part I b) : ℝ≥0∞) ≤
    ∫⁻ ω, H (center μ (X p) ω) ∂μ
  simp_rw [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, ENNReal.mul_div_cancel_right (by simp [Fintype.card_ne_zero]) (by simp)]

end SomeBounds.Decoupling.FixedPartition
