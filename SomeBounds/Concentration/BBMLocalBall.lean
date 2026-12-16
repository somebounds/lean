module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.DSlope

/-!
# Local empirical second moments

Let `Z` be the supremum over the local ball of the sums of squares. Swapping
observations with an independent sample and contracting squares one sign at
a time bounds its mean by `n * (v + 4*b*rad)`. Deleting one observation lowers
`Z` by at most `b²`, and the decreases sum to at most `Z`. An entropy inequality
turns these two facts into an upper tail bound.
-/

@[expose] public noncomputable section

open MeasureTheory Finset

namespace BBMLocalBall
variable {X : Type*} [MeasurableSpace X]

def popSq (P : Measure X) (f : X → ℝ) := ∫ x, (f x)^2 ∂P

def empSq {n : ℕ} (x : Fin n → X) (f : X → ℝ) :=
  (∑ i, (f (x i))^2) / n

def localBall (P : Measure X) (F : Set (X → ℝ)) (v : ℝ) :=
  {f ∈ F | popSq P f ≤ v}

def signSup {n : ℕ} (F : Set (X → ℝ)) (e : Fin n → Bool) (x : Fin n → X) :=
  ⨆ f : F, (∑ i, (if e i then (1:ℝ) else -1) * f.val (x i)) / n

/-- The uniform average over the independent sign cube is taken before the
expectation over the iid observations. -/
def rad (P : Measure X) (n : ℕ) (F : Set (X → ℝ)) : ℝ :=
  ∫ x, (∑ e : Fin n → Bool, signSup F e x) / Fintype.card (Fin n → Bool)
    ∂Measure.pi (fun _ : Fin n => P)

/-- BBM assumes measurability of the empirical-process suprema used throughout
its argument. Include arbitrary finite samples (also the joint ghost sample),
signed linear and squared evaluations, and their population centerings. -/
def BBMMeasurable (P : Measure X) (F : Set (X → ℝ)) (v : ℝ) : Prop :=
  (∀ f ∈ F, Measurable f) ∧
  ∀ (k : ℕ) (a b : Fin k → ℝ) (c d : ℝ), AEMeasurable
    (fun x : Fin k → X => ⨆ f : localBall P F v,
      (∑ i, (a i*f.val (x i) + b i*(f.val (x i))^2)) +
        c*(∫ y, f.val y ∂P) + d*popSq P f.val)
    (Measure.pi fun _ => P)

/-- The local-ball inclusion of Bartlett, Bousquet and Mendelson (2005), Corollary 2.2. -/
def LocalBallBound (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) : Prop :=
  ∀ (F : Set (X → ℝ)) (b v t : ℝ), 0 < n → 0 < b → 0 < t →
    BBMMeasurable P F v → (∀ f ∈ F, ∀ x, |f x| ≤ b) →
    10*b*rad P n (localBall P F v) + 11*b^2*t/n ≤ v →
    (Measure.pi fun _ : Fin n => P).real
      {x | ∃ f ∈ localBall P F v, 2*v < empSq x f} ≤ Real.exp (-t)

open ProbabilityTheory Real Filter Topology

variable {n : ℕ} {P : Measure X} [IsProbabilityMeasure P]

private abbrev law (P : Measure X) (n : ℕ) := Measure.pi fun _ : Fin n => P

private lemma bounded_integrable {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hm : AEMeasurable f μ) {M : ℝ} (hb : ∀ x, |f x| ≤ M) : Integrable f μ :=
  (integrable_const M).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)

private lemma integral_comp_of_preserving {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure X} {g : Ω → X} (hg : MeasurePreserving g μ ν)
    {f : X → ℝ} (hf : Integrable f ν) : (∫ x, f (g x) ∂μ) = ∫ y, f y ∂ν := by
  have hm := hf.aestronglyMeasurable
  rw [← hg.map_eq] at hm
  exact (integral_map hg.measurable.aemeasurable hm).symm.trans (by rw [hg.map_eq])

section Entropy

/-- Averaging over a fresh draw in one coordinate preserves the integral. -/
private lemma resample (i : Fin n) {f : (Fin n → X) → ℝ} (hf : Integrable f (law P n)) :
    (∫ x, f x ∂law P n) = ∫ x, ∫ y, f (Function.update x i y) ∂P ∂law P n := by
  have replace : MeasurePreserving (fun q : (Fin n → X) × X => Function.update q.1 i q.2)
      ((law P n).prod P) (law P n) := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ k =>
      let split := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => P) i
      have drop : MeasurePreserving (fun x => i.removeNth x) (law P (k+1)) (law P k) :=
        measurePreserving_snd.comp split
      convert split.symm.comp (((MeasurePreserving.id P).prod drop).comp
        Measure.measurePreserving_swap) using 1
      ext q j
      change Function.update q.1 i q.2 j = i.insertNth q.2 (i.removeNth q.1) j
      rw [Fin.insertNth_removeNth]
  exact (integral_comp_of_preserving replace hf).symm.trans
    (integral_prod _ (replace.integrable_comp_of_integrable hf))

/-- Average the positive test function over the coordinates in `S`. Each
step costs at most the integral of `C i` because `K i` is independent of
coordinate `i` and the ratio to the coordinate average has mean one. -/
private lemma tensor {F : (Fin n → X) → ℝ} {C K : Fin n → (Fin n → X) → ℝ}
    (iF : Integrable F (law P n)) (iC : ∀ i, Integrable (C i) (law P n))
    (iK : ∀ i, Integrable (K i) (law P n))
    (drop : ∀ i x y, K i (Function.update x i y) = K i x)
    (step : ∀ i x (a b : ℝ), 0 < a → 0 < b →
      F x * log a ≤ F x * log b + C i x + K i x * (a / b) - K i x)
    (S : Finset (Fin n)) {Y : (Fin n → X) → ℝ} {M : ℝ} (mY : Measurable Y)
    (bY : ∀ x, 1 ≤ Y x ∧ Y x ≤ M)
    (dep : ∀ x z, (∀ j ∈ S, x j = z j) → Y x = Y z) :
    (∫ x, F x * log (Y x) ∂law P n) ≤
      (∫ x, F x ∂law P n) * log (∫ x, Y x ∂law P n) +
        ∑ i ∈ S, ∫ x, C i x ∂law P n := by
  induction S using Finset.induction_on generalizing Y with
  | empty =>
    have eq (x) : (∫ z, Y z ∂law P n) = Y x := by
      rw [show Y = fun _ => Y x from funext fun z => dep z x (by simp)]
      simp
    rw [sum_empty, add_zero, ← integral_mul_const]
    exact le_of_eq (integral_congr_ae (ae_of_all _ fun x => by rw [eq x]))
  | @insert i S _ ih =>
    let W := fun x => ∫ y, Y (Function.update x i y) ∂P
    have mW : Measurable W := by
      have hm : Measurable (fun q : (Fin n → X) × X => Y (Function.update q.1 i q.2)) :=
        mY.comp measurable_update'
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have bW (x) : 1 ≤ W x ∧ W x ≤ M := by
      have h (y) := bY (Function.update x i y)
      have int : Integrable (fun y => Y (Function.update x i y)) P :=
        bounded_integrable (mY.comp (measurable_update x)).aemeasurable
          (M := M) fun y => by rw [abs_of_pos (zero_lt_one.trans_le (h y).1)]; exact (h y).2
      constructor
      · simpa using integral_mono (integrable_const (1 : ℝ)) int (fun y => (h y).1)
      · simpa using integral_mono int (integrable_const M) (fun y => (h y).2)
    have depW (x z) (he : ∀ j ∈ S, x j = z j) : W x = W z := by
      refine integral_congr_ae (ae_of_all _ fun y => dep _ _ ?_)
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      · by_cases h : j = i
        · simp [h]
        · simp [h, he j hj]
    have logInt {A : (Fin n → X) → ℝ} (mA : Measurable A)
        (h : ∀ x, 1 ≤ A x ∧ A x ≤ M) : Integrable (fun x => F x * log (A x)) (law P n) :=
      iF.mul_bdd mA.log.aestronglyMeasurable (c := log M) (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.log_nonneg (h x).1)]
        exact log_le_log (zero_lt_one.trans_le (h x).1) (h x).2)
    have iY := bounded_integrable (μ := law P n) mY.aemeasurable (M := M)
      fun x => by rw [abs_of_pos (zero_lt_one.trans_le (bY x).1)]; exact (bY x).2
    have iR : Integrable (fun x => K i x * (Y x / W x)) (law P n) := by
      refine (iK i).mul_bdd (c := M) (mY.div mW).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      have hy := zero_lt_one.trans_le (bY x).1
      have hw := zero_lt_one.trans_le (bW x).1
      rw [Real.norm_of_nonneg (div_pos hy hw).le]
      exact (div_le_self hy.le (bW x).1).trans (bY x).2
    have cancel : (∫ x, K i x * (Y x / W x) ∂law P n) = ∫ x, K i x ∂law P n := by
      rw [resample i iR]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hw (y) : W (Function.update x i y) = W x := by simp [W]
      simp_rw [drop, hw, integral_const_mul, integral_div]
      change K i x * (W x / W x) = _
      rw [div_self (zero_lt_one.trans_le (bW x).1).ne', mul_one]
    have h := integral_mono (logInt mY bY)
      ((((logInt mW bW).add (iC i)).add iR).sub (iK i)) (fun x =>
        step i x _ _ (zero_lt_one.trans_le (bY x).1) (zero_lt_one.trans_le (bW x).1))
    rw [integral_sub' (((logInt mW bW).add (iC i)).add iR) (iK i),
      integral_add' ((logInt mW bW).add (iC i)) iR, integral_add' (logInt mW bW) (iC i),
      cancel, add_sub_cancel_right] at h
    rw [sum_insert ‹i ∉ S›, resample i iY]
    exact h.trans ((add_le_add_left (ih mW bW depW) _).trans_eq (by ring))

/-- The tangent inequality at the two exponential weights bounds the cost
of deleting one coordinate by the squared change of the exponent. -/
private lemma deletion_step {s B z u a b : ℝ} (hs : 0 < s) (hd : 0 ≤ z - u)
    (hb : z - u ≤ B) (ha : 0 < a) (hp : 0 < b) :
    exp (s*z) * log a ≤ exp (s*z) * log b + s^2 * B * ((z-u) * exp (s*z)) +
      exp (s*u) * (a / b) - exp (s*u) := by
  have tangent (x y : ℝ) : exp x * (y - x + 1) ≤ exp y := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
    rwa [← exp_add, add_sub_cancel] at h
  have h := tangent (s*z) (s*u + log a - log b)
  rw [exp_sub, exp_add, exp_log ha, exp_log hp, mul_div_assoc] at h
  have q := mul_le_mul_of_nonneg_right (tangent (s*z) (s*u)) (mul_nonneg hs.le hd)
  have c := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ s^2 * ((z-u) * exp (s*z)) from
      mul_nonneg (sq_nonneg _) (mul_nonneg hd (exp_pos _).le))
  linarith only [h, q, c, tangent (s*u) (s*z)]

private lemma exp_integrable {μ : Measure X} [IsFiniteMeasure μ] {Z : X → ℝ} {M : ℝ}
    (mZ : AEMeasurable Z μ) (bZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ M) (s : ℝ) :
    Integrable (fun x => exp (s * Z x)) μ := by
  refine bounded_integrable (aemeasurable_const.mul mZ).exp (M := exp (|s| * M)) fun x => ?_
  rw [abs_of_pos (exp_pos _), exp_le_exp]
  exact mul_le_mul (le_abs_self _) (bZ x).2 (bZ x).1 (abs_nonneg _)

/-- For a nonnegative statistic `Z`, write `D i` for its value with the
observation `i` deleted. If the losses add up to at most `Z`, the entropy
of its exponential is bounded by a multiple of the derivative of its mgf. -/
private lemma entropy_bound {Z : (Fin n → X) → ℝ} {D : Fin n → (Fin n → X) → ℝ}
    {M B : ℝ} (mZ : AEMeasurable Z (law P n)) (bZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ M)
    (mD : ∀ i, AEMeasurable (D i) (law P n))
    (drop : ∀ i x y, D i (Function.update x i y) = D i x)
    (hd : ∀ i x, 0 ≤ D i x ∧ D i x ≤ Z x ∧ Z x - D i x ≤ B)
    (total : ∀ x, ∑ i, (Z x - D i x) ≤ Z x) (hB : 0 ≤ B) {s : ℝ} (hs : 0 < s) :
    let μ := law P n
    let A := ∫ x, Z x * exp (s * Z x) ∂μ
    s * A ≤ mgf Z μ s * cgf Z μ s + s^2 * B * A := by
  intro μ A
  let F := fun x => exp (s * Z x)
  let K := fun i x => exp (s * D i x)
  let C := fun i x => s^2 * B * ((Z x - D i x) * F x)
  have iF : Integrable F μ := exp_integrable mZ bZ s
  have bF (x) : 1 ≤ F x ∧ F x ≤ exp (s*M) :=
    ⟨one_le_exp (mul_nonneg hs.le (bZ x).1), exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (bZ x).2 hs.le)⟩
  have iK (i) : Integrable (K i) μ :=
    exp_integrable (mD i) (M := M)
      (fun x => ⟨(hd i x).1, (hd i x).2.1.trans (bZ x).2⟩) s
  have iC (i) : Integrable (C i) μ := by
    refine (iF.bdd_mul (mZ.sub (mD i)).aestronglyMeasurable (c := B)
      (ae_of_all _ fun x => ?_)).const_mul _
    rw [Pi.sub_apply, Real.norm_of_nonneg (sub_nonneg.mpr (hd i x).2.1)]
    exact (hd i x).2.2
  have iA : Integrable (fun x => Z x * F x) μ :=
    iF.bdd_mul mZ.aestronglyMeasurable (c := M) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (bZ x).1]; exact (bZ x).2)
  -- Only the test function needs a pointwise measurable version.
  have mF := iF.aemeasurable
  let Y := fun x => max 1 (min (exp (s*M)) (mF.mk F x))
  have mY : Measurable Y := measurable_const.max (measurable_const.min mF.measurable_mk)
  have bY (x) : 1 ≤ Y x ∧ Y x ≤ exp (s*M) :=
    ⟨le_max_left _ _, max_le ((bF x).1.trans (bF x).2) (min_le_left _ _)⟩
  have eq : Y =ᵐ[μ] F := by
    filter_upwards [mF.ae_eq_mk] with x hx
    simp only [Y, ← hx, min_eq_right (bF x).2, max_eq_right (bF x).1]
  have h := tensor iF iC iK (fun i x y => by simp only [K, drop])
    (fun i x a b ha hb => deletion_step hs (sub_nonneg.mpr (hd i x).2.1) (hd i x).2.2 ha hb)
    univ mY bY (fun x z e => congrArg Y (funext fun j => e j (mem_univ j)))
  have lhs : (∫ x, F x * log (Y x) ∂μ) = s * A := by
    unfold A
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [eq] with x hx
    rw [hx, show log (F x) = s * Z x from log_exp _]
    dsimp [F]
    ring
  have cost : (∑ i, ∫ x, C i x ∂μ) ≤ s^2 * B * A := by
    unfold A
    rw [← integral_finsetSum _ (fun i _ => iC i), ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ (fun i _ => iC i))
      (iA.const_mul _) fun x => ?_
    simp only [C, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (total x) (exp_pos _).le)
      (mul_nonneg (sq_nonneg _) hB)
  rw [lhs, integral_congr_ae eq] at h
  exact h.trans (add_le_add le_rfl cost)

/-- For the log mgf `L`, the entropy bound says that `L(s)/s - B L(s)`
is nonincreasing on the positive half-line. Its limit at zero is the mean. -/
private lemma herbst {Z : X → ℝ} {M B : ℝ} (mZ : AEMeasurable Z P)
    (bZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ M)
    (ent : ∀ s : ℝ, 0 < s →
      let A := ∫ x, Z x * exp (s * Z x) ∂P
      s * A ≤ mgf Z P s * cgf Z P s + s^2 * B * A)
    {l : ℝ} (hl : 0 < l) :
    cgf Z P l / l - B * cgf Z P l ≤ ∫ x, Z x ∂P := by
  let A := fun s => ∫ x, Z x * exp (s * Z x) ∂P
  let L := cgf Z P
  let d := fun s => A s / mgf Z P s
  have pos (s) : 0 < mgf Z P s := mgf_pos (exp_integrable mZ bZ s)
  have der (s) : HasDerivAt L (d s) s := by
    have hi : s ∈ interior (integrableExpSet Z P) :=
      mem_interior_iff_mem_nhds.mpr (Eventually.of_forall (exp_integrable mZ bZ))
    exact (hasDerivAt_mgf hi).log (pos s).ne'
  have cont : Continuous (dslope L 0) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    by_cases hs : s = 0
    · subst s
      exact continuousAt_dslope_same.mpr (der 0).differentiableAt
    · exact (continuousAt_dslope_of_ne hs).mpr (der s).continuousAt
  let g := fun s => dslope L 0 s - B * L s
  let g' := fun s => (d s * s - L s * 1) / s^2 - B * d s
  have dg (s) (hs : s ∈ Set.Ioo 0 l) : HasDerivAt g (g' s) s := by
    refine HasDerivAt.sub ?_ ((der s).const_mul B)
    refine ((der s).div (hasDerivAt_id' s) hs.1.ne').congr_of_eventuallyEq ?_
    filter_upwards [dslope_eventuallyEq_slope_of_ne L hs.1.ne'] with t ht
    rw [ht, slope_def_field, show L 0 = 0 from cgf_zero, sub_zero, sub_zero]
    rfl
  have cl : Continuous L := continuous_iff_continuousAt.mpr fun s => (der s).continuousAt
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope g g' hl
    (cont.sub (continuous_const.mul cl)).continuousOn dg
  have dec : g' s ≤ 0 := by
    have sm := pos s
    have sp := hs.1
    unfold g' d L
    field_simp
    linarith only [show s * A s ≤ mgf Z P s * cgf Z P s + s^2 * B * A s from ent s sp]
  have init : g 0 = ∫ x, Z x ∂P := by
    unfold g
    rw [dslope_same, (der 0).deriv, show L 0 = 0 from cgf_zero]
    simp [d, A]
  rw [he, sub_zero, div_le_iff₀ hl, zero_mul, sub_nonpos, init] at dec
  unfold g at dec
  rw [dslope_of_ne _ hl.ne', slope_def_field, show L 0 = 0 from cgf_zero, sub_zero,
    sub_zero] at dec
  exact dec

/-- At `s = 1/(5B)` the log mgf is at most the mean divided by `4B`. -/
private lemma deletion_tail {Z : (Fin n → X) → ℝ} {D : Fin n → (Fin n → X) → ℝ}
    {M B a t : ℝ} (mZ : AEMeasurable Z (law P n)) (bZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ M)
    (mD : ∀ i, AEMeasurable (D i) (law P n))
    (drop : ∀ i x y, D i (Function.update x i y) = D i x)
    (hd : ∀ i x, 0 ≤ D i x ∧ D i x ≤ Z x ∧ Z x - D i x ≤ B)
    (total : ∀ x, ∑ i, (Z x - D i x) ≤ Z x) (hB : 0 < B)
    (hmean : 5 * (∫ x, Z x ∂law P n) + 20 * B * t ≤ 4 * a) :
    (law P n).real {x | a ≤ Z x} ≤ exp (-t) := by
  let l := 1 / (5 * B)
  have hl : 0 < l := by unfold l; positivity
  have h := herbst mZ bZ (fun _ hs => entropy_bound mZ bZ mD drop hd total hB.le hs) hl
  refine (measure_ge_le_exp_cgf a hl.le (exp_integrable mZ bZ l)).trans (exp_le_exp.mpr ?_)
  unfold l at h ⊢
  rw [div_div_eq_mul_div, div_one] at h
  field_simp
  linarith only [h, hmean]

end Entropy

section Signs

variable {H : Type*}

private def sign (e : Bool) : ℝ := if e then 1 else -1

private lemma sign_neg (e : Bool) : sign (!e) = -sign e := by cases e <;> simp [sign]

private lemma sign_abs (e : Bool) : |sign e| = 1 := by cases e <;> simp [sign]

private def score (u : H → Fin n → ℝ) (e : Fin n → Bool) (h : H) :=
  ∑ i, sign (e i) * u h i

private def signed (u : H → Fin n → ℝ) (e : Fin n → Bool) := ⨆ h, score u e h

private lemma score_abs {u : H → Fin n → ℝ} {b : ℝ} (hu : ∀ h i, |u h i| ≤ b)
    (e : Fin n → Bool) (h : H) : |score u e h| ≤ n * b := by
  unfold score
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, b := sum_le_sum fun i _ => by
      rw [abs_mul, sign_abs, one_mul]
      exact hu h i
    _ = _ := by simp

private lemma le_signed {u : H → Fin n → ℝ} {b : ℝ} (hu : ∀ h i, |u h i| ≤ b)
    (e : Fin n → Bool) (h : H) : score u e h ≤ signed u e :=
  le_ciSup (f := score u e) ⟨n*b, Set.forall_mem_range.mpr fun j =>
    (le_abs_self _).trans (score_abs hu e j)⟩ h

private lemma signed_abs [Nonempty H] {u : H → Fin n → ℝ} {b : ℝ}
    (hu : ∀ h i, |u h i| ≤ b) (e : Fin n → Bool) : |signed u e| ≤ n * b := by
  obtain ⟨h⟩ := ‹Nonempty H›
  exact abs_le.mpr ⟨(abs_le.mp (score_abs hu e h)).1.trans (le_signed hu e h),
    ciSup_le fun j => (abs_le.mp (score_abs hu e j)).2⟩

private def flipAt (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  let f := fun (e : Fin n → Bool) => Function.update e i (!e i)
  have hf : Function.Involutive f := by
    intro e
    simp [f, Function.update_idem]
  ⟨f, f, hf, hf⟩

/-- Pair each sign vector with its reflection in coordinate `i`. For any
two indices, choose their order on the right to make the new difference
nonnegative. Taking the two suprema needs no maximizing indices. -/
private lemma contract_coord [Nonempty H] {u w : H → Fin n → ℝ} {B : ℝ}
    (hw : ∀ h j, |w h j| ≤ B) (i : Fin n)
    (same : ∀ h j, j ≠ i → u h j = w h j)
    (dist : ∀ h k, |u h i - u k i| ≤ |w h i - w k i|) :
    ∑ e, signed u e ≤ ∑ e, signed w e := by
  have pair (e : Fin n → Bool) :
      signed u e + signed u (flipAt i e) ≤ signed w e + signed w (flipAt i e) := by
    let R := fun h => ∑ j ∈ univ.erase i, sign (e j) * w h j
    have split (v : H → Fin n → ℝ) (hv : ∀ h j, j ≠ i → v h j = w h j) (h k : H) :
        score v e h + score v (flipAt i e) k =
          R h + R k + sign (e i) * (v h i - v k i) := by
      have rest (a : Fin n → Bool) (j : H) (he : ∀ t, t ≠ i → a t = e t) :
          score v a j = R j + sign (a i) * v j i := by
        unfold score
        rw [← sum_erase_add _ _ (mem_univ i)]
        refine congrArg (· + sign (a i) * v j i) (sum_congr rfl fun t ht => ?_)
        rw [he t (mem_erase.mp ht).1, hv j t (mem_erase.mp ht).1]
      rw [rest e h (fun _ _ => rfl),
        rest (flipAt i e) k (fun _ ht => Function.update_of_ne ht _ _),
        show flipAt i e i = !e i from Function.update_self _ _ _, sign_neg]
      ring
    have right (h k) : R h + R k + sign (e i) * (w h i - w k i) ≤
        signed w e + signed w (flipAt i e) := by
      rw [← split w (fun _ _ _ => rfl)]
      exact add_le_add (le_signed hw e h) (le_signed hw _ k)
    apply le_sub_iff_add_le.mp
    refine ciSup_le fun h => le_sub_iff_add_le.mpr ?_
    rw [add_comm, ← le_sub_iff_add_le]
    refine ciSup_le fun k => le_sub_iff_add_le.mpr ?_
    rw [add_comm, split u same]
    have bound : sign (e i) * (u h i - u k i) ≤ |sign (e i) * (w h i - w k i)| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, sign_abs, one_mul, one_mul]
      exact dist h k
    rcases le_total 0 (sign (e i) * (w h i - w k i)) with hp | hp
    · rw [abs_of_nonneg hp] at bound
      linarith only [bound, right h k]
    · rw [abs_of_nonpos hp] at bound
      linarith only [bound, right k h]
  have h := sum_le_sum (s := univ) fun e _ => pair e
  rw [sum_add_distrib, sum_add_distrib, (flipAt i).sum_comp, (flipAt i).sum_comp] at h
  linarith only [h]

/-- On `[-b,b]`, squaring contracts distances relative to multiplication by
`2b`. Replace one squared coordinate at a time by the linear coordinate. -/
private lemma contract_sq [Nonempty H] {u : H → Fin n → ℝ}
    {b : ℝ} (hb : 0 < b) (hu : ∀ h i, |u h i| ≤ b) :
    (∑ e, signed (fun h i => (u h i)^2) e) ≤ 2*b * ∑ e, signed u e := by
  let w := fun (S : Finset (Fin n)) h i =>
    if i ∈ S then (u h i)^2 else 2*b * u h i
  have bound (S) (h) (i) : |w S h i| ≤ 2*b*b := by
    unfold w
    split
    · rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_le_sq.mpr ((hu h i).trans (le_abs_self b)), sq_nonneg b]
    · rw [abs_mul, abs_of_pos (show 0 < 2*b by positivity)]
      exact mul_le_mul_of_nonneg_left (hu h i) (by positivity)
  have aux (S) : ∑ e, signed (w S) e ≤ ∑ e, signed (w ∅) e := by
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | @insert i S hi ih =>
      refine le_trans (contract_coord (bound S) i ?_ ?_) ih
      · intro h j hj
        simp [w, hj]
      · intro h k
        simp only [w, mem_insert_self, ite_true, hi, ite_false, ← mul_sub, sq_sub_sq,
          abs_mul, abs_of_pos (show 0 < 2*b by positivity)]
        exact mul_le_mul_of_nonneg_right
          ((abs_add_le _ _).trans (by linarith [hu h i, hu k i])) (abs_nonneg _)
  have scale (e) : signed (w ∅) e = 2*b * signed u e := by
    unfold signed
    rw [Real.mul_iSup_of_nonneg (by positivity)]
    congr 1
    funext h
    simp only [score, w, notMem_empty, ite_false, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h := aux univ
  simp only [scale, ← mul_sum, w, mem_univ, ite_true] at h
  exact h

end Signs

section Symmetrization

variable {H : Type*}

private def values (u : H → X → ℝ) (x : Fin n → X) (h : H) (i : Fin n) := u h (x i)

private def maxSum (u : H → X → ℝ) (S : Finset (Fin n)) (x : Fin n → X) :=
  ⨆ h, ∑ i ∈ S, u h (x i)

private def gap (u : H → X → ℝ) (q : (Fin n → X) × (Fin n → X)) :=
  ⨆ h, (∑ i, u h (q.1 i)) - ∑ i, u h (q.2 i)

omit [MeasurableSpace X] in
private lemma sum_abs {u : H → X → ℝ} {b : ℝ} (hu : ∀ h x, |u h x| ≤ b)
    (h : H) (S : Finset (Fin n)) (x : Fin n → X) :
    |∑ i ∈ S, u h (x i)| ≤ S.card * b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := S) (g := fun _ => b) fun i _ => hu h (x i))

omit [MeasurableSpace X] in
private lemma le_maxSum {u : H → X → ℝ} {b : ℝ} (hu : ∀ h x, |u h x| ≤ b)
    (h : H) (S : Finset (Fin n)) (x : Fin n → X) :
    ∑ i ∈ S, u h (x i) ≤ maxSum u S x :=
  le_ciSup (f := fun j => ∑ i ∈ S, u j (x i)) ⟨S.card*b, Set.forall_mem_range.mpr fun j =>
    (abs_le.mp (sum_abs hu j S x)).2⟩ h

omit [MeasurableSpace X] in
private lemma gap_bound {u : H → X → ℝ} {b : ℝ} (hu : ∀ h x, |u h x| ≤ b)
    (h : H) (q : (Fin n → X) × (Fin n → X)) :
    |(∑ i, u h (q.1 i)) - ∑ i, u h (q.2 i)| ≤ 2 * (n*b) := by
  refine (abs_sub _ _).trans ?_
  simpa [two_mul] using add_le_add (sum_abs hu h univ q.1) (sum_abs hu h univ q.2)

omit [MeasurableSpace X] in
private lemma le_gap {u : H → X → ℝ} {b : ℝ} (hu : ∀ h x, |u h x| ≤ b)
    (h : H) (q : (Fin n → X) × (Fin n → X)) :
    (∑ i, u h (q.1 i)) - ∑ i, u h (q.2 i) ≤ gap u q :=
  le_ciSup (f := fun j => (∑ i, u j (q.1 i)) - ∑ i, u j (q.2 i))
    ⟨2*(n*b), Set.forall_mem_range.mpr fun j => (abs_le.mp (gap_bound hu j q)).2⟩ h

/-- Integrate over a second sample before taking the supremum. The exceptional
set of first samples is common to the whole class by integrability of the gap. -/
private lemma ghost [Nonempty H] {u : H → X → ℝ} {b v : ℝ}
    (hu : ∀ h x, |u h x| ≤ b) (mu : ∀ h, Measurable (u h))
    (mean : ∀ h, (∫ y, u h y ∂P) ≤ v)
    (iZ : Integrable (maxSum u univ) (law P n))
    (iG : Integrable (gap u) ((law P n).prod (law P n))) :
    (∫ x, maxSum u univ x ∂law P n) ≤
      n*v + ∫ q, gap u q ∂(law P n).prod (law P n) := by
  let μ := law P n
  rw [integral_prod _ iG]
  have h : (∫ x, maxSum u univ x ∂μ) ≤ ∫ x, (n:ℝ)*v + (∫ y, gap u (x,y) ∂μ) ∂μ := by
    refine integral_mono_ae iZ ((integrable_const _).add iG.integral_prod_left) ?_
    filter_upwards [iG.prod_right_ae] with x hx
    refine ciSup_le fun j => ?_
    have iu := bounded_integrable (μ := P) (mu j).aemeasurable (hu j)
    have each (i : Fin n) : Integrable (fun y : Fin n → X => u j (y i)) μ :=
      (measurePreserving_eval (fun _ => P) i).integrable_comp_of_integrable iu
    have js := integrable_finsetSum univ fun i _ => each i
    have hle := integral_mono ((integrable_const (∑ i, u j (x i))).sub js) hx
      (fun y => le_gap hu j (x,y))
    rw [integral_sub' (integrable_const _) js, integral_const, probReal_univ, one_smul,
      integral_finsetSum _ (fun i _ => each i)] at hle
    have eq (i : Fin n) : (∫ y, u j (y i) ∂μ) = ∫ z, u j z ∂P :=
      integral_comp_eval (μ := fun _ => P) (i := i) iu.aestronglyMeasurable
    simp_rw [eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    change _ ≤ (n:ℝ)*v + ∫ y, gap u (x,y) ∂μ
    linarith only [hle, mul_le_mul_of_nonneg_left (mean j) (Nat.cast_nonneg (α := ℝ) n)]
  rw [integral_add (integrable_const _) iG.integral_prod_left, integral_const,
    probReal_univ, one_smul] at h
  exact h

private def negate : (Fin n → Bool) ≃ (Fin n → Bool) :=
  ⟨(fun e i => !e i), (fun e i => !e i), fun e => by funext i; simp,
    fun e => by funext i; simp⟩

/-- Swapping the two observations wherever the sign is negative preserves
the joint law. The two resulting signed sums can be maximized separately. -/
private lemma swap_bound [Nonempty H] {u : H → X → ℝ} {b : ℝ}
    (hu : ∀ h x, |u h x| ≤ b)
    (iG : Integrable (gap u) ((law P n).prod (law P n)))
    (iS : ∀ e, Integrable (fun x => signed (values u x) e) (law P n))
    (e : Fin n → Bool) :
    (∫ q, gap u q ∂(law P n).prod (law P n)) ≤
      (∫ x, signed (values u x) e ∂law P n) +
      ∫ x, signed (values u x) (negate e) ∂law P n := by
  let μ := law P n
  let ν := (law P n).prod (law P n)
  let pairs := MeasurableEquiv.arrowProdEquivProdArrow X X (Fin n)
  have hp := measurePreserving_arrowProdEquivProdArrow X X (Fin n)
    (fun _ => P) (fun _ => P)
  let swap := fun i (p : X × X) => if e i then p else p.swap
  have hs : MeasurePreserving (fun q i => swap i (q i)) (law (P.prod P) n)
      (law (P.prod P) n) := by
    apply measurePreserving_pi
    intro i
    unfold swap
    cases e i
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  let T := fun q => pairs (fun i => swap i (pairs.symm q i))
  have keep : MeasurePreserving T ν ν := hp.comp (hs.comp hp.symm)
  let A := fun x => signed (values u x) e
  let B := fun x => signed (values u x) (negate e)
  have split (q) : gap u (T q) ≤ A q.1 + B q.2 := by
    refine ciSup_le fun h => ?_
    refine le_trans (b := score (values u q.1) e h + score (values u q.2) (negate e) h)
      (le_of_eq ?_) (add_le_add (le_signed (fun j i => hu j (q.1 i)) e h)
        (le_signed (fun j i => hu j (q.2 i)) (negate e) h))
    unfold score
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change u h (swap i (q.1 i, q.2 i)).1 - u h (swap i (q.1 i, q.2 i)).2 =
      sign (e i) * u h (q.1 i) + sign (!e i) * u h (q.2 i)
    cases he : e i <;> simp [swap, he, sign] <;> ring
  calc
    _ = ∫ q, gap u (T q) ∂ν := (integral_comp_of_preserving keep iG).symm
    _ ≤ ∫ q, A q.1 + B q.2 ∂ν := integral_mono (keep.integrable_comp_of_integrable iG)
      (((iS e).comp_fst μ).add ((iS (negate e)).comp_snd μ)) split
    _ = _ := by
      rw [integral_add ((iS e).comp_fst μ) ((iS (negate e)).comp_snd μ),
        integral_fun_fst A, integral_fun_snd B, probReal_univ, one_smul, one_smul]

/-- Sum the signwise comparison before contracting. -/
private lemma sign_average [Nonempty H] {u : H → X → ℝ} {b : ℝ}
    (hu : ∀ h x, |u h x| ≤ b)
    (iG : Integrable (gap u) ((law P n).prod (law P n)))
    (iS : ∀ e, Integrable (fun x => signed (values u x) e) (law P n)) :
    Fintype.card (Fin n → Bool) * (∫ q, gap u q ∂(law P n).prod (law P n)) ≤
      2 * ∫ x, ∑ e, signed (values u x) e ∂law P n := by
  have h := sum_le_sum (s := univ) fun e _ => swap_bound hu iG iS e
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib,
    negate.sum_comp (fun e => ∫ x, signed (values u x) e ∂law P n), ← two_mul] at h
  rw [integral_finsetSum _ (fun e _ => iS e)]
  exact h

end Symmetrization

section Measurability

variable {F : Set (X → ℝ)} {v : ℝ}

/-- Concatenating two independent samples gives the product law on `2n`
coordinates, the law used by the measurability hypothesis. -/
private lemma append_preserving :
    MeasurePreserving (fun q : (Fin n → X) × (Fin n → X) => Fin.append q.1 q.2)
      ((law P n).prod (law P n)) (law P (n+n)) := by
  have join := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin n => P)
  have reindex := measurePreserving_piCongrLeft (fun _ : Fin (n+n) => P) finSumFinEquiv
  convert reindex.comp join using 1
  funext q i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := n) (n := n)).surjective i
  rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  cases j with
  | inl j => rw [finSumFinEquiv_apply_left, Fin.append_left]; rfl
  | inr j => rw [finSumFinEquiv_apply_right, Fin.append_right]; rfl

private def squares (G : Set (X → ℝ)) (f : G) (x : X) := (f.val x)^2

omit [IsProbabilityMeasure P] in
private lemma measurable_sq_sum (hm : BBMMeasurable P F v) (a : Fin n → ℝ) :
    AEMeasurable (fun x : Fin n → X =>
      ⨆ f, ∑ i, a i * squares (localBall P F v) f (x i)) (law P n) := by
  simpa only [squares, zero_mul, zero_add, add_zero] using hm.2 n (fun _ => 0) a 0 0

omit [IsProbabilityMeasure P] in
private lemma measurable_maxSum (hm : BBMMeasurable P F v) (S : Finset (Fin n)) :
    AEMeasurable (maxSum (squares (localBall P F v)) S) (law P n) := by
  unfold maxSum
  have h := measurable_sq_sum hm (fun i => if i ∈ S then (1:ℝ) else 0)
  simpa only [ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
    univ_inter] using h

private lemma measurable_gap (hm : BBMMeasurable P F v) :
    AEMeasurable (gap (n := n) (squares (localBall P F v))) ((law P n).prod (law P n)) := by
  unfold gap
  let a : Fin (n+n) → ℝ := Fin.append (fun _ : Fin n => 1) (fun _ : Fin n => -1)
  have h := (measurable_sq_sum hm a).comp_quasiMeasurePreserving
    (append_preserving (P := P) (n := n)).quasiMeasurePreserving
  simpa only [Function.comp_def, a, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    one_mul, neg_one_mul, sum_neg_distrib, sub_eq_add_neg] using h

omit [IsProbabilityMeasure P] in
private lemma measurable_sign (hm : BBMMeasurable P F v) (e : Fin n → Bool) :
    AEMeasurable (fun x => signed (values (fun f : localBall P F v => f.val) x) e)
      (law P n) := by
  simpa only [signed, score, values, zero_mul, add_zero] using
    hm.2 n (fun i => sign (e i)) (fun _ => 0) 0 0

end Measurability

section Deletions

variable {H : Type*}

omit [MeasurableSpace X] in
private lemma maxSum_bounds [Nonempty H] {u : H → X → ℝ} {b : ℝ}
    (nonneg : ∀ h x, 0 ≤ u h x) (hu : ∀ h x, |u h x| ≤ b)
    (S : Finset (Fin n)) (x : Fin n → X) :
    0 ≤ maxSum u S x ∧ maxSum u S x ≤ S.card * b :=
  ⟨Real.iSup_nonneg fun h => sum_nonneg fun i _ => nonneg h (x i),
    ciSup_le fun h => (abs_le.mp (sum_abs hu h S x)).2⟩

omit [MeasurableSpace X] in
/-- The sum of the deleted suprema dominates the sum of the deletions of
any one function. Taking the supremum last gives the total loss bound. -/
private lemma total_loss [Nonempty H] {u : H → X → ℝ} {b : ℝ}
    (hn : 0 < n) (hu : ∀ h x, |u h x| ≤ b) (x : Fin n → X) :
    ∑ i, (maxSum u univ x - maxSum u (univ.erase i) x) ≤ maxSum u univ x := by
  have hn' : 0 ≤ (n:ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have lower : ((n:ℝ)-1) * maxSum u univ x ≤ ∑ i, maxSum u (univ.erase i) x := by
    unfold maxSum
    rw [Real.mul_iSup_of_nonneg hn']
    refine ciSup_le fun h => ?_
    have hle := sum_le_sum (s := univ) fun i _ => le_maxSum hu h (univ.erase i) x
    simp_rw [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hle
    rw [sub_mul, one_mul]
    exact hle
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [lower]

private lemma maxSum_tail [Nonempty H] {u : H → X → ℝ} {B a t : ℝ} (hn : 0 < n)
    (hB : 0 < B) (nonneg : ∀ h x, 0 ≤ u h x) (hu : ∀ h x, |u h x| ≤ B)
    (hm : ∀ S, AEMeasurable (maxSum u S) (law P n))
    (hmean : 5 * (∫ x, maxSum u univ x ∂law P n) + 20 * B * t ≤ 4 * a) :
    (law P n).real {x | a ≤ maxSum u univ x} ≤ exp (-t) := by
  let D := fun i : Fin n => maxSum u (univ.erase i)
  have drop (i : Fin n) x y : D i (Function.update x i y) = D i x := by
    unfold D maxSum
    congr 1
    funext h
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  refine deletion_tail (hm univ) (maxSum_bounds nonneg hu univ) (fun i => hm (univ.erase i))
    drop ?_ (total_loss hn hu) hB hmean
  intro i x
  refine ⟨(maxSum_bounds nonneg hu (univ.erase i) x).1, ciSup_le fun h => ?_, ?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
      (fun j _ _ => nonneg h (x j))).trans (le_maxSum hu h univ x)
  · rw [sub_le_iff_le_add, add_comm]
    refine ciSup_le fun h => ?_
    rw [← sum_erase_add _ _ (mem_univ i)]
    exact add_le_add (le_maxSum hu h (univ.erase i) x) (abs_le.mp (hu h (x i))).2

end Deletions

/-- Divide each signed sum by the sample size inside the supremum, as in `rad`. -/
private lemma rad_sum (P : Measure X) (G : Set (X → ℝ)) (hn : 0 < n) :
    (∫ x, ∑ e, signed (values (fun f : G => f.val) x) e ∂law P n) =
      Fintype.card (Fin n → Bool) * (n * rad P n G) := by
  have eq (x : Fin n → X) (e : Fin n → Bool) :
      signSup G e x = signed (values (fun f : G => f.val) x) e / n := by
    unfold signed
    rw [div_eq_mul_inv, Real.iSup_mul_of_nonneg (by positivity)]
    simp only [signSup, score, sign, values, div_eq_mul_inv]
  unfold rad
  simp_rw [eq, ← Finset.sum_div]
  rw [integral_div, integral_div]
  field_simp

omit [MeasurableSpace X] in
private lemma squares_bound {G : Set (X → ℝ)} {b : ℝ}
    (bound : ∀ f : G, ∀ x, |f.val x| ≤ b) (f : G) (x : X) :
    |squares G f x| ≤ b^2 := by
  rw [squares, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr ((bound f x).trans (le_abs_self _))

/-- Symmetrization costs a factor of two and contraction a factor of `2b`. -/
private lemma mean_bound {F : Set (X → ℝ)} {v b : ℝ} [Nonempty (localBall P F v)]
    (hn : 0 < n) (hb : 0 < b) (hm : BBMMeasurable P F v)
    (bound : ∀ f : localBall P F v, ∀ x, |f.val x| ≤ b) :
    (∫ x, maxSum (squares (localBall P F v)) univ x ∂law P n) ≤
      n*v + 4*b*(n * rad P n (localBall P F v)) := by
  let G := localBall P F v
  let u := fun f : G => f.val
  let w := squares G
  let μ := law P n
  have bw : ∀ f x, |w f x| ≤ b^2 := squares_bound bound
  have mw (f : G) : Measurable (w f) := (hm.1 f.val f.property.1).pow_const 2
  have iZ : Integrable (maxSum w univ) μ := by
    refine bounded_integrable (measurable_maxSum hm _) (M := (univ : Finset (Fin n)).card * b^2)
      fun x => ?_
    have h := maxSum_bounds (u := w) (fun f y => sq_nonneg (f.val y)) bw univ x
    rw [abs_of_nonneg h.1]
    exact h.2
  have iG : Integrable (gap w) (μ.prod μ) := by
    refine bounded_integrable (measurable_gap hm) (M := 2*(n*b^2)) fun q => ?_
    obtain ⟨f⟩ := ‹Nonempty (localBall P F v)›
    exact abs_le.mpr ⟨(abs_le.mp (gap_bound bw f q)).1.trans (le_gap bw f q),
      ciSup_le fun j => (abs_le.mp (gap_bound bw j q)).2⟩
  have iS (e) : Integrable (fun x => signed (values w x) e) μ :=
    bounded_integrable (measurable_sq_sum hm (fun i => sign (e i)))
      fun x => signed_abs (fun j i => bw j (x i)) e
  have iL (e) : Integrable (fun x => signed (values u x) e) μ :=
    bounded_integrable (measurable_sign hm e) fun x => signed_abs (fun j i => bound j (x i)) e
  have contracted := integral_mono (integrable_finsetSum univ fun e _ => iS e)
    ((integrable_finsetSum univ fun e _ => iL e).const_mul (2*b))
    (fun x => contract_sq (u := values u x) hb (fun j i => bound j (x i)))
  rw [integral_const_mul, rad_sum P G hn] at contracted
  refine (ghost bw mw (fun f => f.property.2) iZ iG).trans (add_le_add le_rfl ?_)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Fin n → Bool) by positivity)
  exact (sign_average bw iG iS).trans
    ((mul_le_mul_of_nonneg_left contracted zero_le_two).trans_eq (by ring))

/-- With probability at least `1 - exp (-t)`, every function of population
second moment at most `v` in the class has empirical second moment at most
`2*v` under the stated local Rademacher bound. -/
theorem local_ball (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) :
    LocalBallBound P n := by
  intro F b v t hn hb ht hm bound fixed
  let G := localBall P F v
  by_cases hG : G.Nonempty
  · let : Nonempty (localBall P F v) := hG.to_subtype
    have hu (f : G) (x) : |f.val x| ≤ b := bound _ f.property.1 x
    have bw := squares_bound hu
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hv : 0 ≤ v := by
      obtain ⟨f, _, hf⟩ := hG
      exact le_trans (integral_nonneg fun x => sq_nonneg (f x)) hf
    have mean : 5 * (∫ x, maxSum (squares G) univ x ∂law P n) + 20 * b^2 * t ≤
        4 * (2*v*n) := by
      have h := mul_le_mul_of_nonneg_right fixed hn'.le
      rw [add_mul, div_mul_cancel₀ _ hn'.ne'] at h
      linarith only [mean_bound hn hb hm hu, h, mul_nonneg hn'.le hv,
        mul_nonneg (sq_nonneg b) ht.le]
    refine le_trans (measureReal_mono ?_) (maxSum_tail hn (sq_pos_of_pos hb)
      (u := squares G) (fun f x => sq_nonneg (f.val x)) bw (measurable_maxSum hm) mean)
    rintro x ⟨f, hf, high⟩
    exact ((lt_div_iff₀ hn').mp high).le.trans (le_maxSum bw ⟨f,hf⟩ univ x)
  · have empty : localBall P F v = ∅ := Set.not_nonempty_iff_eq_empty.mp hG
    simp [empty, (exp_pos (-t)).le]

end BBMLocalBall
