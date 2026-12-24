module

public import Mathlib
public import SomeBounds.Inference.InferenceSlutsky

/-!
# Predicting the peak gain and the fitted cost

The reference peak is t and the reference cost is u. An upper bound at
all radii and a single trial value control both. The expected offset uses
a fixed budget. The sample offset permits a data-dependent budget and an
approximate fit.

These are the comparison steps of Theorem 2.1 in David A. Hirshberg,
*A Trivial Generalization of Chatterjee’s Offset Method*. Verification
of the envelopes in a particular statistical model is separate.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology InferenceToolkit
namespace SomeBounds.MEstimation.Prediction

/-! ## Peak and radius bounds -/

section

variable {f : ℝ → ℝ} {t u δ d ε r : ℝ}

/-- Keep the quadratic gap uniformly, including outside bounded intervals. -/
theorem absorb (hu : 0 ≤ u) (hδ : 0 ≤ δ)
    (upper : f r ≤ t - (r - √u)^2 + δ * (t + r^2)) :
    f r ≤ t + δ * (t + 2*u) - (1 - 2*δ) * (r - √u)^2 := by
  have rad : r^2 ≤ 2*(r - √u)^2 + 2*u := by
    nlinarith only [Real.sq_sqrt hu, sq_nonneg (r - 2*√u)]
  linarith only [upper, mul_le_mul_of_nonneg_left rad hδ]

/-- A trial at any feasible radius suffices. No optimizer is assumed. -/
theorem peak_and_fit (hu : 0 ≤ u) (hδ : 0 ≤ δ) (small : δ ≤ 1/4)
    (upper : ∀ x ≥ 0, f x ≤ t - (x - √u)^2 + δ * (t + x^2))
    (trial : ∃ y ≥ 0, t - d ≤ f y) :
    t - d ≤ sSup (f '' Ici 0) ∧ sSup (f '' Ici 0) ≤ t + δ*(t + 2*u) ∧
    ∀ x ≥ 0, ∀ e : ℝ, sSup (f '' Ici 0) - e ≤ f x →
      (x - √u)^2 ≤ 2*(d + e + δ*(t + 2*u)) := by
  obtain ⟨y, hy, good⟩ := trial
  have mem : f y ∈ f '' Ici 0 := ⟨y, hy, rfl⟩
  have gap (x : ℝ) (hx : 0 ≤ x) :
      f x + (x - √u)^2/2 ≤ t + δ*(t + 2*u) := by
    have h := mul_nonneg (show 0 ≤ 1/2 - 2*δ by linarith only [small]) (sq_nonneg (x - √u))
    linarith only [h, absorb hu hδ (upper x hx)]
  have ub : ∀ z ∈ f '' Ici 0, z ≤ t + δ*(t + 2*u) := by
    rintro _ ⟨x, hx, rfl⟩
    linarith only [gap x hx, sq_nonneg (x - √u)]
  have lo := good.trans (le_csSup ⟨_, ub⟩ mem)
  refine ⟨lo, csSup_le ⟨_, mem⟩ ub, ?_⟩
  intro x hx e he
  linarith only [gap x hx, lo, he]

/-- The expected offset need only be continuous at positive radii. -/
theorem attained (hu : 0 < u) (hδ : 0 ≤ δ) (small : δ ≤ 1/4)
    (upper : ∀ x ≥ 0, f x ≤ t - (x - √u)^2 + δ * (t + x^2))
    (trial : t - d ≤ f (√u)) (slack : 8 * (d + δ*(t + 2*u)) < u)
    (cont : ContinuousOn f (Ioi 0)) :
    ∃ x ∈ Icc (√u/2) (3*√u/2), ∀ y ≥ 0, f y ≤ f x := by
  have pos := Real.sqrt_pos.2 hu
  have mid : √u ∈ Icc (√u/2) (3*√u/2) := ⟨by linarith, by linarith⟩
  have sub : Icc (√u/2) (3*√u/2) ⊆ Ioi (0 : ℝ) :=
    fun _ h => lt_of_lt_of_le (half_pos pos) h.1
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_, mid⟩ (cont.mono sub)
  refine ⟨x,hx,?_⟩
  intro y hy
  by_cases inside : y ∈ Icc (√u/2) (3*√u/2)
  · exact hmax inside
  have far : u ≤ 4*(y - √u)^2 := by
    simp only [mem_Icc, not_and, not_le] at inside
    rcases lt_or_ge y (√u/2) with h|h
    · nlinarith only [Real.sq_sqrt hu.le,
        mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 3*√u/2 - y by linarith)]
    · nlinarith only [Real.sq_sqrt hu.le,
        mul_nonneg (sub_nonneg.mpr (inside h).le) (sub_nonneg.mpr h)]
  have penalty := mul_nonneg (show 0 ≤ 1/2 - 2*δ by linarith only [small]) (sq_nonneg (y - √u))
  exact le_trans (by linarith only [far, penalty, slack, trial, absorb hu.le hδ (upper y hy)] :
    f y ≤ f (√u)) (hmax mid)

/-- Convert the radius estimate to the relative squared budget used in the paper. -/
theorem relative_cost (hu : 0 < u) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (gap : (r - √u)^2 ≤ c^2*u) : |r^2/u - 1| ≤ 3*c := by
  have hs := Real.sq_sqrt hu.le
  have width : |r - √u| ≤ c*√u := by
    have h : |r - √u|^2 ≤ (c * √u)^2 := by rw [sq_abs, mul_pow, hs]; exact gap
    exact le_of_sq_le_sq h (by positivity)
  obtain ⟨a,b⟩ := abs_le.mp width
  have lo := mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg u)
  have hi := mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg u)
  have cu := mul_nonneg hc.le hu.le
  have ccu : c^2*u ≤ c*u := by nlinarith only [mul_le_mul_of_nonneg_right hc1 cu]
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hu, div_le_iff₀ hu]
  constructor
  · linarith only [sq_nonneg (r - √u), lo, hs, congrArg (c * ·) hs, cu]
  · linarith only [gap, hi, hs, congrArg (c * ·) hs, ccu]

/-- Without variation, compare the fit with zero and absorb half its cost. -/
theorem no_variation {C B L : ℝ} (hC : 0 ≤ C) (hδ : δ ≤ 1/4)
    (score : B ≤ L * √C + δ*C + d) (fit : -ε ≤ B-C) :
    C ≤ 2*(L^2 + d + ε) ∧ -ε ≤ B-C ∧ B-C ≤ L^2 + d := by
  have half : B - C/2 ≤ L^2 + d := by
    linarith only [score, Real.sq_sqrt hC, sq_nonneg (L - √C/2),
      mul_le_mul_of_nonneg_right hδ hC]
  exact ⟨by linarith only [fit,half], fit, by linarith only [half,hC]⟩

end

/-! ## Relative errors and limits -/

section

/-- Joint bounds on the supremum, the gain and the relative cost.
The two inequalities on g allow inexact fits and slack in the chosen budget. -/
theorem close_to_peak {f : ℝ → ℝ} {t u δ d e c g r : ℝ}
    (hu : 0 < u) (ut : u ≤ t) (hc : 0 < c) (hc1 : c ≤ 1)
    (hδ : 0 ≤ δ) (small : δ ≤ 1/4) (hd : 0 ≤ d) (he : 0 ≤ e)
    (slack : 2*(d + e + δ*(t + 2*u)) ≤ c^2*u)
    (upper : ∀ x ≥ 0, f x ≤ t - (x - √u)^2 + δ * (t + x^2))
    (trial : ∃ y ≥ 0, t - d ≤ f y)
    (hr : 0 ≤ r) (fit : sSup (f '' Ici 0) - e ≤ g) (feas : g ≤ f r) :
    |sSup (f '' Ici 0)/t - 1| ≤ c ∧ |g/t - 1| ≤ c ∧ |r^2/u - 1| ≤ 3*c := by
  have ht := hu.trans_le ut
  obtain ⟨lo,hi,rad⟩ := peak_and_fit hu.le hδ small upper trial
  have upg : g ≤ t + δ*(t + 2*u) := by
    have h := mul_nonneg (show 0 ≤ 1 - 2*δ by linarith only [small]) (sq_nonneg (r - √u))
    linarith only [absorb hu.le hδ (upper r hr), h, feas]
  have uct : c^2*u ≤ c*t :=
    (mul_le_mul_of_nonneg_right (show c^2 ≤ c by nlinarith) hu.le).trans
      (mul_le_mul_of_nonneg_left ut hc.le)
  have h0 : 0 ≤ δ*(t + 2*u) := by positivity
  have close (z : ℝ) (lower : t - d - e ≤ z) (higher : z ≤ t + δ*(t + 2*u)) :
      |z/t - 1| ≤ c := by
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ ht, div_le_iff₀ ht]
    constructor <;> linarith only [slack, uct, h0, hd, he, lower, higher]
  exact ⟨close _ (by linarith only [lo, he]) hi, close _ (by linarith only [lo, fit]) upg,
    relative_cost hu hc hc1 ((rad r hr e (fit.trans feas)).trans slack)⟩

/-- Each event is stated in terms of the uniform upper estimate, the
trial value and the optimizer tolerance. It may fail on exceptional samples. -/
def Bounds (f : ℝ → ℝ) (t u g r c : ℝ) : Prop :=
  ∃ δ d e : ℝ, 0 ≤ δ ∧ δ ≤ 1/4 ∧ 0 ≤ d ∧ 0 ≤ e ∧
    2*(d + e + δ*(t + 2*u)) ≤ c^2*u ∧
    (∀ x ≥ 0, f x ≤ t - (x - √u)^2 + δ * (t + x^2)) ∧
    (∃ y ≥ 0, t - d ≤ f y) ∧ 0 ≤ r ∧ sSup (f '' Ici 0) - e ≤ g ∧ g ≤ f r

/-- Sample limits given the profile bound and a trial value.
The law and sample space may change in every row. -/
theorem sample_limits {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (f : (n : ℕ) → Ω n → ℝ → ℝ) (t u : ℕ → ℝ) (g r : (n : ℕ) → Ω n → ℝ)
    (scale : ∀ᶠ n in atTop, 0 < u n ∧ u n ≤ t n)
    (high : ∀ c : ℝ, 0 < c → c ≤ 1 → Tendsto
      (fun n => (P n).real {ω | ¬Bounds (f n ω) (t n) (u n) (g n ω) (r n ω) c})
      atTop (𝓝 0)) :
    VanishesInProbability P atTop (fun n ω => sSup (f n ω '' Ici 0)/t n - 1) ∧
    VanishesInProbability P atTop (fun n ω => g n ω/t n - 1) ∧
    VanishesInProbability P atTop (fun n ω => (r n ω)^2/u n - 1) := by
  have helper (X : (n : ℕ) → Ω n → ℝ)
      (dom : ∀ n ω, ∀ c : ℝ,
        |sSup (f n ω '' Ici 0)/t n - 1| ≤ c →
        |g n ω/t n - 1| ≤ c → |(r n ω)^2/u n - 1| ≤ 3*c → |X n ω| ≤ 3*c) :
      VanishesInProbability P atTop X := by
    intro ε hε
    let c := min (ε/4) 1
    have pos : 0 < c := lt_min (by positivity) one_pos
    have tiny : 3*c < ε := by linarith only [show c ≤ ε/4 from min_le_left _ _, hε]
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
        (high c pos (min_le_right _ _))
    filter_upwards [scale] with n hn
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω h
    obtain ⟨δ,d,e,hd,sm,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
    obtain ⟨a,b,k⟩ := close_to_peak hn.1 hn.2 pos (min_le_right _ _) hd sm h1 h2 h3 h4 h5 h6 h7 h8
    exact (not_lt_of_ge (show ε ≤ ‖X n ω‖ from hω))
      (by rw [Real.norm_eq_abs]; exact (dom n ω c a b k).trans_lt tiny)
  refine ⟨helper _ ?_,helper _ ?_,helper _ ?_⟩
  · intro n ω c h _ _
    exact h.trans (by linarith [abs_nonneg (sSup (f n ω '' Ici 0)/t n - 1)])
  · intro n ω c _ h _
    exact h.trans (by linarith [abs_nonneg (g n ω/t n - 1)])
  · exact fun _ _ _ _ _ h => h

/-- All maximizers of the expected offset obey the same bound. -/
theorem expected_limits (f : ℕ → ℝ → ℝ) (t u δ d : ℕ → ℝ)
    (est : ∀ᶠ n in atTop, 0 < u n ∧ u n ≤ t n ∧ 0 ≤ δ n ∧ δ n ≤ 1/4 ∧ 0 ≤ d n ∧
      (∀ x ≥ 0, f n x ≤ t n - (x - √(u n))^2 + δ n * (t n + x^2)) ∧
      t n - d n ≤ f n (√(u n)) ∧ ContinuousOn (f n) (Ioi 0))
    (err : Tendsto (fun n => (d n + δ n*(t n + 2*u n))/u n) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, ∃ x ≥ 0, ∀ y ≥ 0, f n y ≤ f n x) ∧
    Tendsto (fun n => sSup (f n '' Ici 0)/t n) atTop (𝓝 1) ∧
    ∀ r : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ r n ∧ ∀ y ≥ 0, f n y ≤ f n (r n)) →
      Tendsto (fun n => (r n)^2/u n) atTop (𝓝 1) := by
  have exists_max : ∀ᶠ n in atTop, ∃ x ≥ 0, ∀ y ≥ 0, f n y ≤ f n x := by
    filter_upwards [est, err.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with n h hn
    obtain ⟨hu,_,hδ,sm,_,up,trial,cont⟩ := h
    obtain ⟨x,hx,hm⟩ := attained hu hδ sm up trial
      (by linarith only [(div_lt_iff₀ hu).mp hn]) cont
    exact ⟨x, le_trans (by positivity) hx.1, hm⟩
  have both (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x ≥ 0, (∀ y ≥ 0, f n y ≤ f n x) →
      dist (sSup (f n '' Ici 0)/t n) 1 < ε ∧ dist (x^2/u n) 1 < ε := by
    let c := min (ε/4) 1
    have pos : 0 < c := lt_min (by positivity) one_pos
    have hc : c ≤ ε/4 := min_le_left _ _
    filter_upwards [est, err.eventually (gt_mem_nhds (show 0 < c^2/2 by positivity))] with n h hn
    intro x hx mx
    obtain ⟨hu,ut,hδ,sm,hd,up,trial,_⟩ := h
    have hsup : sSup (f n '' Ici 0) ≤ f n x := by
      have ne : (f n '' Ici 0).Nonempty := ⟨f n x, x, hx, rfl⟩
      apply csSup_le ne
      rintro _ ⟨y,hy,rfl⟩
      exact mx y hy
    have hsl : 2*(d n + 0 + δ n*(t n + 2*u n)) ≤ c^2*u n := by
      linarith only [(div_lt_iff₀ hu).mp hn]
    obtain ⟨p,_,q⟩ := close_to_peak hu ut pos (min_le_right _ _) hδ sm hd le_rfl hsl up
      ⟨_,Real.sqrt_nonneg _,trial⟩ hx (by simpa using hsup : sSup (f n '' Ici 0) - 0 ≤ f n x) le_rfl
    rw [Real.dist_eq, Real.dist_eq]
    exact ⟨by linarith only [hc,hε,p], by linarith only [hc,hε,q]⟩
  refine ⟨exists_max, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    filter_upwards [exists_max,both ε hε] with n hn h
    obtain ⟨x,hx,mx⟩ := hn
    exact (h x hx mx).1
  · intro r hr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hr,both ε hε] with n hn h
    exact (h (r n) hn.1 hn.2).2

end

/-! ## A trial at a fixed budget -/

section

noncomputable def profile {E : Type*} (G U : E → ℝ) (r : ℝ) :=
  sSup (G '' {x | U x ≤ r^2}) - r^2

/-- The real-valued localization inequalities used at the fitted cost.
A finite optimization error itself supplies all required upper bounds. -/
theorem optimizer {E : Type*} (G U : E → ℝ) (o x : E) {e : ℝ}
    (origin : U o = 0) (pos : ∀ y, 0 ≤ U y)
    (fit : ∀ y, G y-U y ≤ G x-U x+e) :
    sSup (profile G U '' Ici 0) - e ≤ G x-U x ∧
    ∀ y, G y-U y ≤ profile G U (√(U y)) := by
  have ub (z : ℝ) : ∀ w ∈ G '' {v | U v ≤ z}, w ≤ G x-U x+e+z := by
    rintro _ ⟨v,hv,rfl⟩
    linarith only [fit v,show U v ≤ z from hv]
  constructor
  · apply sub_le_iff_le_add.mpr
    have ne : (profile G U '' Ici 0).Nonempty := ⟨profile G U 0,0,show (0:ℝ) ≤ 0 from le_rfl,rfl⟩
    apply csSup_le ne
    rintro _ ⟨r,_,rfl⟩
    apply sub_le_iff_le_add.mpr
    have no : (G '' {v | U v ≤ r^2}).Nonempty := ⟨G o,o,origin.le.trans (sq_nonneg _),rfl⟩
    exact csSup_le no (ub (r^2))
  · intro y
    unfold profile
    rw [Real.sq_sqrt (pos y)]
    exact sub_le_sub (le_csSup ⟨_,ub (U y)⟩ ⟨y,show U y ≤ U y from le_rfl,rfl⟩) le_rfl

/-- Put the optimization error, trial displacement and the uniform
offset envelope into the event used for the sample conclusions. -/
theorem sample_event {E : Type*} (G U : E → ℝ) (o x y : E) {e d t u δ c : ℝ}
    (origin : U o = 0) (pos : ∀ v, 0 ≤ U v) (fit : ∀ v, G v-U v ≤ G x-U x+e)
    (trial : t-d ≤ G y-U y)
    (hδ : 0 ≤ δ) (small : δ ≤ 1/4) (hd : 0 ≤ d) (he : 0 ≤ e)
    (slack : 2*(d+e+δ*(t+2*u)) ≤ c^2*u)
    (env : ∀ r ≥ 0, profile G U r ≤ t-(r-√u)^2+δ*(t+r^2)) :
    Bounds (profile G U) t u (G x-U x) (√(U x)) c := by
  obtain ⟨lo,up⟩ := optimizer G U o x origin pos fit
  exact ⟨δ,d,e,hδ,small,hd,he,slack,env,⟨_,Real.sqrt_nonneg _,trial.trans (up y)⟩,
    Real.sqrt_nonneg _,lo,up x⟩

/-- For the expected offset one may shrink by a deterministic fraction
on a good event. No uniform integrability of the random trial is needed. -/
theorem fixed_budget {Ω E : Type*} [MeasurableSpace Ω] [SMul ℝ E]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : Ω → E → ℝ) (U : E → ℝ)
    (o : E) (trial : Ω → E) {t u c : ℝ} (hu : 0 ≤ u) (ut : u ≤ t)
    (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (zero : U o = 0) (gain0 : ∀ ω, G ω o = 0)
    (cost : ∀ x, U ((1-c) • x) ≤ (1-c)*U x)
    (gain : ∀ ω x, (1-c)*G ω x ≤ G ω ((1-c) • x))
    (A : Set Ω) (ma : MeasurableSet A) (prob : 1-c ≤ P.real A)
    (good : ∀ ω ∈ A, U (trial ω) ≤ (1+c)*u ∧ (1-c)*(t+u) ≤ G ω (trial ω))
    (finite : ∀ ω, BddAbove (G ω '' {x | U x ≤ u}))
    (integ : Integrable (fun ω => sSup (G ω '' {x | U x ≤ u})) P) :
    t - 6*c*t ≤ (∫ ω, sSup (G ω '' {x | U x ≤ u}) ∂P) - u := by
  let F := fun ω => sSup (G ω '' {x | U x ≤ u})
  have nonneg (ω : Ω) : 0 ≤ F ω := by
    rw [← gain0 ω]
    exact le_csSup (finite ω) ⟨o,zero.le.trans hu,rfl⟩
  have p := sub_nonneg.mpr hc1
  have hp (ω : Ω) (hω : ω ∈ A) : (1-c)^2*(t+u) ≤ F ω := by
    obtain ⟨h,k⟩ := good ω hω
    have valid : U ((1-c) • trial ω) ≤ u := by
      have z := mul_le_mul_of_nonneg_left h p
      linarith only [cost (trial ω),z,mul_nonneg (sq_nonneg c) hu]
    have use := (gain ω (trial ω)).trans
      (le_csSup (finite ω) ⟨_,valid,rfl⟩)
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left k p] :
      (1-c)^2*(t+u) ≤ (1-c)*G ω (trial ω)) use
  have i := setIntegral_mono_on (integrableOn_const (μ := P) (s := A)
    (C := (1-c)^2*(t+u))) integ.integrableOn ma hp
  rw [setIntegral_const,smul_eq_mul] at i
  have j := i.trans (setIntegral_le_integral integ (ae_of_all _ nonneg))
  have ht := hu.trans ut
  have loss : 1-3*c ≤ (1-c)^3 := by linarith only [mul_nonneg (sq_nonneg c) (show 0 ≤ 3-c by linarith only [hc1])]
  have goodprob := mul_le_mul_of_nonneg_right prob (show 0 ≤ (1-c)^2*(t+u) by positivity)
  linarith only [j,goodprob,mul_le_mul_of_nonneg_right loss (add_nonneg ht hu),
    mul_le_mul_of_nonneg_left ut hc]

end

/-! ## Sample and expected upper bounds -/

section

/-- The tangent at u replaces the random square root by an affine
function of the quadratic budget. This works for both S and T. -/
theorem tangent {f a M k u r : ℝ}
    (ha : 0 ≤ a) (hu : 0 < u) (hr : 0 ≤ r)
    (env : f ≤ M - (r-√a)^2 + k*r^2) :
    f ≤ M - (r-√u)^2 + (r/√u-1)*(a-u) + k*r^2 := by
  have pu := Real.sqrt_pos.mpr hu
  have z := sq_nonneg (√a-√u)
  rw [sub_sq,Real.sq_sqrt ha,Real.sq_sqrt hu.le] at z
  have h : 2*r*√a ≤ (r/√u)*(a+u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ pu]
    linarith only [mul_nonneg hr z]
  have id : r*√u = (r/√u)*u := by
    calc
      _ = r/√u*√u*√u := by rw [div_mul_cancel₀ _ pu.ne']
      _ = _ := by rw [mul_assoc,← sq,Real.sq_sqrt hu.le]
  linarith only [env,h,id,Real.sq_sqrt ha,Real.sq_sqrt hu.le]

/-- At a population budget integrate the tangent. No integrability of a
randomly chosen maximizing displacement or of its square root is used. -/
theorem integrated_upper {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → ℝ → ℝ) (M a k : Ω → ℝ)
    {t u δ : ℝ} (hu : 0 < u) (ha : ∀ᵐ ω ∂P, 0 ≤ a ω)
    (fi : ∀ r ≥ 0, Integrable (fun ω => F ω r) P)
    (mi : Integrable M P) (ai : Integrable a P) (ki : Integrable k P)
    (tm : ∫ ω, M ω ∂P = t) (ua : ∫ ω, a ω ∂P = u) (dk : ∫ ω, k ω ∂P ≤ δ)
    (env : ∀ r ≥ 0, ∀ᵐ ω ∂P, F ω r ≤ M ω - (r-√(a ω))^2 + k ω*r^2) :
    ∀ r ≥ 0, (∫ ω, F ω r ∂P) ≤ t-(r-√u)^2+δ*r^2 := by
  intro r hr
  have x : Integrable (fun ω => M ω - (r-√u)^2) P := mi.sub (integrable_const _)
  have y : Integrable (fun ω => (r/√u-1)*(a ω-u)) P :=
    (ai.sub (integrable_const u)).const_mul (r/√u-1)
  have xy : Integrable (fun ω => M ω - (r-√u)^2 + (r/√u-1)*(a ω-u)) P := x.add y
  have z := ki.mul_const (r^2)
  have h : ∀ᵐ ω ∂P, F ω r ≤ M ω - (r-√u)^2 + (r/√u-1)*(a ω-u) + k ω*r^2 := by
    filter_upwards [ha,env r hr] with ω hω e
    exact tangent hω hu hr e
  refine (integral_mono_ae (fi r hr) (xy.add z) h).trans ?_
  change (∫ ω, M ω - (r-√u)^2 + (r/√u-1)*(a ω-u) + k ω*r^2 ∂P) ≤ _
  rw [integral_add xy z, integral_add x y, integral_sub mi (integrable_const _),
    integral_const_mul, integral_sub ai (integrable_const _), integral_mul_const,tm,ua]
  simp only [integral_const,probReal_univ,one_smul,sub_self,mul_zero,add_zero]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right dk (sq_nonneg r))

/-- Converting the two relative cost estimates to a uniform sample
envelope avoids optimizing separately at each radius. -/
theorem sample_upper {f M a k u t c r : ℝ}
    (ha : 0 ≤ a) (hu : 0 < u) (ut : u ≤ t) (hr : 0 ≤ r)
    (hc : 0 ≤ c) (ma : M ≤ t+c*t) (ac : |a-u| ≤ c*u) (kc : k ≤ c)
    (env : f ≤ M - (r-√a)^2 + k*r^2) :
    f ≤ t - (r-√u)^2 + 3*c*(t+r^2) := by
  have pu := Real.sqrt_pos.mpr hu
  have id : r/√u*u = r*√u := by
    calc
      _ = r/√u*(√u*√u) := by rw [← sq, Real.sq_sqrt hu.le]
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ pu.ne']
  have aux : (r/√u)*(a-u) ≤ c*(r*√u) := by
    rw [← id]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp ac).2 (div_nonneg hr pu.le)]
  have sqr := sq_nonneg (r-√u)
  rw [sub_sq,Real.sq_sqrt hu.le] at sqr
  linarith only [tangent ha hu hr env, ma, aux, (abs_le.mp ac).1,
    mul_le_mul_of_nonneg_right kc (sq_nonneg r), mul_nonneg hc sqr,
    mul_le_mul_of_nonneg_left ut hc, mul_nonneg hc (sq_nonneg r), mul_nonneg hc hu.le]

/-- For an approximate fit x, the single quadratic trial v supplies
both the high value and the upper bound needed by sample_limits. -/
theorem quadratic_event {E : Type*} (G U : E → ℝ) (o x v : E)
    {a M k u t c e b : ℝ} (ha : 0 ≤ a) (hu : 0 < u) (ut : u ≤ t)
    (hc : 0 ≤ c) (small : 3*c ≤ 1/4) (mc : |M-t| ≤ c*t) (ac : |a-u| ≤ c*u)
    (kc : k ≤ c) (val : G v = M+a) (cost : U v ≤ (1+c)*a)
    (env : ∀ r ≥ 0, profile G U r ≤ M-(r-√a)^2+k*r^2)
    (origin : U o = 0) (pos : ∀ y, 0 ≤ U y) (he : 0 ≤ e)
    (fit : ∀ y, G y-U y ≤ G x-U x+e) (slack : 24*c*t+2*e ≤ b^2*u) :
    Bounds (profile G U) t u (G x-U x) (√(U x)) b := by
  have ht := hu.trans_le ut
  have ma : M ≤ t+c*t := by linarith only [(abs_le.mp mc).2]
  have ad : a ≤ 2*t := by
    linarith only [(abs_le.mp ac).2,mul_le_mul_of_nonneg_right (show c ≤ 1 by linarith only [small]) hu.le,ut]
  have hit : t-3*c*t ≤ G v-U v := by
    linarith only [val,cost,(abs_le.mp mc).1,mul_le_mul_of_nonneg_left ad hc]
  refine sample_event G U o x v origin pos fit hit (by positivity : 0 ≤ 3*c)
    small (by positivity) he ?_ ?_
  · linarith only [slack,mul_le_mul_of_nonneg_left ut hc]
  · intro r hr
    exact sample_upper ha hu ut hr hc ma ac kc (env r hr)

end

end SomeBounds.MEstimation.Prediction
