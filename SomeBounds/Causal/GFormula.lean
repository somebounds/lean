import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.Ring

/-!
# Longitudinal identification under a dynamic regime (Robins, 1986)

Use the *whole history* as the state. H may for example be the disjoint union of
the spaces of prefixes (L₀, A₀, …, Lₜ), with the last covariate replaced by Y
at time K. Thus the terminal history retains the entire trajectory. A functional
may ignore the action coordinates. Histories and actions need no Borel assumptions.
We ask for measurable match events and for versions of observed transition kernels
explicitly, since neither follows for arbitrary measurable spaces.

Time counts completed decisions. W 0 = 1 and W (t+1) includes action t.
Only indices up to K matter. The zero-decision case is included.

For unrestricted predictable weights, bias_factual uses the transition at the
observed action. To use the regime transition in bellman and double_robust,
the candidate must give zero weight to current deviations. For example, with
one fair binary action, Y = A and g = 1, the correct baseline regression is 1.
Constant weight 1 gives score Y with mean 1/2, while the regime mean is 1.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal
namespace RobinsGFormula

variable {Ω H A : Type*} [m : MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace A]

/-- The observed history, action, and counterfactual history are on one unit space.
The regime, conditional match probability, and outcome readout are functions of history. -/
structure Study (Ω H A : Type*) [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace A] where
  X : ℕ → Ω → H
  act : ℕ → Ω → A
  star : ℕ → Ω → H
  g : ℕ → H → A
  π : ℕ → H → ℝ
  Y : H → ℝ
  Q : ℕ → Kernel (H × A) H
  markov : ∀ t, IsMarkovKernel (Q t)
  mX : ∀ t, Measurable (X t)
  ma : ∀ t, Measurable (act t)
  ms : ∀ t, Measurable (star t)
  mg : ∀ t, Measurable (g t)
  mp : ∀ t, Measurable (π t)
  mY : Measurable Y

namespace Study
attribute [instance] markov
variable (S : Study Ω H A) {P : Measure Ω} {K : ℕ}

def post (t : ℕ) (ω : Ω) := (S.X t ω, S.act t ω)
abbrev pre (t : ℕ) := MeasurableSpace.comap (S.X t) inferInstance
abbrev after (t : ℕ) := MeasurableSpace.comap (S.post t) inferInstance
def matchesAt (t : ℕ) := {ω | S.act t ω = S.g t (S.X t ω)}
def D (t : ℕ) : Ω → ℝ := (S.matchesAt t).indicator 1
def p (t : ℕ) (ω : Ω) := S.π t (S.X t ω)
def I (n : ℕ) (ω : Ω) := ∏ t ∈ range n, S.D t ω
def W (n : ℕ) (ω : Ω) := S.I n ω / ∏ t ∈ range n, S.p t ω

def atRisk (t : ℕ) := {ω | S.I t ω ≠ 0}
def joint (t u : ℕ) (ω : Ω) := (S.X t ω, S.star u ω)

/-- On past adherers, the conditional probability of matching action t given
the observed past and potential record is πₜ. The exchange field states this
on measurable sets of the joint history, before any weighting by inverse
propensities. The observed field disintegrates the factual next history. -/
structure Identifies (P : Measure Ω) (K : ℕ) : Prop where
  nested : ∀ t, t < K → S.after t ≤ S.pre (t+1)
  match_meas : ∀ t, t < K → MeasurableSet[S.after t] (S.matchesAt t)
  consistency : ∀ n, n ≤ K → ∀ᵐ ω ∂P, S.I n ω ≠ 0 → S.X n ω = S.star n ω
  positive : ∀ t, t < K → ∀ᵐ ω ∂P, S.I t ω ≠ 0 → 0 < S.p t ω
  exchange : ∀ t, t < K → ∀ u, u ≤ K →
    ((P.restrict (S.atRisk t)).restrict (S.matchesAt t)).map (S.joint t u) =
    ((P.restrict (S.atRisk t)).withDensity (fun ω => ENNReal.ofReal (S.p t ω))).map
      (S.joint t u)
  observed : ∀ t, t < K →
    P.map (fun ω => (S.post t ω, S.X (t+1) ω)) = (P.map (S.post t)) ⊗ₘ S.Q t

theorem mpost (t : ℕ) : Measurable (S.post t) := (S.mX t).prodMk (S.ma t)

theorem pre_le (t : ℕ) : S.pre t ≤ m := (S.mX t).comap_le

theorem pre_after (t : ℕ) : S.pre t ≤ S.after t :=
  (measurable_fst.comp (show Measurable[S.after t] (S.post t) from
    Measurable.of_comap_le le_rfl)).comap_le

theorem mp_pre (t : ℕ) : Measurable[S.pre t] (S.p t) :=
  (S.mp t).comp (Measurable.of_comap_le le_rfl)

@[simp] theorem W_zero (ω : Ω) : S.W 0 ω = 1 := by simp [W, I]

theorem W_succ (t : ℕ) (ω : Ω) :
    S.W (t+1) ω = S.W t ω * (S.D t ω / S.p t ω) := by
  simp only [W, I, prod_range_succ, div_mul_div_comm]

theorem W_vanish {n : ℕ} {ω : Ω} (h : S.I n ω = 0) : S.W n ω = 0 := by
  simp [W, h]

theorem off_regime (t : ℕ) (ω : Ω) (h : S.act t ω ≠ S.g t (S.X t ω)) :
    S.W (t+1) ω = 0 := by
  simp [W_succ, D, matchesAt, h]

variable {S}
namespace Identifies
variable (h : S.Identifies P K)
include h

theorem pre_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) : S.pre i ≤ S.pre j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans ((S.pre_after j).trans (h.nested j hj))

theorem mW {n : ℕ} (hn : n ≤ K) : Measurable[S.pre n] (S.W n) := by
  induction n with
  | zero => simpa only [show S.W 0 = fun _ => 1 from funext S.W_zero] using
      (measurable_const : Measurable[S.pre 0] (fun _ : Ω => (1 : ℝ)))
  | succ t ih =>
    simp only [show S.W (t+1) = fun ω => S.W t ω * (S.D t ω / S.p t ω) from
      funext (S.W_succ t)]
    have a := S.pre_after t
    exact (((ih (by omega)).mono a le_rfl).mul
      ((measurable_const.indicator (h.match_meas t hn)).div
        ((S.mp_pre t).mono a le_rfl))).mono (h.nested t hn) le_rfl

theorem mW_after {t : ℕ} (ht : t < K) : Measurable[S.after t] (S.W (t+1)) := by
  rw [show S.W (t+1) = fun ω => S.W t ω * (S.D t ω / S.p t ω) from funext (S.W_succ t)]
  exact ((h.mW ht.le).mono (S.pre_after t) le_rfl).mul
    ((measurable_const.indicator (h.match_meas t ht)).div
      ((S.mp_pre t).mono (S.pre_after t) le_rfl))

/-- Integrate a test of the two histories against the equal measures. -/
theorem exchange_test {t u : ℕ} (ht : t < K) (hu : u ≤ K) (b : Ω → ℝ)
    (mb : Measurable[S.pre t ⊔ MeasurableSpace.comap (S.star u) inferInstance] b)
    (zero : ∀ ω, S.I t ω = 0 → b ω = 0) :
    ∫ ω, S.D t ω * b ω ∂P = ∫ ω, S.p t ω * b ω ∂P := by
  have mj : Measurable (S.joint t u) := (S.mX t).prodMk (S.ms u)
  have mj' : Measurable[MeasurableSpace.comap (S.joint t u) inferInstance] (S.joint t u) :=
    Measurable.of_comap_le le_rfl
  have mb' : Measurable[MeasurableSpace.comap (S.joint t u) inferInstance] b :=
    mb.mono (sup_le mj'.fst.comap_le mj'.snd.comap_le) le_rfl
  obtain ⟨B, mB, hB⟩ := mb'.exists_eq_measurable_comp
  have hD : MeasurableSet (S.matchesAt t) := (S.mpost t).comap_le _ (h.match_meas t ht)
  have mp : Measurable (S.p t) := (S.mp_pre t).mono (S.pre_le t) le_rfl
  have cut (a : Ω → ℝ) :
      ∫ ω in S.atRisk t, a ω * b ω ∂P = ∫ ω, a ω * b ω ∂P := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro ω hω
    simp only [atRisk, Set.mem_ofPred_eq, not_not] at hω
    rw [zero ω hω, mul_zero]
  rw [← cut, ← cut (S.p t)]
  have ind : (fun ω => S.D t ω * b ω) = (S.matchesAt t).indicator b := by
    funext ω
    by_cases e : ω ∈ S.matchesAt t <;> simp [D, e]
  rw [ind, integral_indicator hD]
  calc
    _ = ∫ z, B z ∂((P.restrict (S.atRisk t)).restrict (S.matchesAt t)).map (S.joint t u) := by
      rw [integral_map mj.aemeasurable mB.aestronglyMeasurable, hB]; rfl
    _ = _ := by
      rw [h.exchange t ht u hu, integral_map mj.aemeasurable mB.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul mp.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (h.positive t ht)] with ω hp
      by_cases e : S.I t ω = 0
      · have bz : B (S.joint t u ω) = 0 := by
          change (B ∘ S.joint t u) ω = 0
          rw [← hB, zero ω e]
        simp [bz, zero ω e]
      · simp only [ENNReal.toReal_ofReal (hp e).le, smul_eq_mul, hB, Function.comp_apply]

/-- One change of measure works for both predictable tests and potential outcomes. -/
theorem step {t u : ℕ} (ht : t < K) (hu : u ≤ K) {f : Ω → ℝ}
    (hf : Measurable[S.pre t ⊔ MeasurableSpace.comap (S.star u) inferInstance] f) :
    ∫ ω, S.W (t+1) ω * f ω ∂P = ∫ ω, S.W t ω * f ω ∂P := by
  let b := fun ω => S.W t ω / S.p t ω * f ω
  have e := h.exchange_test ht hu b
    ((((h.mW ht.le).div (S.mp_pre t)).mono le_sup_left le_rfl).mul hf)
    (fun ω hω => by simp [b, S.W_vanish hω])
  calc
    _ = ∫ ω, S.D t ω * b ω ∂P := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by dsimp [b]; rw [W_succ]; ring
    _ = _ := e
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h.positive t ht] with ω hp
      by_cases hi : S.I t ω = 0
      · simp [b, S.W_vanish hi]
      · dsimp [b]
        rw [← mul_assoc, mul_div_cancel₀ _ (hp hi).ne']

theorem predictable_step {t : ℕ} (ht : t < K) {f : Ω → ℝ} (hf : Measurable[S.pre t] f) :
    ∫ ω, S.W (t+1) ω * f ω ∂P = ∫ ω, S.W t ω * f ω ∂P :=
  h.step ht ht.le (hf.mono le_sup_left le_rfl)

/-- Weighting identifies the law of each full prefix. -/
theorem ipw {n : ℕ} (hn : n ≤ K) {F : H → ℝ} (hF : Measurable F) :
    ∫ ω, S.W n ω * F (S.X n ω) ∂P = ∫ ω, F (S.star n ω) ∂P := by
  have aux : ∀ j ≤ n, ∫ ω, S.W j ω * F (S.star n ω) ∂P = ∫ ω, F (S.star n ω) ∂P := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      exact (h.step (hj.trans hn) hn (hF.comp (Measurable.of_comap_le le_sup_right))).trans
        (ih (by omega))
  refine Eq.trans ?_ (aux n le_rfl)
  apply integral_congr_ae
  filter_upwards [h.consistency n hn] with ω hc
  by_cases hi : S.I n ω = 0
  · simp [S.W_vanish hi]
  · rw [hc hi]

variable [IsProbabilityMeasure P]

theorem unit_mean {n : ℕ} (hn : n ≤ K) : ∫ ω, S.W n ω ∂P = 1 := by
  simpa using h.ipw hn (measurable_const (a := (1 : ℝ)))

theorem integrable_W {n : ℕ} (hn : n ≤ K) : Integrable (S.W n) P := by
  by_contra bad
  exact zero_ne_one ((integral_undef bad).symm.trans (h.unit_mean hn))

/-- For integrable functionals the IPW equality is an equality of finite expectations.
Testing with 1 + |F| also covers the case when the expectation of |F| is zero. -/
theorem ipw_integrable {n : ℕ} (hn : n ≤ K) {F : H → ℝ} (hF : Measurable F)
    (hi : Integrable (fun ω => F (S.star n ω)) P) :
    Integrable (fun ω => S.W n ω * F (S.X n ω)) P := by
  let G := fun x => (1 : ℝ) + ‖F x‖
  have mg : Measurable G := measurable_const.add hF.norm
  have pos : 0 < ∫ ω, G (S.star n ω) ∂P := by
    have he : (∫ ω, G (S.star n ω) ∂P) = 1 + ∫ ω, ‖F (S.star n ω)‖ ∂P := by
      unfold G
      rw [integral_add (integrable_const _) hi.norm]
      simp
    rw [he]
    exact add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun _ => norm_nonneg _)
  have aux : Integrable (fun ω => S.W n ω * G (S.X n ω)) P := by
    by_contra bad
    rw [← h.ipw hn mg, integral_undef bad] at pos
    exact (lt_irrefl _ pos)
  refine aux.mono (((h.mW hn).mono (S.pre_le n) le_rfl).mul
    (hF.comp (S.mX n))).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  dsimp only [G]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (add_nonneg zero_le_one (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

/-- The filtration just before each decision, including baseline at index zero. -/
def filtration : Filtration (Fin (K+1)) m where
  seq i := S.pre i.val
  mono' := fun _ j hij => h.pre_mono hij (Nat.le_of_lt_succ j.isLt)
  le' i := S.pre_le i.val

theorem martingale : Martingale (fun i : Fin (K+1) => S.W i.val) h.filtration P := by
  refine ⟨fun i => (h.mW (Nat.le_of_lt_succ i.isLt)).stronglyMeasurable, ?_⟩
  intro i j hij
  have hj := Nat.le_of_lt_succ j.isLt
  have hi := Nat.le_trans (show i.val ≤ j.val from hij) hj
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (S.pre_le i.val) (h.integrable_W hj)
    (fun _ _ _ => (h.integrable_W hi).integrableOn) _ (h.mW hi).aestronglyMeasurable
  intro s hs _
  have eq : ∀ n, i.val ≤ n → n ≤ K →
      ∫ ω, S.W n ω * s.indicator (1 : Ω → ℝ) ω ∂P =
      ∫ ω, S.W i.val ω * s.indicator (1 : Ω → ℝ) ω ∂P := by
    intro n hin hn
    induction n, hin using Nat.le_induction with
    | base => rfl
    | succ n hin ih =>
      exact (h.predictable_step hn ((measurable_const.indicator hs).mono
        (h.pre_mono hin (by omega)) le_rfl)).trans (ih (by omega))
  have hs' := S.pre_le i.val s hs
  have cv (n : ℕ) : (fun ω => S.W n ω * s.indicator (1 : Ω → ℝ) ω) = s.indicator (S.W n) := by
    funext ω
    by_cases hw : ω ∈ s <;> simp [hw]
  simpa only [cv, integral_indicator hs'] using (eq j.val hij hj).symm

end Identifies

variable (S)

/-- Evaluate the observed transition at the prescribed action. -/
def regime (t : ℕ) : Kernel H H :=
  (S.Q t).comap (fun x => (x, S.g t x)) (measurable_id.prodMk (S.mg t))

instance (t : ℕ) : IsMarkovKernel (S.regime t) := by unfold regime; infer_instance

def T (t : ℕ) (f : H → ℝ) (x : H) : ℝ := ∫ y, f y ∂S.regime t x

def factual (t : ℕ) (f : H → ℝ) (ω : Ω) : ℝ := ∫ y, f y ∂S.Q t (S.post t ω)

theorem mT {f : H → ℝ} (t : ℕ) (hf : Measurable f) : Measurable (S.T t f) :=
  hf.stronglyMeasurable.integral_kernel.measurable

theorem factual_eq {t : ℕ} {ω : Ω} (e : S.act t ω = S.g t (S.X t ω)) (f : H → ℝ) :
    S.factual t f ω = S.T t f (S.X t ω) := by
  simp only [factual, post, e, T, regime, Kernel.comap_apply]

/-- Append one transition and retain its output, which already contains the past. -/
def gLaw (P : Measure Ω) : ℕ → Measure H
  | 0 => P.map (S.X 0)
  | t+1 => (gLaw P t ⊗ₘ S.regime t).snd

variable {S}
namespace Identifies
variable [IsProbabilityMeasure P] (h : S.Identifies P K)
include h

/-- Disintegrate a weighted next value. Only the product needs to be integrable. -/
theorem project {t : ℕ} (ht : t < K) {b : Ω → ℝ} (hb : Measurable[S.after t] b)
    {f : H → ℝ} (hf : Measurable f)
    (hi : Integrable (fun ω => b ω * f (S.X (t+1) ω)) P) :
    Integrable (fun ω => b ω * S.factual t f ω) P ∧
    ∫ ω, b ω * f (S.X (t+1) ω) ∂P = ∫ ω, b ω * S.factual t f ω ∂P := by
  obtain ⟨a, ha, rfl⟩ := hb.exists_eq_measurable_comp
  let F : (H × A) × H → ℝ := fun z => a z.1 * f z.2
  let z := fun ω => (S.post t ω, S.X (t+1) ω)
  have mz := (S.mpost t).prodMk (S.mX (t+1))
  have mF : Measurable F := (ha.comp measurable_fst).mul (hf.comp measurable_snd)
  have iF : Integrable F ((P.map (S.post t)) ⊗ₘ S.Q t) := by
    rw [← h.observed t ht]
    exact (integrable_map_measure mF.aestronglyMeasurable mz.aemeasurable).2 hi
  let B := fun x => a x * ∫ y, f y ∂S.Q t x
  have mB : Measurable B := ha.mul hf.stronglyMeasurable.integral_kernel.measurable
  have e : (fun x => ∫ y, F (x, y) ∂S.Q t x) = B := by
    funext x
    exact integral_const_mul (a x) f
  constructor
  · have iB : Integrable B (P.map (S.post t)) := by
      rw [← e]
      exact ((Measure.integrable_compProd_iff iF.1).mp iF).2.mono'
        (by rw [e]; exact mB.aestronglyMeasurable)
        (ae_of_all _ fun x => norm_integral_le_integral_norm _)
    exact (integrable_map_measure mB.aestronglyMeasurable (S.mpost t).aemeasurable).mp iB
  · calc
      _ = ∫ x, F x ∂P.map z := (integral_map mz.aemeasurable mF.aestronglyMeasurable).symm
      _ = ∫ x, B x ∂P.map (S.post t) := by
        unfold z
        rw [h.observed t ht, Measure.integral_compProd iF, e]
      _ = _ := integral_map (S.mpost t).aemeasurable mB.aestronglyMeasurable

theorem transition {t : ℕ} (ht : t < K) {f : H → ℝ} (hf : Measurable f)
    (hi : Integrable (fun ω => S.W (t+1) ω * f (S.X (t+1) ω)) P) :
    ∫ ω, f (S.star (t+1) ω) ∂P = ∫ ω, S.T t f (S.star t ω) ∂P := by
  rw [← h.ipw ht hf, ← h.ipw ht.le (S.mT t hf), (h.project ht (h.mW_after ht) hf hi).2,
    ← h.predictable_step (f := fun ω => S.T t f (S.X t ω)) ht ((S.mT t hf).comp (Measurable.of_comap_le le_rfl))]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    by_cases e : S.act t ω = S.g t (S.X t ω)
    · simp only [S.factual_eq e]
    · simp [S.off_regime t ω e]

/-- The full counterfactual law, obtained recursively from observed kernels. -/
theorem g_formula {n : ℕ} (hn : n ≤ K) : P.map (S.star n) = S.gLaw P n := by
  induction n with
  | zero =>
    apply Measure.map_congr
    filter_upwards [h.consistency 0 hn] with ω hc
    exact (hc (by simp [I])).symm
  | succ t ih =>
    rw [gLaw, ← ih (by omega)]
    ext s hs
    let f := s.indicator (1 : H → ℝ)
    have mf : Measurable f := measurable_const.indicator hs
    have bound (x : H) : ‖f x‖ ≤ 1 := by
      by_cases hx : x ∈ s <;> simp [f, hx]
    have iw := (h.integrable_W hn).mul_bdd
      (mf.comp (S.mX (t+1))).aestronglyMeasurable
      (ae_of_all _ fun ω => bound (S.X (t+1) ω))
    have ip : Integrable (fun z : H × H => f z.2) (P.map (S.star t) ⊗ₘ S.regime t) :=
      Integrable.of_bound (mf.comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun z => bound z.2)
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (P.map (S.star (t+1))).real s = _
    rw [← integral_indicator_one hs]
    change (∫ x, f x ∂P.map (S.star (t+1))) = Measure.real _ s
    rw [← integral_indicator_one hs]
    calc
      _ = ∫ ω, f (S.star (t+1) ω) ∂P :=
        integral_map (S.ms (t+1)).aemeasurable mf.aestronglyMeasurable
      _ = ∫ ω, S.T t f (S.star t ω) ∂P := h.transition hn mf iw
      _ = ∫ x, S.T t f x ∂P.map (S.star t) :=
        (integral_map (S.ms t).aemeasurable (S.mT t mf).aestronglyMeasurable).symm
      _ = ∫ z, f z.2 ∂(P.map (S.star t) ⊗ₘ S.regime t) := (Measure.integral_compProd ip).symm
      _ = _ := (integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable).symm

end Identifies

variable (S)

/-- Backward outcome regressions. At K the history includes the observed outcome. -/
def μ (K t : ℕ) : H → ℝ :=
  if t < K then S.T t (μ K (t+1)) else S.Y
termination_by K - t

@[simp] theorem μ_terminal : S.μ K K = S.Y := by rw [μ, ite_eq_right (lt_irrefl K)]

theorem μ_step {t : ℕ} (ht : t < K) : S.μ K t = S.T t (S.μ K (t+1)) := by
  rw [μ, ite_eq_left ht]

theorem mμ {t : ℕ} (ht : t ≤ K) : Measurable (S.μ K t) := by
  induction ht using Nat.decreasingInduction with
  | self => rw [μ_terminal]; exact S.mY
  | of_succ t ht ih => rw [S.μ_step ht]; exact S.mT _ ih

variable [IsProbabilityMeasure P]

instance prob_gLaw (n : ℕ) : IsProbabilityMeasure (S.gLaw P n) := by
  induction n with
  | zero =>
    rw [gLaw]
    exact ⟨by rw [Measure.map_apply (S.mX 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  | succ t ih => rw [gLaw]; infer_instance

theorem law_step (t : ℕ) : S.gLaw P (t+1) = S.regime t ∘ₘ S.gLaw P t := by
  rw [gLaw, Measure.snd_compProd]

/-- Integrability propagates backwards from the outcome under the regime. -/
theorem backward (hi : Integrable S.Y (S.gLaw P K)) {t : ℕ} (ht : t ≤ K) :
    Integrable (S.μ K t) (S.gLaw P t) ∧
    ∫ x, S.μ K t x ∂S.gLaw P t = ∫ x, S.Y x ∂S.gLaw P K := by
  induction ht using Nat.decreasingInduction with
  | self => rw [μ_terminal]; exact ⟨hi, rfl⟩
  | of_succ t ht ih =>
    rw [S.μ_step ht]
    have inext := ih.1
    rw [law_step] at inext
    constructor
    · exact (Measure.integrable_integral_norm_of_integrable_comp inext).mono'
        (S.mT _ (S.mμ ht)).aestronglyMeasurable
        (ae_of_all _ fun x => norm_integral_le_integral_norm _)
    · refine Eq.trans ?_ ih.2
      have ip := (Measure.integrable_compProd_snd_iff inext.1).mpr inext
      rw [gLaw, Measure.snd, integral_map measurable_snd.aemeasurable
        (S.mμ ht).aestronglyMeasurable]
      exact (Measure.integral_compProd ip).symm

variable {S}
namespace Identifies
variable (h : S.Identifies P K)
include h

/-- Bang–Robins stacked regressions identify the counterfactual mean. -/
theorem ice (hi : Integrable (fun ω => S.Y (S.star K ω)) P) :
    ∫ ω, S.μ K 0 (S.X 0 ω) ∂P = ∫ ω, S.Y (S.star K ω) ∂P := by
  have hi' := (integrable_map_measure S.mY.aestronglyMeasurable (S.ms K).aemeasurable).mpr hi
  rw [h.g_formula le_rfl] at hi'
  rw [← integral_map (S.mX 0).aemeasurable (S.mμ (Nat.zero_le K)).aestronglyMeasurable,
    ← integral_map (S.ms K).aemeasurable S.mY.aestronglyMeasurable, h.g_formula le_rfl]
  exact (S.backward hi' (Nat.zero_le K)).2

end Identifies

variable (S) (v : ℕ → Ω → ℝ) (r : ℕ → H → ℝ)

/-- The candidate weight v t is known after action t and before the next covariate.
It has the same time index as W (t+1). -/
def score (K : ℕ) (ω : Ω) : ℝ :=
  r 0 (S.X 0 ω) + ∑ t ∈ range K, v t ω * (r (t+1) (S.X (t+1) ω) - r t (S.X t ω))

/-- Moment conditions for separating the four products in a score increment. -/
structure Admissible (P : Measure Ω) (K : ℕ) : Prop where
  predictable : ∀ t, t < K → Measurable[S.after t] (v t)
  measurable : ∀ t, t ≤ K → Measurable (r t)
  terminal : r K = S.Y
  baseline : Integrable (fun ω => r 0 (S.X 0 ω)) P
  moments : ∀ t, t < K → ∀ b, b = v t ∨ b = S.W (t+1) →
    Integrable (fun ω => b ω * r (t+1) (S.X (t+1) ω)) P ∧
    Integrable (fun ω => b ω * r t (S.X t ω)) P

/-- Arbitrary values on the matching action, zero on the other actions. -/
def Supported (P : Measure Ω) (K : ℕ) : Prop :=
  ∀ t, t < K → ∀ᵐ ω ∂P, S.act t ω ≠ S.g t (S.X t ω) → v t ω = 0

variable {S v r}
namespace Identifies
variable (h : S.Identifies P K) (c : S.Admissible v r P K)
include h c

private theorem increment {t : ℕ} (ht : t < K) :
    (∫ ω, v t ω * (r (t+1) (S.X (t+1) ω) - r t (S.X t ω)) ∂P) =
      ((∫ ω, S.W (t+1) ω * r (t+1) (S.X (t+1) ω) ∂P) -
       (∫ ω, S.W t ω * r t (S.X t ω) ∂P)) +
      ∫ ω, (v t ω - S.W (t+1) ω) * (S.factual t (r (t+1)) ω - r t (S.X t ω)) ∂P := by
  obtain ⟨vn, vc⟩ := c.moments t ht _ (.inl rfl)
  obtain ⟨wn, wc⟩ := c.moments t ht _ (.inr rfl)
  let b := fun ω => v t ω - S.W (t+1) ω
  have bn : Integrable (fun ω => b ω * r (t+1) (S.X (t+1) ω)) P := by
    simp only [b, sub_mul]
    exact vn.sub wn
  have bc : Integrable (fun ω => b ω * r t (S.X t ω)) P := by
    simp only [b, sub_mul]
    exact vc.sub wc
  obtain ⟨bi, be⟩ := h.project ht (b := b) ((c.predictable t ht).sub (h.mW_after ht))
    (c.measurable _ ht) bn
  have e := h.predictable_step ht (f := fun ω => r t (S.X t ω))
    ((c.measurable _ ht.le).comp (Measurable.of_comap_le le_rfl))
  simp only [mul_sub]
  rw [integral_sub vn vc, integral_sub bi bc, ← be, ← e]
  simp only [b, sub_mul]
  rw [integral_sub vn wn, integral_sub vc wc]
  ring

/-- With unrestricted predictable weights the Bellman operator conditions on
the *actual* action. The true weights telescope across visits. -/
theorem bias_factual :
    (∫ ω, S.score v r K ω ∂P) - (∫ ω, S.Y (S.star K ω) ∂P) =
    ∑ t ∈ range K, ∫ ω, (v t ω - S.W (t+1) ω) *
      (S.factual t (r (t+1)) ω - r t (S.X t ω)) ∂P := by
  let B := fun t => ∫ ω, S.W t ω * r t (S.X t ω) ∂P
  have b0 : B 0 = ∫ ω, r 0 (S.X 0 ω) ∂P := by simp [B]
  have bk : B K = ∫ ω, S.Y (S.star K ω) ∂P := by
    unfold B
    rw [c.terminal, h.ipw le_rfl S.mY]
  let inc := fun t ω => v t ω * (r (t+1) (S.X (t+1) ω) - r t (S.X t ω))
  have ii : ∀ t ∈ range K, Integrable (inc t) P := by
    intro t ht
    obtain ⟨vn, vc⟩ := c.moments t (mem_range.mp ht) _ (.inl rfl)
    simp only [inc, mul_sub]
    exact vn.sub vc
  unfold score
  rw [integral_add c.baseline (integrable_finsetSum _ ii), integral_finsetSum _ ii]
  have es := sum_congr (s₁ := range K) rfl
    (fun t ht => h.increment c (mem_range.mp ht))
  unfold inc
  rw [es, sum_add_distrib, sum_range_sub B K, b0, bk]
  ring

/-- Exact regime Bellman identity for all supported candidates, with no model
restriction or positivity requirement on their nonzero values. -/
theorem bellman (hv : S.Supported v P K) :
    (∫ ω, S.score v r K ω ∂P) - (∫ ω, S.Y (S.star K ω) ∂P) =
    ∑ t ∈ range K, ∫ ω, (v t ω - S.W (t+1) ω) *
      (S.T t (r (t+1)) (S.X t ω) - r t (S.X t ω)) ∂P := by
  rw [h.bias_factual c]
  refine sum_congr rfl fun t ht => integral_congr_ae ?_
  filter_upwards [hv t (mem_range.mp ht)] with ω hw
  by_cases e : S.act t ω = S.g t (S.X t ω)
  · simp only [S.factual_eq e]
  · simp [hw e, S.off_regime t ω e]

/-- Equality of regression versions on observed histories transfers to the
conditional integrals for almost every observed history and action. -/
private theorem factual_congr {t : ℕ} (ht : t < K)
    (he : ∀ᵐ ω ∂P, r (t+1) (S.X (t+1) ω) = S.μ K (t+1) (S.X (t+1) ω)) :
    ∀ᵐ ω ∂P, S.factual t (r (t+1)) ω = S.factual t (S.μ K (t+1)) ω := by
  have eq : ∀ᵐ z ∂(P.map (S.post t) ⊗ₘ S.Q t), r (t+1) z.2 = S.μ K (t+1) z.2 := by
    rw [← h.observed t ht]
    exact (ae_map_iff ((S.mpost t).prodMk (S.mX (t+1))).aemeasurable
      (measurableSet_eq_fun ((c.measurable _ ht).comp measurable_snd)
        ((S.mμ ht).comp measurable_snd))).mpr he
  filter_upwards [ae_of_ae_map (S.mpost t).aemeasurable
    (Measure.ae_ae_of_ae_compProd eq)] with ω hw
  exact integral_congr_ae hw

/-- Correct weights or correct regressions suffice. Regression versions need
only agree almost surely at the observed histories. -/
theorem double_robust (hv : S.Supported v P K)
    (correct : (∀ t, t < K → v t =ᵐ[P] S.W (t+1)) ∨
      (∀ t, t ≤ K → ∀ᵐ ω ∂P, r t (S.X t ω) = S.μ K t (S.X t ω))) :
    ∫ ω, S.score v r K ω ∂P = ∫ ω, S.Y (S.star K ω) ∂P := by
  apply sub_eq_zero.mp
  rw [h.bellman c hv]
  apply sum_eq_zero
  intro t ht'
  have ht := mem_range.mp ht'
  rw [← integral_zero Ω ℝ (μ := P)]
  apply integral_congr_ae
  rcases correct with hw | hr
  · filter_upwards [hw t ht] with ω he
    simp [he]
  · filter_upwards [hv t ht, hr t ht.le, h.factual_congr c ht (hr _ ht)] with ω hw hc hn
    by_cases e : S.act t ω = S.g t (S.X t ω)
    · rw [S.factual_eq e, S.factual_eq e] at hn
      simp only [hn, hc, S.μ_step ht, sub_self, mul_zero]
    · simp [hw e, S.off_regime t ω e]

end Identifies

/-! ## Reading the full trajectory from the history state -/

variable {L : Type*} [MeasurableSpace L]

/-- Coordinate projections when H encodes the full histories. A visit projection
reads the prefix and its action from the terminal record. The same projections
read both records. L can itself be a product or a sum of visit-specific spaces. -/
structure Coordinates (S : Study Ω H A) (K : ℕ) (L : Type*) [MeasurableSpace L] where
  cov : Fin K → H → L
  visit : Fin K → H → H × A
  mcov : ∀ i, Measurable (cov i)
  mvisit : ∀ i, Measurable (visit i)
  observed : ∀ i ω, visit i (S.X K ω) = (S.X i ω, S.act i ω)
  potential : ∀ i ω, visit i (S.star K ω) = (S.star i ω, S.g i (S.star i ω))

abbrev Trajectory (K : ℕ) (L A : Type*) := (Fin K → L × A) × ℝ

namespace Coordinates
variable (C : S.Coordinates K L)

def readout (x : H) : Trajectory K L A :=
  (fun i => (C.cov i (C.visit i x).1, (C.visit i x).2), S.Y x)

def actual (ω : Ω) : Trajectory K L A :=
  (fun i => (C.cov i (S.X i ω), S.act i ω), S.Y (S.X K ω))

def underRegime (ω : Ω) : Trajectory K L A :=
  (fun i => (C.cov i (S.star i ω), S.g i (S.star i ω)), S.Y (S.star K ω))

theorem measurable_readout : Measurable C.readout :=
  (measurable_pi_iff.mpr fun i =>
    ((C.mcov i).comp (C.mvisit i).fst).prodMk (C.mvisit i).snd).prodMk S.mY

theorem actual_eq : C.actual = C.readout ∘ S.X K := by
  funext ω
  simp only [actual, Function.comp_apply, readout, C.observed]

theorem potential_eq : C.underRegime = C.readout ∘ S.star K := by
  funext ω
  simp only [underRegime, Function.comp_apply, readout, C.potential]

/-- The g-formula for all K covariate/action pairs and the terminal outcome. -/
theorem trajectory_law (h : S.Identifies P K) :
    P.map C.underRegime = (S.gLaw P K).map C.readout := by
  rw [C.potential_eq, ← h.g_formula le_rfl, Measure.map_map C.measurable_readout (S.ms K)]

/-- In particular F may discard the action coordinates. -/
theorem trajectory_ipw (h : S.Identifies P K) {F : Trajectory K L A → ℝ}
    (hf : Measurable F) (hi : Integrable (fun ω => F (C.underRegime ω)) P) :
    Integrable (fun ω => S.W K ω * F (C.actual ω)) P ∧
    ∫ ω, S.W K ω * F (C.actual ω) ∂P = ∫ ω, F (C.underRegime ω) ∂P := by
  rw [C.potential_eq] at hi
  rw [C.actual_eq, C.potential_eq]
  exact ⟨h.ipw_integrable le_rfl (hf.comp C.measurable_readout) hi,
    h.ipw le_rfl (hf.comp C.measurable_readout)⟩

end Coordinates
end Study
end RobinsGFormula
