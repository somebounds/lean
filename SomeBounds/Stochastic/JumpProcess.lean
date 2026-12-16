import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Kernel.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Cadlag

noncomputable section

/-! # Finite-activity marked jumps and continuous-time Bellman identities

Time is real. The path outside the observation window is extended constantly.
The calculus for the exponential weight needs just pathwise integrability.
Bounded stochastic intensities are specified by
testing the compensator on predictable marks, including localization to earlier
events. All expectations below are Bochner integrals.

* `Path.stieltjes` and `likelihood_product` give the finite-activity chain
  and product formulas. The jump sum includes the right endpoint.
* `JumpLaw` tests first moments and the observed sum of squared marks.
  `JumpLaw.pqv`, `JumpLaw.dynkin_martingale` and `JumpLaw.weighted_isometry`
  give the predictable bracket, martingale and transform identities.
* `ExitLaw.doleans` normalizes the likelihood. `CAR` is a separate assumption
  on the trajectory σ-algebra. `CAR.marginal_riesz` identifies the state ratio.
* `dr_error`, `ExitLaw.orthogonality`, `JumpLaw.bellman_drift`, `JumpLaw.inverse`
  and `variance_domination` give the Bellman identities. `matched_drift` and
  `marginalized_pairing` connect observed, target and projected pairings.

The filtration uses nonnegative real time stopped by `clock` at T. The event
τ > T encodes survival throughout. The normalized visit measure is implemented
as a Lebesgue integral plus a separate terminal term, divided by T+1.
-/

open MeasureTheory Set Filter
open scoped NNReal

namespace JumpProcess

variable {S Ω : Type*} {T : ℝ}

/-- A finite step path. On each gap (a,b) the state immediately after a
is the state immediately before b. Null marks are allowed. -/
structure Path (S : Type*) (T : ℝ) where
  times : Finset ℝ
  window : ∀ t ∈ times, t ∈ Ioc 0 T
  post : ℝ → S
  pre : ℝ → S
  off : ∀ t ∉ times, post t = pre t
  gap : ∀ a b : ℝ, a < b → (∀ u ∈ times, u ∉ Ioo a b) → pre b = post a

namespace Path

variable (X : Path S T)

def τ (j : Fin X.times.card) : ℝ := X.times.orderIsoOfFin rfl j

theorem ordered : StrictMono X.τ :=
  fun _ _ h => (X.times.orderIsoOfFin rfl).strictMono h

theorem τ_mem (j : Fin X.times.card) : X.τ j ∈ Ioc 0 T :=
  X.window _ (X.times.orderIsoOfFin rfl j).property

def upto (t : ℝ) := X.times.filter (· ≤ t)

@[simp] theorem mem_upto {s t : ℝ} : s ∈ X.upto t ↔ s ∈ X.times ∧ s ≤ t :=
  Finset.mem_filter

@[simp] theorem upto_T : X.upto T = X.times :=
  Finset.filter_true_of_mem fun s hs => (X.window s hs).2

@[simp] theorem upto_zero : X.upto 0 = ∅ := by
  ext s
  simp only [mem_upto, Finset.notMem_empty, iff_false, not_and]
  exact fun hs => not_le.mpr (X.window s hs).1

def inc (φ : ℝ → S → ℝ) (s : ℝ) := φ s (X.post s) - φ s (X.pre s)

def dt (φ : ℝ → S → ℝ) (s : ℝ) := deriv (fun u => φ u (X.pre s)) s

end Path

/-- The induction uses the first jump, with the right endpoint in the sum.
Both integrability and the formula propagate through the same split. -/
private theorem stitch (D : Finset ℝ) (H d J : ℝ → ℝ)
    (localRule : ∀ a b, 0 ≤ a → a < b → b ≤ T → (∀ u ∈ D, u ∉ Ioo a b) →
      IntegrableOn d (Ioc a b) ∧ H b - H a = (∫ s in Ioc a b, d s) + J b)
    (off : ∀ u ∉ D, J u = 0)
    (F : Finset ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hf : ∀ u, u ∈ F ↔ u ∈ D ∧ u ∈ Ioc a b) :
    IntegrableOn d (Ioc a b) ∧ H b - H a = (∫ s in Ioc a b, d s) + ∑ u ∈ F, J u := by
  induction F using Finset.induction_on_min generalizing a with
  | empty =>
    rcases hab.eq_or_lt with rfl | h
    · simp
    have he : ∀ u ∈ D, u ∉ Ioc a b := fun u hu h' =>
      Finset.notMem_empty u ((hf u).mpr ⟨hu, h'⟩)
    obtain ⟨hi, eq⟩ := localRule a b ha h hb fun u hu h' => he u hu (Ioo_subset_Ioc_self h')
    rw [off b (fun h' => he b h' ⟨h, le_rfl⟩), Finset.sum_empty] at *
    exact ⟨hi, eq⟩
  | insert c F hc ih =>
    obtain ⟨_, hac, hcb⟩ := (hf c).mp (Finset.mem_insert_self _ _)
    have gap : ∀ u ∈ D, u ∉ Ioo a c := by
      intro u hu h
      have hm := (hf u).mpr ⟨hu, h.1, h.2.le.trans hcb⟩
      rcases Finset.mem_insert.mp hm with e | m
      · exact h.2.ne e
      · exact (hc u m).asymm h.2
    obtain ⟨hi, e⟩ := localRule a c ha hac (hcb.trans hb) gap
    obtain ⟨hj, f⟩ := ih c (ha.trans hac.le) hcb (by
      intro u
      constructor
      · intro h
        obtain ⟨hd, _, hub⟩ := (hf u).mp (Finset.mem_insert_of_mem h)
        exact ⟨hd, hc u h, hub⟩
      · rintro ⟨hd, hcu, hub⟩
        exact (Finset.mem_insert.mp ((hf u).mpr ⟨hd, hac.trans hcu, hub⟩)).resolve_left hcu.ne')
    have dis : Disjoint (Ioc a c) (Ioc c b) :=
      Set.disjoint_left.mpr fun _ h k => k.1.not_ge h.2
    rw [← Ioc_union_Ioc_eq_Ioc hac.le hcb, setIntegral_union dis measurableSet_Ioc hi hj,
      Finset.sum_insert (fun h => (hc c h).false)]
    exact ⟨integrableOn_union.mpr ⟨hi, hj⟩, by linarith⟩

/-- An absolutely continuous time dependence can be used on every gap. -/
theorem Path.chain (X : Path S T) {φ d : ℝ → S → ℝ}
    (hφ : ∀ x a b, 0 ≤ a → a < b → b ≤ T →
      IntegrableOn (fun s => d s x) (Ioc a b) ∧
      φ b x - φ a x = ∫ s in Ioc a b, d s x)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    IntegrableOn (fun s => d s (X.pre s)) (Ioc 0 t) ∧
    φ t (X.post t) - φ 0 (X.post 0) =
      (∫ s in Ioc 0 t, d s (X.pre s)) + ∑ s ∈ X.upto t, X.inc φ s := by
  apply stitch (T := T) X.times (fun s => φ s (X.post s)) _ _ _ _ _ _ _ le_rfl ht htT
  · intro u
    rw [Path.mem_upto]
    exact ⟨fun h => ⟨h.1, (X.window u h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · intro a b ha hab hb gap
    have he : EqOn (fun s => d s (X.post a)) (fun s => d s (X.pre s)) (Ioc a b) := by
      intro s hs
      dsimp
      rw [X.gap a s hs.1 (fun u hu h => gap u hu ⟨h.1, h.2.trans_le hs.2⟩)]
    obtain ⟨hi, eq⟩ := hφ (X.post a) a b ha hab hb
    refine ⟨hi.congr_fun he measurableSet_Ioc, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioc he, ← eq, Path.inc, X.gap a b hab gap]
    ring
  · intro u hu
    simp [Path.inc, X.off u hu]

theorem Path.stieltjes (X : Path S T) {φ : ℝ → S → ℝ}
    (h : ∀ x, ContDiff ℝ 1 (fun s => φ s x)) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    IntegrableOn (X.dt φ) (Ioc 0 t) ∧
    φ t (X.post t) - φ 0 (X.post 0) =
      (∫ s in Ioc 0 t, X.dt φ s) + ∑ s ∈ X.upto t, X.inc φ s := by
  apply X.chain (d := fun s x => deriv (fun u => φ u x) s) _ ht htT
  intro x a b _ hab _
  have ac := ((h x).contDiffOn (s := uIcc a b)).absolutelyContinuousOnInterval
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp ac.intervalIntegrable_deriv,
    by rw [← intervalIntegral.integral_of_le hab.le]; exact ac.integral_deriv_eq_sub.symm⟩

theorem Path.telescoping (X : Path S T) (hT : 0 ≤ T) {φ : ℝ → S → ℝ}
    (h : ∀ x, ContDiff ℝ 1 (fun s => φ s x)) :
    φ T (X.post T) - φ 0 (X.post 0) =
      (∫ s in Ioc 0 T, deriv (fun u => φ u (X.pre s)) s) +
      ∑ j : Fin X.times.card, (φ (X.τ j) (X.post (X.τ j)) - φ (X.τ j) (X.pre (X.τ j))) := by
  have he := (X.stieltjes h hT le_rfl).2
  rw [Path.upto_T, ← Finset.sum_coe_sort, ← Equiv.sum_comp (X.times.orderIsoOfFin rfl).toEquiv] at he
  exact he

/-- No simultaneous jumps, hence no jump covariation. -/
theorem product (X Y : Path ℝ T) (hT : 0 ≤ T) (dis : Disjoint X.times Y.times) :
    X.post T * Y.post T - X.post 0 * Y.post 0 =
      (∑ s ∈ X.times, Y.pre s * (X.post s - X.pre s)) +
      ∑ s ∈ Y.times, X.pre s * (Y.post s - Y.pre s) := by
  let J := fun s => X.post s * Y.post s - X.pre s * Y.pre s
  have e := (stitch (T := T) (X.times ∪ Y.times) (fun s => X.post s * Y.post s)
    (fun _ => 0) J (by
      intro a b _ hab _ gap
      have x := X.gap a b hab (fun u h => gap u (Finset.mem_union_left _ h))
      have y := Y.gap a b hab (fun u h => gap u (Finset.mem_union_right _ h))
      simp [J, x, y]) (by
      intro u hu
      simp only [Finset.mem_union, not_or] at hu
      simp [J, X.off u hu.1, Y.off u hu.2])
    (X.times ∪ Y.times) 0 T le_rfl hT le_rfl (by
      intro u
      exact ⟨fun h => ⟨h, (Finset.mem_union.mp h).elim (X.window u) (Y.window u)⟩, And.left⟩)).2
  rw [integral_zero, zero_add, Finset.sum_union dis] at e
  rw [e]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    unfold J
    rw [Y.off s (Finset.disjoint_left.mp dis hs)]
    ring
  · refine Finset.sum_congr rfl fun s hs => ?_
    unfold J
    rw [X.off s (Finset.disjoint_right.mp dis hs)]
    ring

def risk (τ s : ℝ) : ℝ := if s ≤ τ then 1 else 0
def alive (τ s : ℝ) : ℝ := if s < τ then 1 else 0
def growth (l : ℝ → ℝ) (t : ℝ) := Real.exp (∫ s in (0 : ℝ)..t, l s)
def weight (τ : ℝ) (l : ℝ → ℝ) (t : ℝ) := alive τ t * growth l t

@[simp] theorem growth_zero (l : ℝ → ℝ) : growth l 0 = 1 := by simp [growth]

theorem growth_ac {l : ℝ → ℝ} (hl : IntervalIntegrable l volume 0 T) :
    AbsolutelyContinuousOnInterval (growth l) 0 T := by
  have ac := hl.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  obtain ⟨C, h⟩ := ac.exists_bound
  obtain ⟨_, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn
    (s := Icc (-C) C) |>.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (fun s hs =>
    abs_le.mp (by simpa only [Real.norm_eq_abs] using h s hs)) ac

theorem growth_deriv {l : ℝ → ℝ} (hl : IntervalIntegrable l volume 0 T) :
    ∀ᵐ s, s ∈ uIcc 0 T → HasDerivAt (growth l) (growth l s * l s) s := by
  filter_upwards [hl.ae_hasDerivAt_integral] with s hs hu
  exact (hs hu 0 (by simp)).exp

theorem cutoff (τ : ℝ) (f : ℝ → ℝ) :
    (∫ s in Ioc 0 T, risk τ s * f s) = ∫ s in Ioc 0 (min T τ), f s := by
  have e : (fun s => risk τ s * f s) = (Iic τ).indicator f := by
    ext s
    simp [risk, indicator, ite_mul]
  rw [e, setIntegral_indicator measurableSet_Iic]
  congr 1
  ext s
  simp

theorem exp_leaving {τ : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T) {l : ℝ → ℝ}
    (hl : IntervalIntegrable l volume 0 T) :
    weight τ l T - 1 = (∫ s in Ioc 0 T, risk τ s * growth l s * l s) -
      if τ ≤ T then growth l τ else 0 := by
  let b := min T τ
  have hb : 0 ≤ b := le_min hT hτ.le
  have sub : uIcc 0 b ⊆ uIcc 0 T := by
    rw [uIcc_of_le hb, uIcc_of_le hT]
    exact Icc_subset_Icc_right (min_le_left _ _)
  have eq := ((growth_ac hl).mono sub).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hb, growth_zero] at eq
  have ed : (∫ s in Ioc 0 b, deriv (growth l) s) =
      ∫ s in Ioc 0 b, growth l s * l s := by
    apply integral_congr_ae
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [growth_deriv hl] with s hs h
    exact (hs (sub (by rw [uIcc_of_le hb]; exact Ioc_subset_Icc_self h))).deriv
  rw [ed] at eq
  simp_rw [mul_assoc]
  rw [cutoff, eq]
  by_cases h : τ ≤ T
  · simp [weight, alive, h, not_lt.mpr h, b]
  · simp [weight, alive, h, lt_of_not_ge h, b, min_eq_left (le_of_not_ge h)]

/-- Continuous part of the change of the exponentially tilted test. -/
theorem growth_mul {l : ℝ → ℝ} (hl : IntervalIntegrable l volume 0 T)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    IntegrableOn (fun s => growth l s * deriv g s + growth l s * l s * g s) (Ioc a b) ∧
    growth l b * g b - growth l a * g a =
      ∫ s in Ioc a b, growth l s * deriv g s + growth l s * l s * g s := by
  have sub : uIcc a b ⊆ uIcc 0 T := by
    rw [uIcc_of_le hab.le, uIcc_of_le (ha.trans (hab.le.trans hb))]
    exact Icc_subset_Icc ha hb
  have ac := ((growth_ac hl).mono sub).fun_mul
    (hg.contDiffOn (s := uIcc a b)).absolutelyContinuousOnInterval
  have eq : deriv (fun s => growth l s * g s) =ᵐ[volume.restrict (Ioc a b)]
      fun s => growth l s * deriv g s + growth l s * l s * g s := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [growth_deriv hl] with s hs h
    have ds := hs (sub (by rw [uIcc_of_le hab.le]; exact Ioc_subset_Icc_self h))
    rw [add_comm]
    exact (ds.mul (hg.differentiable (by decide) s).hasDerivAt).deriv
  exact ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
    ac.intervalIntegrable_deriv).congr eq, by
      rw [← integral_congr_ae eq, ← intervalIntegral.integral_of_le hab.le]
      exact ac.integral_deriv_eq_sub.symm⟩

/-- Stieltjes integral of the left weight against a time-dependent step-path test. -/
def Path.stieltjesIntegral (X : Path S T) (w : ℝ → ℝ) (φ : ℝ → S → ℝ) :=
  (∫ s in Ioc 0 T, w s * X.dt φ s) + ∑ s ∈ X.times, w s * X.inc φ s

def Path.pair (X : Path S T) (w : ℝ → ℝ) (φ : ℝ → S → ℝ) :=
  w T * φ T (X.post T) - X.stieltjesIntegral w φ

/-- Part 2, pathwise. At the terminal atom we require no exit exactly at T. -/
theorem likelihood_product (X : Path S T) {τ : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T)
    (hterm : τ ≠ T) (hdis : τ ∉ X.times) {l : ℝ → ℝ}
    (hl : IntervalIntegrable l volume 0 T) {φ : ℝ → S → ℝ}
    (h : ∀ x, ContDiff ℝ 1 (fun s => φ s x))
    (hi : IntegrableOn (fun s => growth l s * X.dt φ s) (Ioc 0 T))
    (hj : IntegrableOn (fun s => growth l s * l s * φ s (X.pre s)) (Ioc 0 T)) :
    φ 0 (X.post 0) - X.pair (fun s => risk τ s * growth l s) φ =
      (if τ ≤ T then growth l τ * φ τ (X.pre τ) else 0) -
      ∫ s in Ioc 0 T, risk τ s * (growth l s * l s * φ s (X.pre s)) := by
  let b := min T τ
  have hb : 0 ≤ b := le_min hT hτ.le
  have sub : Ioc 0 b ⊆ Ioc 0 T := Ioc_subset_Ioc_right (min_le_left _ _)
  have eq := (X.chain (φ := fun s x => growth l s * φ s x)
    (d := fun s x => growth l s * deriv (fun u => φ u x) s + growth l s * l s * φ s x)
    (fun x _ _ ha hab h' => growth_mul hl (h x) ha hab h') hb (min_le_left _ _)).2
  have es : (∑ s ∈ X.times, risk τ s * growth l s * X.inc φ s) =
      ∑ s ∈ X.upto b, X.inc (fun u x => growth l u * φ u x) s := by
    rw [Path.upto, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    by_cases hc : s ≤ τ <;> simp [hc, b, le_min_iff, (X.window s hs).2, risk, Path.inc, mul_sub]
  unfold Path.dt at hi
  rw [growth_zero, one_mul, integral_add (hi.mono_set sub) (hj.mono_set sub)] at eq
  unfold Path.pair Path.stieltjesIntegral
  rw [es, cutoff]
  have ei : (∫ s in Ioc 0 T, risk τ s * growth l s * X.dt φ s) =
      ∫ s in Ioc 0 b, growth l s * X.dt φ s := by
    simp_rw [mul_assoc]
    exact cutoff τ _
  rw [ei]
  change growth l b * φ b (X.post b) - _ =
    (∫ s in Ioc 0 b, growth l s * X.dt φ s) + _ + _ at eq
  rcases lt_or_gt_of_ne hterm with he | he
  · simp only [he.le, risk, he.not_ge, ↓reduceIte, zero_mul]
    simp only [b, min_eq_right he.le, X.off τ hdis] at *
    linarith
  · simp only [he.not_ge, risk, he.le, ↓reduceIte, one_mul]
    simp only [b, min_eq_left he.le] at *
    linarith

end JumpProcess

namespace JumpProcess
variable {S Ω : Type*} {T : ℝ} {m : MeasurableSpace Ω}
  {P : Measure Ω} {F : Filtration ℝ≥0 m}

/-- Localized first moment identity. Testing on A ∈ F_s is equivalent to
multiplication of the integrand by the predictable rectangle (s,t] × A. -/
structure Compensates (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (N A : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted F N
  drift : StronglyAdapted F A
  jump_int : ∀ t, Integrable (N t) P
  drift_int : ∀ t, Integrable (A t) P
  test : ∀ s t, s ≤ t → ∀ B, MeasurableSet[F s] B →
    (∫ w in B, N t w ∂P) - (∫ w in B, N s w ∂P) =
    (∫ w in B, A t w ∂P) - (∫ w in B, A s w ∂P)

variable [IsProbabilityMeasure P]

theorem Compensates.martingale {N A : ℝ≥0 → Ω → ℝ} (h : Compensates P F N A) :
    Martingale (N - A) F P := by
  refine ⟨h.adapted.sub h.drift, fun s t hst => EventuallyEq.symm ?_⟩
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s)
    ((h.jump_int t).sub (h.drift_int t))
    (fun _ _ _ => ((h.jump_int s).sub (h.drift_int s)).integrableOn) _
    ((h.adapted.sub h.drift s).aestronglyMeasurable)
  intro B hB _
  simp only [Pi.sub_apply]
  rw [integral_sub (h.jump_int s).integrableOn (h.drift_int s).integrableOn,
      integral_sub (h.jump_int t).integrableOn (h.drift_int t).integrableOn]
  linarith [h.test s t hst B hB]

omit [IsProbabilityMeasure P] in
theorem Compensates.mean {N A : ℝ≥0 → Ω → ℝ} (h : Compensates P F N A)
    (hn : ∀ w, N 0 w = 0) (ha : ∀ w, A 0 w = 0) (t : ℝ≥0) :
    (∫ w, N t w ∂P) = ∫ w, A t w ∂P := by
  simpa [hn, ha] using h.test 0 t (by exact bot_le) univ MeasurableSet.univ

def clock (T : ℝ) (t : ℝ≥0) : ℝ := min (t : ℝ) T

theorem clock_mem (hT : 0 ≤ T) (t : ℝ≥0) : clock T t ∈ Icc 0 T :=
  ⟨le_min t.property hT, min_le_right _ _⟩

theorem clock_zero (hT : 0 ≤ T) : clock T 0 = 0 := min_eq_left hT
theorem clock_end (hT : 0 ≤ T) : clock T T.toNNReal = T := by
  simp [clock, Real.coe_toNNReal _ hT]

/-- Predictability on nonnegative time. The bound is only needed on the window. -/
structure Pred (F : Filtration ℝ≥0 m) (T : ℝ) (g : Ω → ℝ → ℝ) : Prop where
  meas : Measurable[F.predictable] (fun z : ℝ≥0 × Ω => g z.2 z.1)
  bound : ∃ B : ℝ, ∀ w, ∀ s ∈ Icc 0 T, |g w s| ≤ B

abbrev Mark (Ω S : Type*) := Ω → ℝ → S → ℝ

variable [ms : MeasurableSpace S]

structure Test (F : Filtration ℝ≥0 m) (T : ℝ) (H : Mark Ω S) : Prop where
  meas : Measurable[F.predictable.prod ms] (fun z : (ℝ≥0 × Ω) × S => H z.1.2 z.1.1 z.2)
  bound : ∃ B : ℝ, ∀ w, ∀ s ∈ Icc 0 T, ∀ y, |H w s y| ≤ B

def scale (g : Ω → ℝ → ℝ) (H : Mark Ω S) : Mark Ω S :=
  fun w s y => g w s * H w s y

def square (H : Mark Ω S) : Mark Ω S := fun w s y => H w s y ^ 2

theorem Test.square_test {H : Mark Ω S} (h : Test F T H) : Test F T (square H) := by
  refine ⟨h.meas.pow_const 2, ?_⟩
  obtain ⟨B, hb⟩ := h.bound
  exact ⟨B ^ 2, fun w s hs y => by
    rw [square, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb w s hs y) 2⟩

theorem Test.scale_test {H : Mark Ω S} (h : Test F T H)
    {g : Ω → ℝ → ℝ} (hg : Pred F T g) : Test F T (scale g H) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  refine ⟨(hg.meas.comp measurable_fst).mul h.meas, ?_⟩
  obtain ⟨A, ha⟩ := hg.bound
  obtain ⟨B, hb⟩ := h.bound
  refine ⟨A * B, fun w s hs y => ?_⟩
  rw [scale, abs_mul]
  exact mul_le_mul (ha w s hs) (hb w s hs y) (abs_nonneg _) ((abs_nonneg _).trans (ha w s hs))

/-- The rate and kernel are evaluated along the pre-jump history.
The kernel may also depend on time and the history. -/
structure Dynamics (Ω S : Type*) [MeasurableSpace S] (T : ℝ) where
  path : Ω → Path S T
  rate : Ω → ℝ → ℝ
  K : Ω → ℝ → ProbabilityTheory.Kernel S S

namespace Dynamics
variable (D : Dynamics Ω S T)

def jumps (H : Mark Ω S) (t : ℝ≥0) (w : Ω) :=
  ∑ s ∈ (D.path w).upto (clock T t), H w s ((D.path w).post s)

def density (H : Mark Ω S) (w : Ω) (s : ℝ) :=
  (∫ y, H w s y ∂D.K w s ((D.path w).pre s)) * D.rate w s

def compensator (H : Mark Ω S) (t : ℝ≥0) (w : Ω) :=
  ∫ s in Ioc 0 (clock T t), D.density H w s

def compensated (H : Mark Ω S) := D.jumps H - D.compensator H

def delta (φ : ℝ → S → ℝ) : Mark Ω S :=
  fun w s y => φ s y - φ s ((D.path w).pre s)

def generator (φ : ℝ → S → ℝ) := D.density (D.delta φ)

def drift (φ : ℝ → S → ℝ) (w : Ω) (s : ℝ) :=
  (D.path w).dt φ s + D.generator φ w s

def dynkin (φ : ℝ → S → ℝ) (t : ℝ≥0) (w : Ω) :=
  φ (clock T t) ((D.path w).post (clock T t)) - φ 0 ((D.path w).post 0) -
    ∫ s in Ioc 0 (clock T t), D.drift φ w s

def transform (g : Ω → ℝ → ℝ) (φ : ℝ → S → ℝ) :=
  D.compensated (scale g (D.delta φ))

def carré (φ : ℝ → S → ℝ) := D.density (square (D.delta φ))

theorem jumps_zero (hT : 0 ≤ T) (H : Mark Ω S) (w : Ω) :
    D.jumps H 0 w = 0 := by simp [jumps, clock_zero hT]

theorem comp_zero (hT : 0 ≤ T) (H : Mark Ω S) (w : Ω) :
    D.compensator H 0 w = 0 := by simp [compensator, clock_zero hT]

theorem density_scale (H : Mark Ω S) (g : Ω → ℝ → ℝ) (w : Ω) (s : ℝ) :
    D.density (scale g H) w s = g w s * D.density H w s := by
  simp only [density, scale, integral_const_mul, mul_assoc]

theorem density_square_scale (H : Mark Ω S) (g : Ω → ℝ → ℝ) (w : Ω) (s : ℝ) :
    D.density (square (scale g H)) w s = g w s ^ 2 * D.density (square H) w s := by
  simp only [density, square, scale, mul_pow, integral_const_mul, mul_assoc]

end Dynamics

/-- A bounded intensity marked process. The second moment assumption uses the
*observed* sum of squared jumps. It does not specify a predictable bracket. -/
structure JumpLaw (P : Measure Ω) (F : Filtration ℝ≥0 m) (D : Dynamics Ω S T) : Prop where
  horizon : 0 ≤ T
  intensity : Pred F T D.rate
  nonneg : ∀ w, ∀ s ∈ Icc 0 T, 0 ≤ D.rate w s
  kernel : ∀ w s, ProbabilityTheory.IsMarkovKernel (D.K w s)
  pre : Measurable[F.predictable] (fun z : ℝ≥0 × Ω => (D.path z.2).pre z.1)
  predictable : ∀ H, Test F T H → Measurable[F.predictable]
    (fun z : ℝ≥0 × Ω => D.density H z.2 z.1)
  time_int : ∀ H, Test F T H → ∀ w, IntegrableOn (D.density H w) (Ioc 0 T)
  first : ∀ H, Test F T H → Compensates P F (D.jumps H) (D.compensator H)
  second : ∀ H, Test F T H →
    Compensates P F (fun t w => D.compensated H t w ^ 2) (D.jumps (square H))

namespace JumpLaw
variable {D : Dynamics Ω S T} (J : JumpLaw P F D)
include J

omit [IsProbabilityMeasure P] in
theorem compensation {H : Mark Ω S} (h : Test F T H) (t : ℝ≥0) :
    (∫ w, D.jumps H t w ∂P) = ∫ w, D.compensator H t w ∂P :=
  (J.first H h).mean (D.jumps_zero J.horizon H) (D.comp_zero J.horizon H) t

theorem martingale {H : Mark Ω S} (h : Test F T H) :
    Martingale (D.compensated H) F P := (J.first H h).martingale

theorem pqv {H : Mark Ω S} (h : Test F T H) :
    Martingale (fun t w => D.compensated H t w ^ 2 - D.compensator (square H) t w) F P := by
  have e := (J.second H h).martingale.add (J.first _ h.square_test).martingale
  convert e using 1
  ext t w
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

omit [IsProbabilityMeasure P] in
theorem isometry {H : Mark Ω S} (h : Test F T H) (t : ℝ≥0) :
    (∫ w, D.compensated H t w ^ 2 ∂P) = ∫ w, D.compensator (square H) t w ∂P := by
  rw [← J.compensation h.square_test]
  apply (J.second H h).mean _ (D.jumps_zero J.horizon _)
  intro w
  simp [Dynamics.compensated, D.jumps_zero J.horizon, D.comp_zero J.horizon]

omit [IsProbabilityMeasure P] in
theorem dynkin_eq {φ : ℝ → S → ℝ} (hc : ∀ x, ContDiff ℝ 1 (fun s => φ s x))
    (h : Test F T (D.delta φ)) : D.dynkin φ = D.compensated (D.delta φ) := by
  ext t w
  obtain ⟨hl, hu⟩ := clock_mem J.horizon t
  obtain ⟨hi, he⟩ := (D.path w).stieltjes hc hl hu
  have hj : IntegrableOn (D.generator φ w) (Ioc 0 (clock T t)) :=
    (J.time_int _ h w).mono_set (Ioc_subset_Ioc_right hu)
  unfold Dynamics.dynkin Dynamics.drift
  rw [he, integral_add hi hj]
  change (_ + _) - (_ + _) = (∑ s ∈ (D.path w).upto (clock T t), (D.path w).inc φ s) -
    ∫ s in Ioc 0 (clock T t), D.generator φ w s
  ring

theorem dynkin_martingale {φ : ℝ → S → ℝ} (hc : ∀ x, ContDiff ℝ 1 (fun s => φ s x))
    (h : Test F T (D.delta φ)) :
    Martingale (D.dynkin φ) F P ∧ ∀ t, (∫ w, D.dynkin φ t w ∂P) = 0 := by
  rw [J.dynkin_eq hc h]
  refine ⟨J.martingale h, fun t => ?_⟩
  simp only [Dynamics.compensated, Pi.sub_apply]
  rw [integral_sub ((J.first _ h).jump_int t) ((J.first _ h).drift_int t),
    J.compensation h, sub_self]

theorem weighted_isometry {φ : ℝ → S → ℝ} (h : Test F T (D.delta φ))
    {g : Ω → ℝ → ℝ} (hg : Pred F T g) (t : ℝ≥0) :
    Martingale (D.transform g φ) F P ∧
    (∫ w, D.transform g φ t w ^ 2 ∂P) =
      ∫ w, ∫ s in Ioc 0 (clock T t), g w s ^ 2 * D.carré φ w s ∂volume ∂P := by
  refine ⟨J.martingale (h.scale_test hg), ?_⟩
  unfold Dynamics.transform
  rw [J.isometry (h.scale_test hg)]
  simp only [Dynamics.compensator, Dynamics.density_square_scale, Dynamics.carré]

end JumpLaw
end JumpProcess

namespace JumpProcess
variable {S Ω : Type*} {T : ℝ} {m : MeasurableSpace Ω}
  {P : Measure Ω} {F : Filtration ℝ≥0 m}

/-- A positive exit time greater than the horizon represents no exit. -/
structure Exit (Ω : Type*) (T : ℝ) where
  τ : Ω → ℝ
  l : Ω → ℝ → ℝ

namespace Exit

variable (E : Exit Ω T)

def R (w : Ω) (s : ℝ) := risk (E.τ w) s
def A (w : Ω) := growth (E.l w)
def ω (t : ℝ≥0) (w : Ω) := weight (E.τ w) (E.l w) (clock T t)

def count (g : Ω → ℝ → ℝ) (t : ℝ≥0) (w : Ω) :=
  if E.τ w ≤ clock T t then g w (E.τ w) else 0

def hazard (g : Ω → ℝ → ℝ) (t : ℝ≥0) (w : Ω) :=
  ∫ s in Ioc 0 (clock T t), E.R w s * g w s * E.l w s

end Exit

structure ExitLaw (P : Measure Ω) (F : Filtration ℝ≥0 m) (E : Exit Ω T) : Prop where
  horizon : 0 ≤ T
  positive : ∀ w, 0 < E.τ w
  intensity : Pred F T E.l
  nonneg : ∀ w, ∀ s ∈ Icc 0 T, 0 ≤ E.l w s
  integrable : ∀ w, IntervalIntegrable (E.l w) volume 0 T
  risk_pred : Pred F T E.R
  accumulated : Measurable[F.predictable] (fun z : ℝ≥0 × Ω => E.A z.2 z.1)
  compensates : ∀ g, Pred F T g → Compensates P F (E.count g) (E.hazard g)

namespace ExitLaw
variable {E : Exit Ω T} (L : ExitLaw P F E)
include L

theorem growth_pred : Pred F T E.A := by
  obtain ⟨B, hb⟩ := L.intensity.bound
  refine ⟨L.accumulated, Real.exp (T * B), fun w s hs => ?_⟩
  have hb0 := (abs_nonneg _).trans (hb w s hs)
  unfold Exit.A growth
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hi : IntervalIntegrable (E.l w) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
      ((L.integrable w).1.mono_set (Ioc_subset_Ioc_right hs.2))
  have he := intervalIntegral.integral_mono_on hs.1 hi
    (intervalIntegrable_const (c := B)) (fun u hu =>
      (le_abs_self _).trans (hb w u ⟨hu.1, hu.2.trans hs.2⟩))
  exact he.trans (by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right hs.2 hb0 : _ ≤ T * B)

theorem centered {g : Ω → ℝ → ℝ} (hg : Pred F T g) (t : ℝ≥0) :
    (∫ w, E.count g t w ∂P) = ∫ w, E.hazard g t w ∂P := by
  apply (L.compensates _ hg).mean
  · intro w
    simp [Exit.count, clock_zero L.horizon, (L.positive w).not_ge]
  · intro w
    simp [Exit.hazard, clock_zero L.horizon]

theorem exponential_representation :
    E.ω = (fun _ _ => (1 : ℝ)) - (E.count E.A - E.hazard E.A) := by
  ext t w
  obtain ⟨ht, hu⟩ := clock_mem L.horizon t
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    ((L.integrable w).1.mono_set (Ioc_subset_Ioc_right hu))
  have he := exp_leaving (L.positive w) ht hi
  change weight _ _ _ = 1 - (E.count E.A t w - E.hazard E.A t w)
  unfold Exit.count Exit.hazard Exit.R Exit.A
  linarith

variable [IsProbabilityMeasure P]

theorem doleans :
    Martingale E.ω F P ∧ (∀ t w, 0 ≤ E.ω t w) ∧ ∀ t, (∫ w, E.ω t w ∂P) = 1 := by
  have hm : Martingale E.ω F P := by
    rw [L.exponential_representation]
    exact (martingale_const F P 1).sub (L.compensates _ L.growth_pred).martingale
  refine ⟨hm, fun t w => ?_, fun t => ?_⟩
  · unfold Exit.ω weight alive growth
    split <;> positivity
  · have e := hm.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le)
      (s := univ) MeasurableSet.univ
    have e0 : E.ω 0 = fun _ => 1 := by
      ext w
      simp [Exit.ω, clock_zero L.horizon, weight, alive, L.positive w]
    simpa [e0] using e.symm

end ExitLaw

/-- A deterministic singleton is predictable, even for real time. -/
theorem time_measurable (F : Filtration ℝ≥0 m) :
    Measurable[F.predictable] (fun z : ℝ≥0 × Ω => (z.1 : ℝ)) := by
  have hf : Measurable[F.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
    apply measurable_of_Ioi
    intro s
    have e : (Prod.fst : ℝ≥0 × Ω → ℝ≥0) ⁻¹' Ioi s = Ioi s ×ˢ (univ : Set Ω) := by
      ext
      simp
    rw [e]
    exact measurableSet_predictable_Ioi_prod MeasurableSet.univ
  exact NNReal.continuous_coe.measurable.comp hf

theorem ExitLaw.no_fixed {E : Exit Ω T} (L : ExitLaw P F E) (t : ℝ) (ht : t ≤ T) :
    ∀ᵐ w ∂P, E.τ w ≠ t := by
  let g : Ω → ℝ → ℝ := fun _ s => if s = t then 1 else 0
  have hg : Pred F T g := by
    refine ⟨?_, 1, fun _ _ _ => by unfold g; split <;> simp⟩
    exact Measurable.ite (measurableSet_eq_fun (time_measurable F) measurable_const)
      measurable_const measurable_const
  have eq : ∀ w, E.hazard g T.toNNReal w = 0 := by
    intro w
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ t from
      by simp [ae_iff])] with s hs
    simp [g, hs]
  have hn : 0 ≤ E.count g T.toNNReal := by
    intro w
    simp only [Pi.zero_apply, Exit.count, g]
    split_ifs <;> norm_num
  have he := (integral_eq_zero_iff_of_nonneg hn
    ((L.compensates _ hg).jump_int _)).mp (by rw [L.centered hg]; simp [eq])
  filter_upwards [he] with w hw h
  simp [Exit.count, g, h, clock_end L.horizon, ht] at hw

theorem Pred.mul {g f : Ω → ℝ → ℝ} (hg : Pred F T g) (hf : Pred F T f) :
    Pred F T (fun w s => g w s * f w s) := by
  obtain ⟨A, ha⟩ := hg.bound
  obtain ⟨B, hb⟩ := hf.bound
  refine ⟨hg.meas.mul hf.meas, A * B, fun w s hs => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha w s hs) (hb w s hs) (abs_nonneg _) ((abs_nonneg _).trans (ha w s hs))

/-- Sequential CAR on the trajectory σ-field G, including the terminal outcome.
Q denotes the target law. -/
structure CAR (P Q : Measure Ω) (E : Exit Ω T) (G : MeasurableSpace Ω) : Prop where
  sub : G ≤ m
  test : ∀ f : Ω → ℝ, StronglyMeasurable[G] f → Integrable f Q →
    (∫ w, f w ∂Q) = ∫ w, f w * E.ω T.toNNReal w ∂P

namespace CAR
variable [IsProbabilityMeasure P] {E : Exit Ω T} {G : MeasurableSpace Ω}
  {Q : @Measure Ω m} [IsProbabilityMeasure Q] (C : CAR P Q E G) (L : ExitLaw P F E)
include C L

theorem prefix_mass {t : ℝ≥0} (ht : t ≤ T.toNNReal) {B : Set Ω}
    (hB : MeasurableSet[G] B) (ha : MeasurableSet[F t] B) :
    Q.real B = ∫ w in B, E.ω t w ∂P := by
  have hb := C.sub B hB
  have e := C.test (B.indicator (fun _ => 1)) (stronglyMeasurable_const.indicator hB)
    ((integrable_const (1 : ℝ)).indicator hb)
  simp only [integral_indicator hb, setIntegral_const, smul_eq_mul, mul_one] at e
  rw [L.doleans.1.setIntegral_eq ht ha]
  rw [e, ← integral_indicator hb]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ B <;> simp [hw]

/-- The restricted conditional expectation is an actual measurable function of
the state. Its integrals on all state events identify the marginal Riesz weight. -/
theorem marginal_riesz [ms : MeasurableSpace S] {t : ℝ≥0} (ht : t ≤ T.toNNReal)
    (X : Ω → S) (hx : Measurable[F t] X) (hxg : Measurable[G] X)
    (hr : MeasurableSet[m] {w | clock T t ≤ E.τ w})
    (hi : Integrable (fun w => E.A w (clock T t)) P) :
    let R := {w | clock T t ≤ E.τ w}
    let A := fun w => E.A w (clock T t)
    ∃ γ : S → ℝ, StronglyMeasurable γ ∧
      (P.restrict R)[A | ms.comap X] = γ ∘ X ∧
      ∀ B, MeasurableSet B →
        Q.real (X ⁻¹' B) = ∫ w in X ⁻¹' B, γ (X w) ∂P.restrict R := by
  intro R A
  let μ := P.restrict R
  have hle : ms.comap X ≤ m := hx.comap_le.trans (F.le _)
  obtain ⟨γ, hg, he⟩ := (show StronglyMeasurable[ms.comap X] (μ[A | ms.comap X]) from
    stronglyMeasurable_condExp).exists_eq_measurable_comp
  refine ⟨γ, hg, he, fun B hB => ?_⟩
  have hB' : MeasurableSet[ms.comap X] (X ⁻¹' B) := ⟨B, hB, rfl⟩
  have eq : E.ω t =ᵐ[P] R.indicator A := by
    filter_upwards [L.no_fixed _ (clock_mem L.horizon t).2] with w hw
    rcases lt_or_gt_of_ne hw with h | h
    · simp [Exit.ω, weight, alive, R, indicator, h.not_ge, h.not_gt]
    · simp [Exit.ω, weight, alive, R, indicator, A, Exit.A, h.le, h]
  rw [C.prefix_mass L ht (hxg hB) (hx hB)]
  change _ = ∫ w in X ⁻¹' B, (γ ∘ X) w ∂μ
  rw [← he, setIntegral_condExp hle (show Integrable A μ from hi.integrableOn) hB',
    integral_congr_ae (ae_restrict_of_ae eq), setIntegral_indicator (show MeasurableSet[m] R from hr)]
  unfold μ
  rw [Measure.restrict_restrict (C.sub _ (hxg hB))]

end CAR
end JumpProcess

namespace JumpProcess
variable {S Ω : Type*} {T : ℝ} {m : MeasurableSpace Ω}
  {P : Measure Ω} {F : Filtration ℝ≥0 m}

/-! ## Bellman identities

A pathwise weight w below includes the predictable risk indicator. A sample
average is any real linear functional, in particular the empirical mean. -/

def noise (X : Path S T) (w r : ℝ → ℝ) (Y : ℝ) (μ : ℝ → S → ℝ) :=
  X.stieltjesIntegral w μ + (∫ s in Ioc 0 T, w s * r s) +
    w T * (Y - μ T (X.post T))

def imbalance (X : Path S T) (w : ℝ → ℝ) (φ : ℝ → S → ℝ) :=
  φ 0 (X.post 0) - X.pair w φ

theorem pair_sub (X : Path S T) (w : ℝ → ℝ) {μ v : ℝ → S → ℝ}
    (hm : ∀ x, ContDiff ℝ 1 (fun s => μ s x))
    (hv : ∀ x, ContDiff ℝ 1 (fun s => v s x))
    (im : IntegrableOn (fun s => w s * X.dt μ s) (Ioc 0 T))
    (iv : IntegrableOn (fun s => w s * X.dt v s) (Ioc 0 T)) :
    X.pair w (μ - v) = X.pair w μ - X.pair w v := by
  have ed : ∀ s, w s * X.dt (μ - v) s = w s * X.dt μ s - w s * X.dt v s := by
    intro s
    rw [← mul_sub]
    congr 1
    exact (((hm (X.pre s)).differentiable (by decide) s).hasDerivAt.sub
      ((hv (X.pre s)).differentiable (by decide) s).hasDerivAt).deriv
  have ej : ∀ s, w s * X.inc (μ - v) s = w s * X.inc μ s - w s * X.inc v s := by
    intro s
    simp only [Path.inc, Pi.sub_apply]
    ring
  unfold Path.pair Path.stieltjesIntegral
  simp_rw [ed, ej]
  rw [integral_sub im iv, Finset.sum_sub_distrib]
  simp only [Pi.sub_apply]
  ring

/-- Part 1. The known running reward remains in the noise term only. -/
theorem dr_error (A : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Ω → Path S T)
    (w r : Ω → ℝ → ℝ) (Y : Ω → ℝ) (ψ : ℝ) {μ v : ℝ → S → ℝ}
    (hm : ∀ x, ContDiff ℝ 1 (fun s => μ s x))
    (hv : ∀ x, ContDiff ℝ 1 (fun s => v s x))
    (im : ∀ z, IntegrableOn (fun s => w z s * (X z).dt μ s) (Ioc 0 T))
    (iv : ∀ z, IntegrableOn (fun s => w z s * (X z).dt v s) (Ioc 0 T)) :
    A (fun z => v 0 ((X z).post 0) + noise (X z) (w z) (r z) (Y z) v) - ψ =
      (A (fun z => μ 0 ((X z).post 0)) - ψ) +
        A (fun z => noise (X z) (w z) (r z) (Y z) μ) -
        A (fun z => imbalance (X z) (w z) (μ - v)) := by
  have e : (fun z => v 0 ((X z).post 0) + noise (X z) (w z) (r z) (Y z) v) =
      (fun z => μ 0 ((X z).post 0)) + (fun z => noise (X z) (w z) (r z) (Y z) μ) -
      (fun z => imbalance (X z) (w z) (μ - v)) := by
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, imbalance, pair_sub _ _ hm hv (im z) (iv z)]
    simp only [noise, Path.pair]
    ring
  rw [e, map_sub, map_add]
  ring

/-- Part 2. Predictable compensation of the exit term centers the imbalance. -/
theorem ExitLaw.orthogonality {E : Exit Ω T} (L : ExitLaw P F E) (X : Ω → Path S T)
    (dis : ∀ᵐ w ∂P, E.τ w ∉ (X w).times) {φ : ℝ → S → ℝ}
    (hc : ∀ x, ContDiff ℝ 1 (fun s => φ s x))
    (hp : Pred F T (fun w s => φ s ((X w).pre s)))
    (hi : ∀ w, IntegrableOn (fun s => E.A w s * (X w).dt φ s) (Ioc 0 T))
    (hj : ∀ w, IntegrableOn (fun s => E.A w s * E.l w s * φ s ((X w).pre s)) (Ioc 0 T)) :
    (∫ w, imbalance (X w) (fun s => E.R w s * E.A w s) φ ∂P) = 0 := by
  let g := fun w s => E.A w s * φ s ((X w).pre s)
  have hg : Pred F T g := L.growth_pred.mul hp
  have e : (fun w => imbalance (X w) (fun s => E.R w s * E.A w s) φ) =ᵐ[P]
      fun w => E.count g T.toNNReal w - E.hazard g T.toNNReal w := by
    filter_upwards [dis, L.no_fixed T le_rfl] with w hw he
    unfold imbalance Exit.R Exit.A
    rw [likelihood_product (X w) (L.positive w) L.horizon he hw
      (L.integrable w) hc (hi w) (hj w), Exit.count, Exit.hazard, clock_end L.horizon]
    congr 1
    apply integral_congr_ae
    filter_upwards with s
    unfold Exit.R g Exit.A
    ring
  rw [integral_congr_ae e, integral_sub ((L.compensates _ hg).jump_int _)
    ((L.compensates _ hg).drift_int _), L.centered hg, sub_self]

namespace Dynamics
variable [MeasurableSpace S] (D : Dynamics Ω S T)

def base (φ : ℝ → S → ℝ) (w : Ω) := φ 0 ((D.path w).post 0)
def terminal (φ : ℝ → S → ℝ) (w : Ω) := φ T ((D.path w).post T)

/-- B has a running component b and a separate terminal atom bT. -/
def b (φ : ℝ → S → ℝ) (w : Ω) (s : ℝ) := -(T + 1) * D.drift φ w s
def bT (φ : ℝ → S → ℝ) (w : Ω) := (T + 1) * D.terminal φ w

def future (φ : ℝ → S → ℝ) (t : ℝ≥0) (w : Ω) :=
  ((∫ s in Ioc (clock T t) T, D.b φ w s) + D.bT φ w) / (T + 1)

def pairing (g : Ω → ℝ → ℝ) (φ : ℝ → S → ℝ) (w : Ω) :=
  ((∫ s in Ioc 0 T, g w s * D.b φ w s) + g w T * D.bT φ w) / (T + 1)

def residual (g : Ω → ℝ → ℝ) (φ : ℝ → S → ℝ) (w : Ω) :=
  (D.path w).pair (g w) φ - D.base φ w

theorem pairing_eq (hT : 0 ≤ T) (g : Ω → ℝ → ℝ) (φ : ℝ → S → ℝ) (w : Ω) :
    D.pairing g φ w = g w T * D.terminal φ w -
      ∫ s in Ioc 0 T, g w s * D.drift φ w s := by
  have hn : T + 1 ≠ 0 := by linarith
  have e : ∀ s, g w s * D.b φ w s = -(T + 1) * (g w s * D.drift φ w s) := by
    intro s
    unfold b
    ring
  unfold pairing bT
  simp_rw [e, integral_const_mul]
  field_simp
  ring

theorem future_eq (hT : 0 ≤ T) (φ : ℝ → S → ℝ) (t : ℝ≥0) (w : Ω) :
    D.future φ t w = D.terminal φ w - ∫ s in Ioc (clock T t) T, D.drift φ w s := by
  have hn : T + 1 ≠ 0 := by linarith
  unfold future b bT
  rw [integral_const_mul]
  field_simp
  ring

end Dynamics

namespace JumpLaw

variable [MeasurableSpace S] {D : Dynamics Ω S T} (J : JumpLaw P F D)
  {φ : ℝ → S → ℝ} {g : Ω → ℝ → ℝ}
include J

/-- Stieltjes transform = finite-variation part + compensated integral. -/
theorem decompose (h : Test F T (D.delta φ)) (hg : Pred F T g)
    (hi : ∀ w, IntegrableOn (fun s => g w s * (D.path w).dt φ s) (Ioc 0 T)) (w : Ω) :
    (D.path w).pair (g w) φ = D.pairing g φ w - D.transform g φ T.toNNReal w := by
  have hj := J.time_int _ (h.scale_test hg) w
  change IntegrableOn (fun s => D.density (scale g (D.delta φ)) w s) (Ioc 0 T) at hj
  simp only [Dynamics.density_scale] at hj
  rw [D.pairing_eq J.horizon]
  unfold Dynamics.drift Dynamics.generator
  simp_rw [mul_add]
  rw [integral_add (hi w) hj]
  simp only [Dynamics.transform, Dynamics.compensated, Pi.sub_apply,
    Dynamics.jumps, Dynamics.compensator, clock_end J.horizon, Path.upto_T,
    Dynamics.density_scale, Dynamics.terminal, Path.pair,
    Path.stieltjesIntegral, Path.inc, scale, Dynamics.delta]
  ring

variable [IsProbabilityMeasure P]

/-- Part 3, adjoint representation against m, with g = Rγ. -/
theorem bellman_drift (h : Test F T (D.delta φ)) (hg : Pred F T g)
    (hi : ∀ w, IntegrableOn (fun s => g w s * (D.path w).dt φ s) (Ioc 0 T))
    (hp : Integrable (D.pairing g φ) P) :
    (∫ w, (D.path w).pair (g w) φ ∂P) = ∫ w, D.pairing g φ w ∂P := by
  have h' := h.scale_test hg
  simp_rw [J.decompose h hg hi]
  unfold Dynamics.transform
  rw [integral_sub hp ((J.martingale h').integrable _)]
  simp only [Dynamics.compensated, Pi.sub_apply]
  rw [integral_sub ((J.first _ h').jump_int _) ((J.first _ h').drift_int _),
    J.compensation h', sub_self, sub_zero]

omit [IsProbabilityMeasure P] in
theorem future_decomposition (hc : ∀ x, ContDiff ℝ 1 (fun s => φ s x))
    (h : Test F T (D.delta φ)) (t : ℝ≥0) (w : Ω) :
    D.future φ t w = φ (clock T t) ((D.path w).post (clock T t)) +
      (D.dynkin φ T.toNNReal w - D.dynkin φ t w) := by
  obtain ⟨ht, hu⟩ := clock_mem J.horizon t
  have hd : IntegrableOn (D.drift φ w) (Ioc 0 T) :=
    ((D.path w).stieltjes hc J.horizon le_rfl).1.add (J.time_int _ h w)
  have he : (∫ s in Ioc 0 T, D.drift φ w s) =
      (∫ s in Ioc 0 (clock T t), D.drift φ w s) +
        ∫ s in Ioc (clock T t) T, D.drift φ w s := by
    rw [← Ioc_union_Ioc_eq_Ioc ht hu]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ a b => b.1.not_ge a.2)
      measurableSet_Ioc (hd.mono_set (Ioc_subset_Ioc_right hu))
      (hd.mono_set (Ioc_subset_Ioc_left ht))
  rw [D.future_eq J.horizon]
  simp only [Dynamics.terminal, Dynamics.dynkin, clock_end J.horizon, he]
  ring

/-- Part 3, conditional value-to-go under the target law. -/
theorem inverse (hc : ∀ x, ContDiff ℝ 1 (fun s => φ s x))
    (h : Test F T (D.delta φ)) (t : ℝ≥0) (ht : t ≤ T.toNNReal)
    (had : StronglyMeasurable[F t] (fun w => φ (clock T t) ((D.path w).post (clock T t))))
    (hi : Integrable (fun w => φ (clock T t) ((D.path w).post (clock T t))) P) :
    P[D.future φ t | F t] =ᵐ[P] fun w => φ (clock T t) ((D.path w).post (clock T t)) := by
  have hm := (J.dynkin_martingale hc h).1
  have e : D.future φ t = (fun w => φ (clock T t) ((D.path w).post (clock T t))) +
      (D.dynkin φ T.toNNReal - D.dynkin φ t) := funext (J.future_decomposition hc h t)
  rw [e]
  refine (condExp_add hi ((hm.integrable _).sub (hm.integrable _)) _).trans ?_
  rw [condExp_of_stronglyMeasurable (F.le t) had hi]
  filter_upwards [condExp_sub (hm.integrable T.toNNReal) (hm.integrable t) (F t),
    hm.2 t T.toNNReal ht, hm.2 t t le_rfl] with w he h₁ h₂
  simp only [Pi.add_apply, he, Pi.sub_apply, h₁, h₂, sub_self, add_zero]

end JumpLaw
end JumpProcess

namespace JumpProcess
variable {S Ω : Type*} {T : ℝ} {m : MeasurableSpace Ω}
  {P : Measure Ω} {F : Filtration ℝ≥0 m}

/-! ## Part 4. Second moments and the time measure with a terminal atom. -/

def moment (P : Measure Ω) (f : Ω → ℝ) := ∫ w, f w ^ 2 ∂P
def rms (P : Measure Ω) (f : Ω → ℝ) := Real.sqrt (moment P f)

theorem moment_nonneg (P : Measure Ω) (f : Ω → ℝ) : 0 ≤ moment P f :=
  integral_nonneg fun _ => sq_nonneg _

theorem moment_expand {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (a : ℝ) :
    moment P (fun w => a * f w + g w) =
      moment P f * (a * a) + (2 * ∫ w, f w * g w ∂P) * a + moment P g := by
  have hi : Integrable (fun w => f w * g w) P := hf.integrable_mul hg
  have e : ∀ w, (a * f w + g w) ^ 2 =
      f w ^ 2 * (a * a) + (2 * (f w * g w)) * a + g w ^ 2 := fun _ => by ring
  unfold moment
  simp_rw [e]
  have hk : Integrable (fun w => f w ^ 2 * (a * a) + (2 * (f w * g w)) * a) P :=
    (hf.integrable_sq.mul_const _).add ((hi.const_mul 2).mul_const _)
  rw [integral_add hk hg.integrable_sq,
    integral_add (hf.integrable_sq.mul_const _) ((hi.const_mul 2).mul_const _),
    integral_mul_const, integral_mul_const, integral_const_mul]

theorem rms_sub {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    rms P (f - g) ≤ rms P f + rms P g := by
  have hd := discrim_le_zero (a := moment P g) (b := 2 * ∫ w, g w * f w ∂P)
    (c := moment P f) (fun x => by rw [← moment_expand hg hf]; exact moment_nonneg _ _)
  unfold discrim at hd
  have h1 := Real.sq_sqrt (moment_nonneg P f)
  have h2 := Real.sq_sqrt (moment_nonneg P g)
  have h3 : (Real.sqrt (moment P f) * Real.sqrt (moment P g)) ^ 2 =
      moment P f * moment P g := by rw [mul_pow, h1, h2]
  have h4 : -(∫ w, g w * f w ∂P) ≤ Real.sqrt (moment P f) * Real.sqrt (moment P g) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hd, h3]
  unfold rms
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e : f - g = fun w => (-1 : ℝ) * g w + f w := by ext; simp; ring
  rw [e, moment_expand hg hf]
  nlinarith only [h1, h2, h4]

/-- Jensen over (Lebesgue on (0,T] + a terminal point mass)/(T+1). -/
theorem visit_jensen (hT : 0 ≤ T) (x : ℝ) {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioc 0 T))
    (hj : IntegrableOn (fun s => f s ^ 2) (Ioc 0 T)) :
    (((∫ s in Ioc 0 T, f s) + x) / (T + 1)) ^ 2 ≤
      ((∫ s in Ioc 0 T, f s ^ 2) + x ^ 2) / (T + 1) := by
  have h : ∀ c : ℝ, 0 ≤ (∫ s in Ioc 0 T, f s ^ 2) - 2 * c *
      (∫ s in Ioc 0 T, f s) + T * c ^ 2 + (x - c) ^ 2 := by
    intro c
    have hn : 0 ≤ ∫ s in Ioc 0 T, f s ^ 2 - 2 * c * f s + c ^ 2 :=
      integral_nonneg (fun s => by dsimp; nlinarith [sq_nonneg (f s - c)])
    have hk : IntegrableOn (fun _ => c ^ 2) (Ioc 0 T) := integrableOn_const
      (by simp [Real.volume_Ioc])
    have hh : IntegrableOn (fun s => f s ^ 2 - 2 * c * f s) (Ioc 0 T) :=
      hj.sub (hi.const_mul _)
    rw [integral_add hh hk, integral_sub hj (hi.const_mul _),
      integral_const_mul, setIntegral_const, Real.volume_real_Ioc, sub_zero,
      max_eq_left hT, smul_eq_mul] at hn
    exact add_nonneg hn (sq_nonneg _)
  have hp : 0 < T + 1 := by positivity
  specialize h (((∫ s in Ioc 0 T, f s) + x) / (T + 1))
  field_simp at h ⊢
  nlinarith only [h, hp, mul_pos hp hp]

namespace Dynamics
variable [MeasurableSpace S] (D : Dynamics Ω S T)

/-- Conditional on one trajectory, integrate R b² against the time measure.
For the target process take R = 1. -/
def energy (R : Ω → ℝ → ℝ) (φ : ℝ → S → ℝ) (w : Ω) :=
  ((∫ s in Ioc 0 T, R w s * D.b φ w s ^ 2) + R w T * D.bT φ w ^ 2) / (T + 1)

def normM (P : Measure Ω) (R : Ω → ℝ → ℝ) (φ : ℝ → S → ℝ) :=
  Real.sqrt (∫ w, D.energy R φ w ∂P)

theorem energy_nonneg (hT : 0 ≤ T) {R : Ω → ℝ → ℝ} (hr : ∀ w s, 0 ≤ R w s)
    (φ : ℝ → S → ℝ) (w : Ω) : 0 ≤ D.energy R φ w := by
  unfold energy
  exact div_nonneg (add_nonneg (integral_nonneg (fun s => mul_nonneg (hr _ _) (sq_nonneg _)))
    (mul_nonneg (hr _ _) (sq_nonneg _))) (by positivity)

theorem future_jensen (hT : 0 ≤ T) (φ : ℝ → S → ℝ) (w : Ω)
    (hi : IntegrableOn (D.b φ w) (Ioc 0 T))
    (hj : IntegrableOn (fun s => D.b φ w s ^ 2) (Ioc 0 T)) :
    D.future φ 0 w ^ 2 ≤ D.energy (fun _ _ => 1) φ w := by
  simpa only [future, clock_zero hT, energy, one_mul] using visit_jensen hT (D.bT φ w) hi hj

theorem pairing_jensen (hT : 0 ≤ T) (φ : ℝ → S → ℝ) (w : Ω)
    {R γ : Ω → ℝ → ℝ} {G : ℝ} (hr : ∀ s, R w s = 0 ∨ R w s = 1)
    (hg : ∀ s ∈ Icc 0 T, |γ w s| ≤ G)
    (hi : IntegrableOn (fun s => R w s * γ w s * D.b φ w s) (Ioc 0 T))
    (hj : IntegrableOn (fun s => (R w s * γ w s * D.b φ w s) ^ 2) (Ioc 0 T))
    (hk : IntegrableOn (fun s => R w s * D.b φ w s ^ 2) (Ioc 0 T)) :
    D.pairing (fun z s => R z s * γ z s) φ w ^ 2 ≤ G ^ 2 * D.energy R φ w := by
  have e (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) :
      (R w s * γ w s * x) ^ 2 ≤ G ^ 2 * (R w s * x ^ 2) := by
    rcases hr s with r | r
    · simp [r]
    rw [r, one_mul, one_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg s hs) 2) (sq_nonneg x)
  have bound := setIntegral_mono_on hj (hk.const_mul (G ^ 2)) measurableSet_Ioc
    (fun s hs => e s (Ioc_subset_Icc_self hs) (D.b φ w s))
  rw [integral_const_mul] at bound
  apply (visit_jensen hT (R w T * γ w T * D.bT φ w) hi hj).trans
  unfold energy
  rw [← mul_div_assoc, mul_add]
  exact div_le_div_of_nonneg_right (add_le_add bound (e T ⟨hT, le_rfl⟩ _)) (by positivity)

end Dynamics
end JumpProcess

namespace JumpProcess
variable {S Ω : Type*} {T : ℝ} {m : MeasurableSpace Ω}
  {P : Measure Ω} {F : Filtration ℝ≥0 m}

namespace JumpLaw
variable [MeasurableSpace S] {D : Dynamics Ω S T} (J : JumpLaw P F D)
  {φ : ℝ → S → ℝ} [IsProbabilityMeasure P]
include J

theorem compensated_L2 {H : Mark Ω S} (h : Test F T H) (t : ℝ≥0) :
    MemLp (D.compensated H t) 2 P :=
  (memLp_two_iff_integrable_sq ((J.martingale h).integrable t).aestronglyMeasurable).mpr
    ((J.second _ h).jump_int t)

/-- Pythagoras for the target value-to-go. This one inequality bounds both
the baseline moment and the target innovation bracket. -/
theorem target_bound (hc : ∀ x, ContDiff ℝ 1 (fun s => φ s x))
    (h : Test F T (D.delta φ))
    (had : StronglyMeasurable[F 0] (D.base φ))
    (hm : MemLp (D.base φ) 2 P)
    (hi : ∀ w, IntegrableOn (D.b φ w) (Ioc 0 T))
    (hj : ∀ w, IntegrableOn (fun s => D.b φ w s ^ 2) (Ioc 0 T))
    (he : Integrable (D.energy (fun _ _ => 1) φ) P) :
    moment P (D.base φ) + moment P (D.compensated (D.delta φ) T.toNNReal) ≤
      ∫ w, D.energy (fun _ _ => 1) φ w ∂P := by
  let M := D.compensated (D.delta φ) T.toNNReal
  have hM : MemLp M 2 P := J.compensated_L2 h _
  have hzero : P[M | F 0] =ᵐ[P] 0 := by
    have hz := (J.martingale h).2 0 T.toNNReal bot_le
    refine hz.trans (Eventually.of_forall fun w => ?_)
    simp [Dynamics.compensated, D.jumps_zero J.horizon, D.comp_zero J.horizon]
  have hz : (∫ w, D.base φ w * M w ∂P) = 0 := by
    change ∫ w, (D.base φ * M) w ∂P = 0
    rw [← integral_condExp (F.le 0)]
    apply integral_eq_zero_of_ae
    filter_upwards [condExp_mul_of_stronglyMeasurable_left had (hm.integrable_mul hM)
      (hM.integrable (by norm_num)), hzero] with w hw hw'
    simp [hw, hw']
  have eq : D.future φ 0 = D.base φ + M := by
    ext w
    rw [J.future_decomposition hc h, clock_zero J.horizon, J.dynkin_eq hc h]
    simp [M, Dynamics.base, Dynamics.compensated, D.jumps_zero J.horizon, D.comp_zero J.horizon]
  have ex := moment_expand hm hM 1
  simp only [one_mul, mul_one, hz, mul_zero, add_zero] at ex
  have ex' : moment P (D.base φ + M) = moment P (D.base φ) + moment P M := ex
  rw [← ex', ← eq]
  exact integral_mono (by rw [eq]; exact (hm.add hM).integrable_sq) he
    (fun w => D.future_jensen J.horizon φ w (hi w) (hj w))

end JumpLaw

namespace CAR
variable [IsProbabilityMeasure P] {E : Exit Ω T} {G : MeasurableSpace Ω}
  {Q : @Measure Ω m} (C : CAR P Q E G) (L : ExitLaw P F E)
include C L

/-- Change of measure at an earlier time for adapted trajectory tests. -/
theorem prefix_test {t : ℝ≥0} (ht : t ≤ T.toNNReal) {q : Ω → ℝ}
    (hG : StronglyMeasurable[G] q) (ha : StronglyMeasurable[F t] q)
    (hi : Integrable q Q) (hj : Integrable (q * E.ω T.toNNReal) P) :
    Integrable (q * E.ω t) P ∧ (∫ w, q w ∂Q) = ∫ w, q w * E.ω t w ∂P := by
  have hm := L.doleans.1
  have eq := (condExp_mul_of_stronglyMeasurable_left ha hj (hm.integrable _)).trans
    (EventuallyEq.rfl.mul (hm.2 t _ ht))
  refine ⟨integrable_condExp.congr eq, ?_⟩
  rw [C.test _ hG hi]
  exact (integral_condExp (F.le t) (f := q * E.ω T.toNNReal) (μ := P)).symm.trans
    (integral_congr_ae eq)

theorem baseline {q : Ω → ℝ} (hG : StronglyMeasurable[G] q)
    (ha : StronglyMeasurable[F 0] q) (hi : Integrable q Q)
    (hj : Integrable (q * E.ω T.toNNReal) P) :
    (∫ w, q w ∂Q) = ∫ w, q w ∂P := by
  have he := (C.prefix_test L (t := 0) bot_le hG ha hi hj).2
  simpa [Exit.ω, clock_zero L.horizon, weight, alive, L.positive] using he

end CAR

/-- The trajectory σ-algebra may be smaller than the ambient one. -/
structure Trajectory (Ω : Type*) where
  sigma : MeasurableSpace Ω

/-- A full-data predictable test evaluated on the same trajectories under both laws. -/
structure Transferable (P Q : Measure Ω) (F : Filtration ℝ≥0 m) (E : Exit Ω T)
    (G : Trajectory Ω) (q : Ω → ℝ → ℝ) : Prop where
  trajectory : ∀ s ∈ Icc 0 T, StronglyMeasurable[G.sigma] (fun w => q w s)
  adapted : ∀ s ∈ Icc 0 T, StronglyMeasurable[F s.toNNReal] (fun w => q w s)
  weighted : ∀ s ∈ Icc 0 T, Integrable ((fun w => q w s) * E.ω T.toNNReal) P
  joint : Integrable (Function.uncurry q) (Q.prod (volume.restrict (Ioc 0 T)))

section Comparison

variable {Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {E : Exit Ω T} {G : Trajectory Ω} (C : CAR P Q E G.sigma) (L : ExitLaw P F E)
include C L

/-- An integrated comparison from a pointwise density bound. -/
theorem CAR.compare_time {q p : Ω → ℝ → ℝ} {c : ℝ} (hq : Transferable P Q F E G q)
    (hp : Integrable (Function.uncurry p) (P.prod (volume.restrict (Ioc 0 T))))
    (le : ∀ s ∈ Ioc 0 T, ∀ᵐ w ∂P, p w s ≤ c * (q w s * E.ω s.toNNReal w)) :
    (∫ w, ∫ s in Ioc 0 T, p w s ∂volume ∂P) ≤
      c * (∫ w, ∫ s in Ioc 0 T, q w s ∂volume ∂Q) := by
  rw [integral_integral_swap hp, integral_integral_swap hq.joint, ← integral_const_mul]
  apply integral_mono_ae hp.integral_prod_right (hq.joint.integral_prod_right.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hp.prod_left_ae, hq.joint.prod_left_ae]
    with s hs hps hqs
  have hs' := Ioc_subset_Icc_self hs
  obtain ⟨hi, eq⟩ := C.prefix_test L (Real.toNNReal_mono hs.2)
    (hq.trajectory s hs') (hq.adapted s hs') hqs (hq.weighted s hs')
  change (∫ w, p w s ∂P) ≤ c * (∫ w, q w s ∂Q)
  rw [eq, ← integral_const_mul]
  exact integral_mono_ae hps (hi.const_mul c) (le s hs)

variable [MeasurableSpace S] {D D' : Dynamics Ω S T} {φ : ℝ → S → ℝ}

/-- Under matched on-risk innovations, compare the observed weighted bracket
with the target bracket via predictable change of measure. -/
theorem CAR.bracket_bound {γ : Ω → ℝ → ℝ} {B K : ℝ}
    (J : JumpLaw P F D) (J' : JumpLaw Q F D')
    (h : Test F T (D.delta φ)) (h' : Test F T (D'.delta φ))
    (hg : Pred F T γ) (bound : ∀ w, ∀ s ∈ Icc 0 T, |γ w s| ≤ B)
    (overlap : ∀ s ∈ Ioc 0 T, ∀ᵐ w ∂P, E.R w s ≤ K * E.ω s.toNNReal w)
    (matched : ∀ s ∈ Ioc 0 T, ∀ᵐ w ∂P, E.R w s * D.carré φ w s =
      E.R w s * D'.carré φ w s)
    (tr : Transferable P Q F E G (D'.carré φ))
    (ip : Integrable (Function.uncurry (fun w s =>
      (E.R w s * γ w s) ^ 2 * D.carré φ w s)) (P.prod (volume.restrict (Ioc 0 T)))) :
    moment P (D.transform (fun w s => E.R w s * γ w s) φ T.toNNReal) ≤
      (B ^ 2 * K) * moment Q (D'.compensated (D'.delta φ) T.toNNReal) := by
  unfold moment
  rw [(J.weighted_isometry h (L.risk_pred.mul hg) T.toNNReal).2, J'.isometry h']
  simp only [clock_end L.horizon, Dynamics.compensator]
  apply C.compare_time L tr ip
  intro s hs
  filter_upwards [overlap s hs, matched s hs] with w ho hm
  have hn : 0 ≤ D'.carré φ w s := mul_nonneg
    (integral_nonneg (fun _ => sq_nonneg _)) (J'.nonneg w s (Ioc_subset_Icc_self hs))
  have hr : E.R w s ^ 2 = E.R w s := by unfold Exit.R risk; split <;> norm_num
  have hp : 0 ≤ E.R w s := by unfold Exit.R risk; split <;> norm_num
  have hb : γ w s ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bound w s (Ioc_subset_Icc_self hs)) 2
  rw [mul_pow, hr, mul_comm (E.R w s), mul_assoc, hm]
  calc
    _ ≤ B ^ 2 * (K * E.ω s.toNNReal w * D'.carré φ w s) :=
      mul_le_mul hb (mul_le_mul_of_nonneg_right ho hn) (mul_nonneg hp hn) (sq_nonneg _)
    _ = _ := by ring

end Comparison
end JumpProcess

namespace JumpProcess
variable {S Ω : Type*} {T : ℝ} {m : MeasurableSpace Ω}
  {P : Measure Ω} {F : Filtration ℝ≥0 m}

variable [MeasurableSpace S] {D D' : Dynamics Ω S T} {φ : ℝ → S → ℝ}
  {E : Exit Ω T} {γ : Ω → ℝ → ℝ} {Q : Measure Ω} {G : Trajectory Ω}

def Exit.weighted (E : Exit Ω T) (γ : Ω → ℝ → ℝ) (w : Ω) (s : ℝ) :=
  E.R w s * γ w s

theorem Exit.binary (E : Exit Ω T) (w : Ω) (s : ℝ) :
    E.R w s = 0 ∨ E.R w s = 1 := by unfold Exit.R risk; split <;> simp

theorem Exit.risk_nonneg (E : Exit Ω T) (w : Ω) (s : ℝ) : 0 ≤ E.R w s := by
  rcases E.binary w s with h | h <;> simp [h]

/-- Regularity of the observed terms in the variance inequality. -/
structure ObservedL2 (P : Measure Ω) (D : Dynamics Ω S T) (E : Exit Ω T)
    (φ : ℝ → S → ℝ) (γ : Ω → ℝ → ℝ) : Prop where
  baseline : MemLp (D.base φ) 2 P
  drift : MemLp (D.pairing (E.weighted γ) φ) 2 P
  energy : Integrable (D.energy E.R φ) P
  dt : ∀ w, IntegrableOn (fun s => E.weighted γ w s * (D.path w).dt φ s) (Ioc 0 T)
  weighted : ∀ w, IntegrableOn (fun s => E.weighted γ w s * D.b φ w s) (Ioc 0 T)
  weighted_sq : ∀ w, IntegrableOn (fun s => (E.weighted γ w s * D.b φ w s) ^ 2) (Ioc 0 T)
  risk_sq : ∀ w, IntegrableOn (fun s => E.R w s * D.b φ w s ^ 2) (Ioc 0 T)
  bracket : Integrable (Function.uncurry (fun w s => (E.weighted γ w s) ^ 2 * D.carré φ w s))
    (P.prod (volume.restrict (Ioc 0 T)))

/-- Regularity for the full-data conditional expectation and innovation transfer. -/
structure TargetL2 (P Q : Measure Ω) (F : Filtration ℝ≥0 m) (D' : Dynamics Ω S T)
    (E : Exit Ω T) (G : Trajectory Ω) (φ : ℝ → S → ℝ) : Prop where
  adapted : StronglyMeasurable[F 0] (D'.base φ)
  baseline : MemLp (D'.base φ) 2 Q
  energy : Integrable (D'.energy (fun _ _ => 1) φ) Q
  running : ∀ w, IntegrableOn (D'.b φ w) (Ioc 0 T)
  running_sq : ∀ w, IntegrableOn (fun s => D'.b φ w s ^ 2) (Ioc 0 T)
  bracket : Transferable P Q F E G (D'.carré φ)

theorem ObservedL2.drift_bound (O : ObservedL2 P D E φ γ) (hT : 0 ≤ T)
    {B : ℝ} (bound : ∀ w, ∀ s ∈ Icc 0 T, |γ w s| ≤ B) :
    moment P (D.pairing (E.weighted γ) φ) ≤ B ^ 2 * (∫ w, D.energy E.R φ w ∂P) := by
  rw [← integral_const_mul]
  exact integral_mono O.drift.integrable_sq (O.energy.const_mul _) fun w =>
    D.pairing_jensen hT φ w (E.binary w) (bound w) (O.weighted w) (O.weighted_sq w) (O.risk_sq w)

private theorem combine {x y z : Ω → ℝ} (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hz : MemLp z 2 P)
    {B K Cstar V : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K) (hc : 0 ≤ Cstar)
    (bx : moment P x ≤ Cstar * V) (by' : moment P y ≤ B ^ 2 * V)
    (bz : moment P z ≤ B ^ 2 * K * (Cstar * V)) :
    rms P (y - z - x) ≤ (Real.sqrt Cstar + B * (1 + Real.sqrt (K * Cstar))) * Real.sqrt V := by
  have ex : rms P x ≤ Real.sqrt Cstar * Real.sqrt V := by
    rw [← Real.sqrt_mul hc]
    exact Real.sqrt_le_sqrt bx
  have ey : rms P y ≤ B * Real.sqrt V := by
    simpa only [rms, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hb] using Real.sqrt_le_sqrt by'
  have ez : rms P z ≤ B * Real.sqrt (K * Cstar) * Real.sqrt V := by
    rw [show B ^ 2 * K * (Cstar * V) = (B ^ 2 * (K * Cstar)) * V by ring] at bz
    simpa only [rms, Real.sqrt_mul (mul_nonneg (sq_nonneg B) (mul_nonneg hk hc)),
      Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hb] using Real.sqrt_le_sqrt bz
  apply (rms_sub (hy.sub hz) hx).trans
  apply (add_le_add ((rms_sub hy hz).trans (add_le_add ey ez)) ex).trans
  exact le_of_eq (by ring)

/-- Part 4. The marginal domination hypothesis is tested on b², including
the atom. The overlap and matched bracket hypotheses are pointwise in time.
B may be any uniform bound on the predictable weight. -/
theorem variance_domination [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (car : CAR P Q E G.sigma) (L : ExitLaw P F E) (J : JumpLaw P F D)
    (J' : JumpLaw Q F D') (hc : ∀ x, ContDiff ℝ 1 (fun s => φ s x))
    (h : Test F T (D.delta φ)) (h' : Test F T (D'.delta φ)) (hg : Pred F T γ)
    (O : ObservedL2 P D E φ γ) (A : TargetL2 P Q F D' E G φ)
    {B K Cstar : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K) (hs : 0 ≤ Cstar)
    (bound : ∀ w, ∀ s ∈ Icc 0 T, |γ w s| ≤ B)
    (initial : moment P (D.base φ) = moment Q (D'.base φ))
    (overlap : ∀ s ∈ Ioc 0 T, ∀ᵐ w ∂P, E.R w s ≤ K * E.ω s.toNNReal w)
    (matched : ∀ s ∈ Ioc 0 T, ∀ᵐ w ∂P, E.R w s * D.carré φ w s =
      E.R w s * D'.carré φ w s)
    (dom : (∫ w, D'.energy (fun _ _ => 1) φ w ∂Q) ≤
      Cstar * (∫ w, D.energy E.R φ w ∂P)) :
    rms P (D.residual (E.weighted γ) φ) ≤
      (Real.sqrt Cstar + B * (1 + Real.sqrt (K * Cstar))) * D.normM P E.R φ := by
  have hw : Pred F T (E.weighted γ) := L.risk_pred.mul hg
  have eq : D.residual (E.weighted γ) φ = D.pairing (E.weighted γ) φ -
      D.transform (E.weighted γ) φ T.toNNReal - D.base φ := by
    ext w
    exact congrArg (· - D.base φ w) (J.decompose h hw O.dt w)
  rw [eq]
  have total := (J'.target_bound hc h' A.adapted A.baseline A.running A.running_sq A.energy).trans dom
  have hx := (le_add_of_nonneg_right (moment_nonneg _ _)).trans total
  have hz := (le_add_of_nonneg_left (moment_nonneg _ _)).trans total
  have hz' := car.bracket_bound L J J' h h' hg bound overlap matched A.bracket O.bracket
  exact combine O.baseline O.drift (J.compensated_L2 (h.scale_test hw) _) hb hk hs
    (initial.le.trans hx) (O.drift_bound J.horizon bound)
    (hz'.trans (mul_le_mul_of_nonneg_left hz (mul_nonneg (sq_nonneg B) hk)))

end JumpProcess

namespace JumpProcess
variable {S Ω : Type*} {T : ℝ} {m : MeasurableSpace Ω}
  {P : Measure Ω} {F : Filtration ℝ≥0 m}

open scoped Topology

namespace Path
variable [TopologicalSpace S] (X : Path S T)

theorem pre_limit (t : ℝ) : Tendsto X.post (𝓝[<] t) (𝓝 (X.pre t)) := by
  have e : ∀ᶠ s in 𝓝 t, ∀ u ∈ X.times, u < t → u < s := by
    rw [eventually_all_finset]
    intro u _
    by_cases hu : u < t
    · exact (eventually_gt_nhds hu).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => False.elim (hu h)
  apply tendsto_const_nhds.congr'
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hst
  exact X.gap s t hst fun u hu h => (hs u hu h.2).asymm h.1

theorem cadlag : IsCadlag X.post := by
  refine ⟨fun t => ?_, fun t => ⟨_, X.pre_limit t⟩⟩
  have e : ∀ᶠ s in 𝓝 t, ∀ u ∈ X.times, t < u → s < u := by
    rw [eventually_all_finset]
    intro u _
    by_cases hu : t < u
    · exact (eventually_lt_nhds hu).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => False.elim (hu h)
  apply tendsto_const_nhds.congr'
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hts
  have ho : s ∉ X.times := fun h => (hs s h hts).false
  rw [X.off s ho, X.gap t s hts (fun u hu h => (hs u hu h.1).asymm h.2)]

theorem left_limit [T2Space S] (t : ℝ) : Function.leftLim X.post t = X.pre t :=
  leftLim_eq_of_tendsto (X.pre_limit t)

end Path

namespace JumpLaw
variable [ms : MeasurableSpace S] {D : Dynamics Ω S T} (J : JumpLaw P F D)
include J

/-- Bounded measurable tests of the state yield admissible predictable marks.
This deliberately allows the state space to be uncountable. -/
theorem delta_test {φ : ℝ → S → ℝ} (hp : Measurable (Function.uncurry φ))
    {B : ℝ} (hb : ∀ s ∈ Icc 0 T, ∀ x, |φ s x| ≤ B) : Test F T (D.delta φ) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hs := time_measurable F
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × S => (z.1.1 : ℝ)) := hs.comp measurable_fst
  refine ⟨(hp.comp (ht.prodMk measurable_snd)).sub
    (hp.comp (ht.prodMk (J.pre.comp measurable_fst))), 2 * B, fun w s h y => ?_⟩
  exact (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (hb _ h _) (hb _ h _))

theorem no_fixed (t : ℝ) : ∀ᵐ w ∂P, t ∉ (D.path w).times := by
  let H : Mark Ω S := fun _ s _ => if s = t then 1 else 0
  have h : Test F T H := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    refine ⟨?_, 1, fun _ _ _ _ => by unfold H; split <;> simp⟩
    exact Measurable.ite (measurableSet_eq_fun ((time_measurable F).comp measurable_fst)
      measurable_const) measurable_const measurable_const
  have eq : ∀ w, D.compensator H T.toNNReal w = 0 := by
    intro w
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ t from by simp [ae_iff])] with s hs
    simp [Dynamics.density, H, hs]
  have hn : 0 ≤ D.jumps H T.toNNReal := by
    intro w
    exact Finset.sum_nonneg fun _ _ => by unfold H; split <;> norm_num
  have he := (integral_eq_zero_iff_of_nonneg hn
    ((J.first _ h).jump_int _)).mp (by rw [J.compensation h]; simp [eq])
  filter_upwards [he] with w hw hmem
  simp [Dynamics.jumps, H, clock_end J.horizon, hmem] at hw

theorem no_fixed_state (t : ℝ) : ∀ᵐ w ∂P, (D.path w).post t = (D.path w).pre t := by
  filter_upwards [J.no_fixed t] with w hw
  exact (D.path w).off _ hw

theorem pred_bracket_density {φ : ℝ → S → ℝ} (h : Test F T (D.delta φ))
    {g : Ω → ℝ → ℝ} (hg : Pred F T g) :
    Measurable[F.predictable] (fun z : ℝ≥0 × Ω => g z.2 z.1 ^ 2 * D.carré φ z.2 z.1) :=
  (hg.meas.pow_const 2).mul (J.predictable _ h.square_test)

end JumpLaw

namespace ExitLaw
variable {E : Exit Ω T} (L : ExitLaw P F E)
include L

/-- For nonnegative leaving intensity the overlap constant K can be one.
The upper bound implies the marginal domination constant exp(BT). -/
theorem likelihood_bounds {B : ℝ} (bound : ∀ w, ∀ s ∈ Icc 0 T, E.l w s ≤ B)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∀ᵐ w ∂P, E.R w t ≤ E.ω t.toNNReal w ∧
      E.ω t.toNNReal w ≤ Real.exp (T * B) * E.R w t := by
  filter_upwards [L.no_fixed t ht.2] with w hw
  have e : clock T t.toNNReal = t := by
    rw [clock, Real.coe_toNNReal _ ht.1, min_eq_left ht.2]
  rw [Exit.ω, e]
  rcases lt_or_gt_of_ne hw with hw | hw
  · simp [Exit.R, risk, weight, alive, hw.not_ge, hw.not_gt]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    ((L.integrable w).1.mono_set (Ioc_subset_Ioc_right ht.2))
  have hn : 0 ≤ ∫ s in (0 : ℝ)..t, E.l w s :=
    intervalIntegral.integral_nonneg ht.1 fun s h => L.nonneg w s ⟨h.1, h.2.trans ht.2⟩
  have hu := intervalIntegral.integral_mono_on ht.1 hi
    (intervalIntegrable_const (c := B)) fun s h => bound w s ⟨h.1, h.2.trans ht.2⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hu
  simp only [Exit.R, risk, weight, alive, hw.le, hw, ↓reduceIte, one_mul, mul_one, growth]
  exact ⟨Real.one_le_exp_iff.mpr hn, Real.exp_le_exp.mpr
    (hu.trans (mul_le_mul_of_nonneg_right ht.2 ((L.nonneg w t ht).trans (bound w t ht))))⟩

end ExitLaw
end JumpProcess

namespace JumpProcess
variable {S Ω : Type*} {T : ℝ} {m : MeasurableSpace Ω}
  {P : Measure Ω} {F : Filtration ℝ≥0 m}

/-! ## State-only balance

A conditional projection on the risk set preserves pairings with any test
measurable in the conditioning state. Apply this separately at each time and
at the terminal atom. The trajectory version of the projection for a state X
is supplied by `CAR.marginal_riesz`, taking σ to be the pullback along X. -/

variable {E : Exit Ω T} {γ : Ω → ℝ → ℝ}

/-- The conditional mean on the risk set, evaluated on the original space. -/
structure Projection (P : Measure Ω) (E : Exit Ω T) (γ : Ω → ℝ → ℝ)
    (s : ℝ) (σ : MeasurableSpace Ω) : Prop where
  sub : σ ≤ m
  measurable : MeasurableSet[m] {w | s ≤ E.τ w}
  integrable : IntegrableOn (fun w => E.A w s) {w | s ≤ E.τ w} P
  conditional : (P.restrict {w | s ≤ E.τ w})[(fun w => E.A w s) | σ] =ᵐ[P.restrict {w | s ≤ E.τ w}]
    (fun w => γ w s)

theorem Projection.test [IsProbabilityMeasure P] {s : ℝ} {σ : MeasurableSpace Ω}
    (p : Projection P E γ s σ) {q : Ω → ℝ} (hq : StronglyMeasurable[σ] q)
    (hi : IntegrableOn (fun w => E.A w s * q w) {w | s ≤ E.τ w} P) :
    (∫ w, E.weighted γ w s * q w ∂P) = ∫ w, E.weighted E.A w s * q w ∂P := by
  let R := {w | s ≤ E.τ w}
  let μ := P.restrict R
  have red (g : Ω → ℝ → ℝ) : (∫ w, E.weighted g w s * q w ∂P) =
      ∫ w, g w s * q w ∂μ := by
    unfold μ
    rw [← integral_indicator (show MeasurableSet[m] R from p.measurable)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases h : s ≤ E.τ w <;> simp [Exit.weighted, Exit.R, risk, indicator, R, h]
  rw [red, red]
  have e := condExp_mul_of_stronglyMeasurable_right (μ := μ) (f := fun w => E.A w s)
    hq hi p.integrable
  have ec := e.trans (p.conditional.mul (EventuallyEq.rfl (f := q)))
  exact (integral_congr_ae ec).symm.trans (integral_condExp p.sub)

variable [MeasurableSpace S] {D : Dynamics Ω S T} {φ : ℝ → S → ℝ}

/-- Integrability for interchanging the time and trajectory integrals. -/
structure Pairable (P : Measure Ω) (D : Dynamics Ω S T) (φ : ℝ → S → ℝ)
    (g : Ω → ℝ → ℝ) : Prop where
  time : Integrable (Function.uncurry (fun w s => g w s * D.b φ w s))
    (P.prod (volume.restrict (Ioc 0 T)))
  atom : Integrable (fun w => g w T * D.bT φ w) P
  dt : ∀ w, IntegrableOn (fun s => g w s * (D.path w).dt φ s) (Ioc 0 T)

variable [IsProbabilityMeasure P]

theorem Pairable.expectation {g : Ω → ℝ → ℝ} (p : Pairable P D φ g) :
    Integrable (D.pairing g φ) P ∧
    (∫ w, D.pairing g φ w ∂P) =
      ((∫ s in Ioc 0 T, ∫ w, g w s * D.b φ w s ∂P ∂volume) +
        (∫ w, g w T * D.bT φ w ∂P)) / (T + 1) := by
  have hi : Integrable (fun w => ∫ s in Ioc 0 T, g w s * D.b φ w s) P :=
    p.time.integral_prod_left
  refine ⟨(hi.add p.atom).div_const _, ?_⟩
  unfold Dynamics.pairing
  rw [integral_div, integral_add hi p.atom, integral_integral_swap p.time]

/-- Marginalized weights preserve the population Bellman functional. The
conditioning σ-field can be generated by the pre-jump state at each time. -/
theorem marginalized_pairing (J : JumpLaw P F D) (L : ExitLaw P F E)
    (h : Test F T (D.delta φ)) (hg : Pred F T γ)
    (p : Pairable P D φ (E.weighted γ)) (a : Pairable P D φ (E.weighted E.A))
    {σ : ℝ → MeasurableSpace Ω} (proj : ∀ s ∈ Icc 0 T, Projection P E γ s (σ s))
    (state : ∀ s ∈ Ioc 0 T, StronglyMeasurable[σ s] (fun w => D.b φ w s))
    (terminal : StronglyMeasurable[σ T] (D.bT φ))
    (hi : ∀ s ∈ Ioc 0 T, IntegrableOn (fun w => E.A w s * D.b φ w s) {w | s ≤ E.τ w} P)
    (ht : IntegrableOn (fun w => E.A w T * D.bT φ w) {w | T ≤ E.τ w} P) :
    (∫ w, (D.path w).pair (E.weighted γ w) φ ∂P) =
      ∫ w, (D.path w).pair (E.weighted E.A w) φ ∂P := by
  have hw : Pred F T (E.weighted γ) := L.risk_pred.mul hg
  have ha : Pred F T (E.weighted E.A) := L.risk_pred.mul L.growth_pred
  rw [J.bellman_drift h hw p.dt p.expectation.1, J.bellman_drift h ha a.dt a.expectation.1,
    p.expectation.2, a.expectation.2, (proj T ⟨J.horizon, le_rfl⟩).test terminal ht]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
    (proj s (Ioc_subset_Icc_self hs)).test (state s hs) (hi s hs)

/-- The projected and pathwise imbalances have the same expectation.
Use `marginalized_pairing` and `ExitLaw.orthogonality` for the two identities. -/
theorem marginalized_orthogonality (J : JumpLaw P F D) (L : ExitLaw P F E)
    (h : Test F T (D.delta φ)) (hg : Pred F T γ)
    (p : Pairable P D φ (E.weighted γ)) (a : Pairable P D φ (E.weighted E.A))
    (h0 : Integrable (D.base φ) P)
    (equal : (∫ w, (D.path w).pair (E.weighted γ w) φ ∂P) =
      ∫ w, (D.path w).pair (E.weighted E.A w) φ ∂P)
    (centered : (∫ w, imbalance (D.path w) (E.weighted E.A w) φ ∂P) = 0) :
    (∫ w, imbalance (D.path w) (E.weighted γ w) φ ∂P) = 0 := by
  have hi (g : Ω → ℝ → ℝ) (hp : Pairable P D φ (E.weighted g)) (hx : Pred F T g) :
      Integrable (fun w => (D.path w).pair (E.weighted g w) φ) P := by
    have hw : Pred F T (E.weighted g) := L.risk_pred.mul hx
    simp_rw [J.decompose h hw hp.dt]
    exact hp.expectation.1.sub ((J.martingale (h.scale_test hw)).integrable _)
  unfold imbalance at *
  unfold Dynamics.base at h0
  rw [integral_sub h0 (hi _ a L.growth_pred)] at centered
  rw [integral_sub h0 (hi _ p hg), equal, centered]

/-- The observed drift pairing uses the target operator whenever the two
generators agree on risk. Outside the risk set the laws can differ. -/
theorem matched_drift (J : JumpLaw P F D) (L : ExitLaw P F E)
    (h : Test F T (D.delta φ)) (hg : Pred F T γ)
    (p : Pairable P D φ (E.weighted γ)) {D' : Dynamics Ω S T}
    (path : D'.path = D.path)
    (matchOn : ∀ᵐ w ∂P, ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      E.R w s = 1 → D.generator φ w s = D'.generator φ w s) :
    (∫ w, (D.path w).pair (E.weighted γ w) φ ∂P) =
      ∫ w, D'.pairing (E.weighted γ) φ w ∂P := by
  have hw : Pred F T (E.weighted γ) := L.risk_pred.mul hg
  rw [J.bellman_drift h hw p.dt p.expectation.1]
  apply integral_congr_ae
  filter_upwards [matchOn] with w hw'
  rw [D.pairing_eq J.horizon, D'.pairing_eq J.horizon]
  unfold Dynamics.terminal
  rw [path]
  congr 1
  apply integral_congr_ae
  filter_upwards [hw'] with s hs
  rcases E.binary w s with hr | hr
  · simp [Exit.weighted, hr]
  · simp only [Dynamics.drift, path, hs hr]

end JumpProcess

end
