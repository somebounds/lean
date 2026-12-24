module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Probability.ConditionalExpectation

/-!
# Variance of tangent sequences

The covariance matrix of the decoupled sequence is the sum of the covariance
matrices of the predictors and the original prediction errors. Summing entries
gives the variance identity. The variance of the difference between the two
sums is nonnegative, which gives the factor two.

See de la Peña et al., DOI 10.1214/26-ECP798, Theorems 3.3–3.4 and Remark 3.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace SomeBounds.Decoupling.TangentVariance

variable {Ω : Type*} {G : MeasurableSpace Ω}
variable [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {F : Filtration ℕ m} {d e : Fin n → Ω → ℝ}

/-- Tangency and conditional factorization, stated for integrable and L² tests respectively. -/
structure Hypotheses (μ : Measure Ω) (F : Filtration ℕ m) (G : MeasurableSpace Ω)
    (d e : Fin n → Ω → ℝ) : Prop where
  sub : G ≤ m
  hd : ∀ i, MemLp (d i) 2 μ
  he : ∀ i, MemLp (e i) 2 μ
  md : ∀ i, Measurable[F (i.val + 1)] (d i)
  me : ∀ i, Measurable[F (i.val + 1)] (e i)
  law : ∀ i (f : ℝ → ℝ), Measurable f → Integrable (f ∘ d i) μ → Integrable (f ∘ e i) μ →
    μ[f ∘ d i | F i.val] =ᵐ[μ] μ[f ∘ e i | F i.val] ∧
    μ[f ∘ e i | F i.val] =ᵐ[μ] μ[f ∘ e i | G]
  factor : ∀ i j, i ≠ j → ∀ f g : ℝ → ℝ, Measurable f → Measurable g →
    MemLp (f ∘ e i) 2 μ → MemLp (g ∘ e j) 2 μ →
    μ[(f ∘ e i) * (g ∘ e j) | G] =ᵐ[μ] μ[f ∘ e i | G] * μ[g ∘ e j | G]

def predictor (μ : Measure Ω) (F : Filtration ℕ m) (d : Fin n → Ω → ℝ) (i : Fin n) :=
  μ[d i | F i.val]

private lemma project {x y : Ω → ℝ} (hG : G ≤ m) (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hm : Measurable[G] x) : cov[x, y; μ] = cov[x, μ[y | G]; μ] := by
  rw [covariance_eq_sub hx hy, covariance_eq_sub hx (hy.condExp (by norm_num)),
    integral_condExp hG, ← integral_condExp hG (f := x * y)]
  exact congrArg (· - μ[x] * μ[y]) (integral_congr_ae
    (condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable
      (hx.integrable_mul hy) (hy.integrable (by norm_num))))

variable (h : Hypotheses μ F G d e)
include h

private lemma mean (i : Fin n) : μ[e i] = μ[d i] := by
  have H := (h.law i id measurable_id ((h.hd i).integrable (by norm_num))
    ((h.he i).integrable (by norm_num))).1
  rw [← integral_condExp (F.le i.val) (f := e i), ← integral_condExp (F.le i.val) (f := d i)]
  exact integral_congr_ae H.symm

/-- Off the diagonal, the prediction errors are orthogonal by adaptedness.
On the diagonal, projection and equality of the second moments suffice. -/
private lemma pair (i j : Fin n) :
    cov[e i, e j; μ] = cov[predictor μ F d i, predictor μ F d j; μ] +
      cov[d i - predictor μ F d i, d j - predictor μ F d j; μ] := by
  let a := predictor μ F d
  have ha (k) : MemLp (a k) 2 μ := (h.hd k).condExp (by norm_num)
  have ma (k) : Measurable[F k.val] (a k) := stronglyMeasurable_condExp.measurable
  have cross (k l : Fin n) (hkl : k < l) : cov[d k - a k, d l - a l; μ] = 0 := by
    have hm : Measurable[F l.val] (d k - a k) :=
      ((h.md k).mono (F.mono (show k.val + 1 ≤ l.val from hkl)) le_rfl).sub
        ((ma k).mono (F.mono (Nat.le_of_lt hkl)) le_rfl)
    have hx := (h.hd k).sub (ha k)
    rw [covariance_sub_right hx (h.hd l) (ha l), project (F.le l.val) hx (h.hd l) hm]
    exact sub_self _
  change _ = cov[a i, a j; μ] + cov[d i - a i, d j - a j; μ]
  by_cases hij : i = j
  · subst j
    have sq : μ[e i ^ 2] = μ[d i ^ 2] := by
      have H := (h.law i (fun x => x ^ 2) (measurable_id.pow_const 2)
        (h.hd i).integrable_sq (h.he i).integrable_sq).1
      rw [← integral_condExp (F.le i.val) (f := e i ^ 2),
        ← integral_condExp (F.le i.val) (f := d i ^ 2)]
      exact integral_congr_ae H.symm
    have p : cov[a i, d i; μ] = cov[a i, a i; μ] :=
      project (F.le i.val) (ha i) (h.hd i) (ma i)
    rw [covariance_self (h.he i).aemeasurable, covariance_self (ha i).aemeasurable,
      covariance_self ((h.hd i).sub (ha i)).aemeasurable, variance_sub (h.hd i) (ha i),
      covariance_comm, p, covariance_self (ha i).aemeasurable,
      variance_eq_sub (h.he i), variance_eq_sub (h.hd i), sq, mean h i]
    ring
  · have hz : cov[d i - a i, d j - a j; μ] = 0 := by
      rcases lt_or_gt_of_ne hij with hl | hl
      · exact cross i j hl
      · rw [covariance_comm, cross j i hl]
    have H (k) : μ[e k | G] =ᵐ[μ] a k := by
      obtain ⟨l,r⟩ := h.law k id measurable_id ((h.hd k).integrable (by norm_num))
        ((h.he k).integrable (by norm_num))
      exact (l.trans r).symm
    have p : μ[e i * e j] = μ[a i * a j] := by
      rw [← integral_condExp h.sub (f := e i * e j)]
      exact integral_congr_ae ((h.factor i j hij id id measurable_id measurable_id
        (h.he i) (h.he j)).trans ((H i).mul (H j)))
    have q (k) : μ[a k] = μ[d k] := integral_condExp (F.le k.val)
    rw [hz, add_zero, covariance_eq_sub (h.he i) (h.he j), covariance_eq_sub (ha i) (ha j),
      p, q, q, mean h i, mean h j]

omit h in
private lemma sum_mean {x : Fin n → Ω → ℝ} (hx : ∀ i, MemLp (x i) 2 μ) :
    μ[∑ i, x i] = ∑ i, μ[x i] := by
  simp only [Finset.sum_apply]
  exact integral_finsetSum _ fun i _ => (hx i).integrable (by norm_num)

private lemma zero_mean :
    μ[∑ i, (d i - predictor μ F d i)] = 0 := by
  unfold predictor
  rw [sum_mean (fun i => (h.hd i).sub ((h.hd i).condExp (m := F i.val) (by norm_num)))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_sub' ((h.hd i).integrable (by norm_num)) integrable_condExp,
    integral_condExp (F.le i.val), sub_self]

/-- Variance decomposition without a centering assumption. -/
theorem variance_identity :
    Var[∑ i, e i; μ] = Var[∑ i, predictor μ F d i; μ] +
      μ[(∑ i, (d i - predictor μ F d i)) ^ 2] := by
  have ha (i) : MemLp (predictor μ F d i) 2 μ := (h.hd i).condExp (by norm_num)
  have hr (i) := (h.hd i).sub (ha i)
  have hrs := memLp_finsetSum' Finset.univ (fun i _ => hr i)
  have hv := variance_eq_sub hrs
  rw [zero_mean h, zero_pow (by decide : 2 ≠ 0), sub_zero] at hv
  rw [← hv, variance_sum h.he, variance_sum ha, variance_sum hr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => pair h i j

/-- Sharp variance comparison for tangent sequences. -/
theorem variance_le : Var[∑ i, d i; μ] ≤ 2 * Var[∑ i, e i; μ] := by
  have ha (i) : MemLp (predictor μ F d i) 2 μ := (h.hd i).condExp (by norm_num)
  have A := memLp_finsetSum' Finset.univ (fun i _ => ha i)
  have R := memLp_finsetSum' Finset.univ (fun i _ => (h.hd i).sub (ha i))
  have hv := variance_eq_sub R
  rw [zero_mean h, zero_pow (by decide : 2 ≠ 0), sub_zero] at hv
  have hs := variance_add A R
  rw [Finset.sum_sub_distrib, add_sub_cancel, ← Finset.sum_sub_distrib] at hs
  have hn := variance_sub A R
  have hp := variance_nonneg ((∑ i, predictor μ F d i) -
    (∑ i, (d i - predictor μ F d i))) μ
  rw [hn] at hp
  rw [variance_identity h, ← hv, hs]
  linarith

/-- The common mean yields a correction to the raw second moment bound. -/
theorem second_moment_le :
    μ[(∑ i, d i) ^ 2] ≤ 2 * μ[(∑ i, e i) ^ 2] - μ[∑ i, e i] ^ 2 := by
  have H := variance_le h
  rw [variance_eq_sub (memLp_finsetSum' _ (fun i _ => h.hd i)),
    variance_eq_sub (memLp_finsetSum' _ (fun i _ => h.he i)),
    sum_mean h.hd, sum_mean h.he] at H
  rw [sum_mean h.he]
  simp_rw [mean h] at H ⊢
  linarith

omit h

namespace Sharp

/-- Reveal both signs simultaneously at time one. -/
def reveal (m : MeasurableSpace Ω) : Filtration ℕ m where
  seq i := if i = 0 then ⊥ else m
  mono' := by
    intro i j hij
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, show j ≠ 0 by omega]
  le' i := by split <;> simp

open scoped ENNReal

def coin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := by
  constructor
  simp [coin, ENNReal.inv_two_add_inv_two]

def P := coin.prod coin

instance : IsProbabilityMeasure P := by unfold P; infer_instance

def sign (b : Bool) : ℝ := if b then 1 else -1
def X (w : Bool × Bool) := sign w.1
def Y (w : Bool × Bool) := sign w.2
def D (_ : Fin 2) := X
def E (i : Fin 2) := if i = 0 then Y else X
abbrev info := MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)

theorem independent : IndepFun X Y P :=
  indepFun_prod (measurable_of_countable sign) (measurable_of_countable sign)

theorem fair (f : ℝ → ℝ) :
    P[f ∘ X] = (f 1 + f (-1)) / 2 ∧ P[f ∘ Y] = (f 1 + f (-1)) / 2 := by
  have H : coin[f ∘ sign] = (f 1 + f (-1)) / 2 := by
    unfold coin
    rw [integral_smul_measure, integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_dirac, integral_dirac]
    simp [sign]
    ring
  change (∫ w, (f ∘ sign) w.1 ∂coin.prod coin) = _ ∧
    (∫ w, (f ∘ sign) w.2 ∂coin.prod coin) = _
  rw [integral_fun_fst, integral_fun_snd, H]
  simp only [probReal_univ, one_smul, and_self]

private lemma hx : MemLp X 2 P := by
  apply MemLp.of_bound (measurable_of_countable X).aestronglyMeasurable 1
  exact .of_forall fun w => by simp [X, sign]; split <;> simp

private lemma hy : MemLp Y 2 P := by
  apply MemLp.of_bound (measurable_of_countable Y).aestronglyMeasurable 1
  exact .of_forall fun w => by simp [Y, sign]; split <;> simp

theorem satisfies : Hypotheses P (reveal inferInstance) info D E := by
  have hX : Measurable X := measurable_of_countable X
  have hY : Measurable Y := measurable_of_countable Y
  have sub : info ≤ inferInstanceAs (MeasurableSpace (Bool × Bool)) := hX.comap_le
  have mx : Measurable[info] X := Measurable.of_comap_le le_rfl
  refine ⟨sub, fun _ => hx, ?_, fun _ => hX, fun i => measurable_of_countable (E i), ?_, ?_⟩
  · intro i
    unfold E
    split
    · exact hy
    · exact hx
  · intro i f hf hd he
    fin_cases i
    · change P[f ∘ X | ⊥] =ᵐ[P] P[f ∘ Y | ⊥] ∧ P[f ∘ Y | ⊥] =ᵐ[P] P[f ∘ Y | info]
      rw [condExp_bot, condExp_bot, (fair f).1, ← (fair f).2]
      exact ⟨.rfl, (condExp_indep_eq hY.comap_le sub
        (hf.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable independent.symm).symm⟩
    · change P[f ∘ X | inferInstance] =ᵐ[P] P[f ∘ X | inferInstance] ∧
        P[f ∘ X | inferInstance] =ᵐ[P] P[f ∘ X | info]
      refine ⟨.rfl, ?_⟩
      have H : Integrable (f ∘ X) P := hd
      exact Filter.EventuallyEq.of_eq
        ((condExp_of_stronglyMeasurable le_rfl (hf.comp hX).stronglyMeasurable H).trans
          (condExp_of_stronglyMeasurable sub (hf.comp mx).stronglyMeasurable H).symm)
  · intro i j hij f g hf hg hf2 hg2
    by_cases hi : i = 0
    · have hj : j ≠ 0 := by grind
      have mg : StronglyMeasurable[info] (g ∘ E j) := by
        simpa [E, hj] using (hg.comp mx).stronglyMeasurable
      rw [condExp_of_stronglyMeasurable sub mg (hg2.integrable (by norm_num))]
      exact condExp_mul_of_aestronglyMeasurable_right mg.aestronglyMeasurable
        (hf2.integrable_mul hg2) (hf2.integrable (by norm_num))
    · have mf : StronglyMeasurable[info] (f ∘ E i) := by
        simpa [E, hi] using (hf.comp mx).stronglyMeasurable
      rw [condExp_of_stronglyMeasurable sub mf (hf2.integrable (by norm_num))]
      exact condExp_mul_of_stronglyMeasurable_left mf (hf2.integrable_mul hg2)
        (hg2.integrable (by norm_num))

/-- Both sharp bounds are attained on the same four atoms. -/
theorem equality :
    Var[∑ i, D i; P] = 4 ∧ Var[∑ i, E i; P] = 2 ∧
    P[(∑ i, D i) ^ 2] = 4 ∧ P[(∑ i, E i) ^ 2] = 2 ∧ P[∑ i, E i] = 0 := by
  have m1 : P[X] = 0 ∧ P[Y] = 0 := by
    simpa using fair id
  have m2 : P[X ^ 2] = 1 ∧ P[Y ^ 2] = 1 := by
    have H := fair (fun x => x ^ 2)
    norm_num at H
    exact H
  have vx : Var[X; P] = 1 := by rw [variance_eq_sub hx, m1.1, m2.1]; norm_num
  have vy : Var[Y; P] = 1 := by rw [variance_eq_sub hy, m1.2, m2.2]; norm_num
  have vd : Var[X + X; P] = 4 := by
    rw [variance_add hx hx, covariance_self hx.aemeasurable, vx]; norm_num
  have ve : Var[Y + X; P] = 2 := by
    rw [variance_add hy hx, independent.symm.covariance_eq_zero hy hx, vx, vy]; norm_num
  simp only [Fin.sum_univ_two]
  change Var[X + X; P] = 4 ∧ Var[Y + X; P] = 2 ∧ P[(X + X) ^ 2] = 4 ∧
    P[(Y + X) ^ 2] = 2 ∧ P[Y + X] = 0
  refine ⟨vd, ve, ?_⟩
  have ix := hx.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have iy := hy.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [variance_eq_sub (hx.add hx), integral_add' ix ix, m1.1] at vd
  rw [variance_eq_sub (hy.add hx), integral_add' iy ix, m1.1, m1.2] at ve
  rw [integral_add' iy ix, m1.1, m1.2]
  norm_num at vd ve ⊢
  exact ⟨vd, ve⟩

end Sharp
end SomeBounds.Decoupling.TangentVariance
