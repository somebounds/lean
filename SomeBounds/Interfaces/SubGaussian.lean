import SomeBounds.Vendor.SLT.SubGaussian
import SomeBounds.Stochastic.StoppedClockChaining
import SomeBounds.EmpiricalProcess.MultiplierProcess
import SomeBounds.Matrix.QuadraticDecoupling
import SomeBounds.Concentration.MartingaleConcentration
import SomeBounds.Chaining.FiniteDudley
import SomeBounds.Chaining.DirksenMoments
import SomeBounds.Concentration.Hoeffding

/-! # Sub-Gaussian variables, increments and rows

The scalar parameter is a variance proxy. The process parameter and SLT's
`HasSubGaussianPsi2Bound` are MGF-based scales (with `K > 0`). By contrast,
`GenericChaining.HasPsi2Bound` (used in the chaining and row APIs) is the
exponential-square Orlicz condition `∫ exp ((X / L)²) ≤ 2` (with `L = 0 → X = 0` a.s.).
The `OrliczConversions` section below exposes the two-way conversions between
`GenericChaining.HasPsi2Bound` and `HasSubgaussianMGF` / `IsSubGaussian`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
namespace SomeBounds.SubGaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {X Y : Ω → ℝ} {v w : ℝ}

/-- Exponential integrability and the two-sided MGF bound at variance proxy `v`. -/
abbrev IsSubGaussian (P : Measure Ω) (X : Ω → ℝ) (v : ℝ) :=
  StoppedClockChaining.SG P X v

theorem iff_stoppedClock_SG :
    IsSubGaussian P X v ↔ StoppedClockChaining.SG P X v := Iff.rfl

alias mono := StoppedClockChaining.SG.mono
alias congr := StoppedClockChaining.SG.congr
alias integrable := StoppedClockChaining.SG.integrable

theorem ofMGF {c : ℝ≥0} (h : HasSubgaussianMGF X c P) : IsSubGaussian P X c := by
  intro l
  exact ⟨h.integrable_exp_mul l, by rw [mul_comm (l^2)]; exact h.mgf_le l⟩

theorem ofMGF_eq {c : ℝ≥0} (h : HasSubgaussianMGF X c P) (he : (c : ℝ) = v) :
    IsSubGaussian P X v := he ▸ ofMGF h

theorem toMGF_of_nonneg (h : IsSubGaussian P X v) (hv : 0 ≤ v) :
    HasSubgaussianMGF X ⟨v, hv⟩ P where
  integrable_exp_mul l := (h l).1
  mgf_le l := by rw [mul_comm _ (l^2)]; exact (h l).2

theorem ofSLT_isSubGaussian (h : _root_.IsSubGaussian X v P) : IsSubGaussian P X v := by
  obtain ⟨_, hg⟩ := h
  exact ofMGF_eq hg rfl

theorem iff_hasSubGaussianPsi2Bound {K : ℝ} :
    HasSubGaussianPsi2Bound X P K ↔ 0 < K ∧ IsSubGaussian P X (K^2) :=
  ⟨fun h => ⟨h.1, ofMGF_eq h.2 rfl⟩, fun h => ⟨h.1, toMGF_of_nonneg h.2 (sq_nonneg K)⟩⟩

section Probability
variable [IsProbabilityMeasure P]

/-- The MGF touches its differentiable upper bound at zero. -/
theorem mean_zero (h : IsSubGaussian P X v) : ∫ ω, X ω ∂P = 0 := by
  have hi : (0 : ℝ) ∈ interior (integrableExpSet X P) := by
    rw [show integrableExpSet X P = Set.univ from Set.eq_univ_of_forall fun l => (h l).1,
      interior_univ]
    exact Set.mem_univ _
  have hd : HasDerivAt (fun l : ℝ => exp (l^2 * v / 2)) 0 0 := by
    simpa using (((hasDerivAt_pow 2 (0 : ℝ)).mul_const v).div_const 2).exp
  have hm : IsLocalMax (fun l => mgf X P l - exp (l^2 * v / 2)) 0 := by
    apply Filter.Eventually.of_forall
    intro l
    change mgf X P l - exp (l^2 * v / 2) ≤ mgf X P 0 - exp (0^2 * v / 2)
    rw [mgf_zero]
    simpa using (show mgf X P l ≤ _ from (h l).2)
  simpa using hm.hasDerivAt_eq_zero ((hasDerivAt_mgf hi).sub hd)

theorem variance_nonneg (h : IsSubGaussian P X v) : 0 ≤ v := by
  have hi := (integrable h).add (integrable_const (1 : ℝ))
  have hle := integral_mono hi (h 1).1
    (fun ω => show X ω + 1 ≤ exp (1 * X ω) by simpa using add_one_le_exp (X ω))
  rw [integral_add' (integrable h) (integrable_const _), mean_zero h] at hle
  have he : exp 0 ≤ exp (1^2 * v / 2) := by simpa using hle.trans (h 1).2
  linarith [exp_le_exp.mp he]

theorem toMGF (h : IsSubGaussian P X v) : HasSubgaussianMGF X ⟨v, variance_nonneg h⟩ P :=
  toMGF_of_nonneg h (variance_nonneg h)

theorem toSLT_isSubGaussian (h : IsSubGaussian P X v) : _root_.IsSubGaussian X v P :=
  ⟨variance_nonneg h, toMGF h⟩

theorem iff_SLT_isSubGaussian : IsSubGaussian P X v ↔ _root_.IsSubGaussian X v P :=
  ⟨toSLT_isSubGaussian, ofSLT_isSubGaussian⟩

theorem zero : IsSubGaussian P (fun _ => 0) 0 :=
  ofMGF_eq (HasSubgaussianMGF.fun_zero (μ := P)) rfl

theorem neg (h : IsSubGaussian P X v) : IsSubGaussian P (-X) v :=
  ofMGF_eq (toMGF h).neg rfl

theorem smul (h : IsSubGaussian P X v) (a : ℝ) :
    IsSubGaussian P (fun ω => a * X ω) (a^2 * v) :=
  ofMGF_eq ((toMGF h).const_mul a) rfl

theorem add_of_indep (h : IsSubGaussian P X v) (g : IsSubGaussian P Y w)
    (hi : IndepFun X Y P) : IsSubGaussian P (fun ω => X ω + Y ω) (v + w) :=
  ofMGF_eq ((toMGF h).add_of_indepFun (toMGF g) hi) rfl

theorem sum_of_iIndepFun {ι : Type*} {Z : ι → Ω → ℝ} {q : ι → ℝ} {s : Finset ι}
    (hi : iIndepFun Z P) (h : ∀ i ∈ s, IsSubGaussian P (Z i) (q i)) :
    IsSubGaussian P (fun ω => ∑ i ∈ s, Z i ω) (∑ i ∈ s, q i) := by
  have he (i) (hi : i ∈ s) : ((q i).toNNReal : ℝ) = q i :=
    Real.coe_toNNReal _ (variance_nonneg (h i hi))
  have hg (i) (hi : i ∈ s) : HasSubgaussianMGF (Z i) (q i).toNNReal P := by
    rw [show (q i).toNNReal = ⟨q i, variance_nonneg (h i hi)⟩ from NNReal.eq (he i hi)]
    exact toMGF (h i hi)
  refine ofMGF_eq (HasSubgaussianMGF.sum_of_iIndepFun hi hg) ?_
  rw [NNReal.coe_sum]
  exact Finset.sum_congr rfl he

theorem tail_upper (h : IsSubGaussian P X v) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ X ω} ≤ exp (-t^2 / (2 * v)) :=
  (toMGF h).measure_ge_le ht

theorem tail_two_sided (h : IsSubGaussian P X v) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |X ω|} ≤ 2 * exp (-t^2 / (2 * v)) := by
  have hs : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω} :=
    fun ω hω => le_max_iff.mp (show t ≤ max (X ω) (-(X ω)) by rwa [← abs_eq_max_neg])
  rw [two_mul]
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add (tail_upper h ht) (tail_upper (neg h) ht)))

theorem of_bounded {a b : ℝ} (hm : AEMeasurable X P)
    (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (hz : ∫ ω, X ω ∂P = 0) :
    IsSubGaussian P X ((b - a)^2 / 4) := by
  have h := ofMGF (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hb hz)
  norm_num [div_pow, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- Independent centered signs have the sharp linear-combination proxy. -/
theorem rademacher_subGaussian {ι : Type*} {ε : ι → Ω → ℝ}
    (hi : iIndepFun ε P) (hm : ∀ i, AEMeasurable (ε i) P)
    (hz : ∀ i, ∫ ω, ε i ω ∂P = 0) (hs : ∀ i, ∀ᵐ ω ∂P, |ε i ω| = 1)
    (I : Finset ι) (x : ι → ℝ) :
    IsSubGaussian P (fun ω => ∑ i ∈ I, ε i ω * x i) (∑ i ∈ I, (x i)^2) := by
  apply sum_of_iIndepFun (Z := fun i ω => ε i ω * x i) (q := fun i => (x i)^2)
    (hi.comp (fun i r => r * x i) fun _ => measurable_id.mul_const _)
  intro i _
  have hb : ∀ᵐ ω ∂P, ε i ω ∈ Set.Icc (-1) 1 :=
    (hs i).mono fun _ h => abs_le.mp h.le
  have h := smul (of_bounded (hm i) hb (hz i)) (x i)
  norm_num [mul_comm (x i)] at h
  exact h

/-- The same bound in the Boolean notation of FiniteDudley. -/
theorem signRow_subGaussian {ι : Type*} {e : Ω → ι → Bool}
    (hi : iIndepFun (fun i ω => e ω i) P) (hm : ∀ i, Measurable (fun ω => e ω i))
    (hz : ∀ i, (∫ ω, if e ω i then (1 : ℝ) else -1 ∂P) = 0)
    (I : Finset ι) (x : ι → ℝ) :
    IsSubGaussian P (fun ω => FiniteDudley.signRow I (e ω) x) (∑ i ∈ I, (x i)^2) := by
  let f : Bool → ℝ := fun b => if b then 1 else -1
  have hf : Measurable f := measurable_of_finite _
  apply rademacher_subGaussian (hi.comp (fun _ => f) (fun _ => hf))
    (fun i => (hf.comp (hm i)).aemeasurable) hz _ I x
  exact fun i => ae_of_all _ fun ω => by simp [f, apply_ite abs]

end Probability

section Processes
variable {A : Type*} [PseudoMetricSpace A] {Z : A → Ω → ℝ} {σ : ℝ}

/-- Increment proxy σ² d(s,t)², including integrability at every tilt. -/
def IsSubGaussianProcess (P : Measure Ω) (Z : A → Ω → ℝ) (σ : ℝ) : Prop :=
  ∀ s t, IsSubGaussian P (fun ω => Z s ω - Z t ω) (σ^2 * dist s t ^ 2)

theorem toSLT_isSubGaussianProcess (h : IsSubGaussianProcess P Z σ) :
    _root_.IsSubGaussianProcess P Z σ := by
  intro s t l
  rw [mul_assoc (l^2)]
  exact (h s t l).2

theorem toSLT_isSubGaussianProcess' (h : IsSubGaussianProcess P Z σ) :
    _root_.IsSubGaussianProcess' P Z σ :=
  IsSubGaussianProcess_iff_IsSubGaussianProcess'.mp (toSLT_isSubGaussianProcess h)

/-- SLT states only the integral inequality. Recover the full increment
certificate by supplying exponential integrability. -/
theorem ofSLT_isSubGaussianProcess (h : _root_.IsSubGaussianProcess P Z σ)
    (hi : ∀ s t (l : ℝ), Integrable (fun ω => exp (l * (Z s ω - Z t ω))) P) :
    IsSubGaussianProcess P Z σ := by
  intro s t l
  exact ⟨hi s t l, by rw [← mul_assoc]; exact h s t l⟩

theorem ofSLT_isSubGaussianProcess' (h : _root_.IsSubGaussianProcess' P Z σ)
    (hi : ∀ s t (l : ℝ), Integrable (fun ω => exp (l * (Z s ω - Z t ω))) P) :
    IsSubGaussianProcess P Z σ :=
  ofSLT_isSubGaussianProcess (IsSubGaussianProcess_iff_IsSubGaussianProcess'.mpr h) hi

end Processes

section Rows
open QuadraticDecoupling (V)
variable {n p : ℕ} {ξ : Ω → Fin n → V p} {S : V p →L[ℝ] V p} {K : ℝ}

/-- Both row bundles use the same covariance-scaled Orlicz condition,
including the almost-sure zero clause on the null space. -/
abbrev IndepSubGaussianRows (P : Measure Ω) (ξ : Ω → Fin n → V p) (S : V p →L[ℝ] V p)
    (K : ℝ) := QuadraticDecoupling.IndepSubGaussianRows P ξ S K

theorem toMultiplierProcess_rows (h : IndepSubGaussianRows P ξ S K) :
    MultiplierProcess.SubGaussianRows P ξ S K :=
  ⟨h.K_ge, h.meas, h.indep, h.mean_zero, h.cov_eq, h.psi2_le⟩

theorem ofMultiplierProcess_rows (h : MultiplierProcess.SubGaussianRows P ξ S K) :
    IndepSubGaussianRows P ξ S K :=
  ⟨h.K_ge, h.meas, h.indep, h.mean_zero, h.cov_eq, h.psi2_le⟩

theorem toQuadraticDecoupling_rows (h : IndepSubGaussianRows P ξ S K) :
    QuadraticDecoupling.IndepSubGaussianRows P ξ S K := h

theorem ofQuadraticDecoupling_rows (h : QuadraticDecoupling.IndepSubGaussianRows P ξ S K) :
    IndepSubGaussianRows P ξ S K := h

end Rows

section Martingales
open MartingaleConcentration
variable [StandardBorelSpace Ω] [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
  {M : ℕ → Ω → ℝ} {c : ℕ → ℝ}

/-- Mathlib's conditional MGF certificate for the increment from k to k+1. -/
abbrev CondIncrements (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m)
    (M : ℕ → Ω → ℝ) (c : ℕ → ℝ) :=
  ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (diff M k) ⟨c k ^ 2, sq_nonneg _⟩ P

theorem CondIncrements.bound (h : CondIncrements P ℱ M c) (k : ℕ) (l : ℝ) :
    ∀ᵐ ω ∂P, P[fun x => exp (l * diff M k x) | ℱ k] ω ≤ exp (l^2 / 2 * c k^2) := by
  rw [show l^2 / 2 * c k^2 = c k^2 * l^2 / 2 by ring]
  exact (h k).ae_condExp_le l

theorem toMartingale_subgaussian_test (hM : Martingale M ℱ P) (h₀ : M 0 = 0)
    (h : CondIncrements P ℱ M c) (l : ℝ) :
    Supermartingale (test M (fun k _ => varianceProxy c k) l (l^2/2)) ℱ P :=
  subgaussian_test hM h₀ (fun k => (h k).integrable_exp_mul) h.bound l

theorem toMartingale_subgaussian_robbins (hM : Martingale M ℱ P) (h₀ : M 0 = 0)
    (h : CondIncrements P ℱ M c) {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) :
    P.real {ω | ∃ k, √((varianceProxy c k + ρ) *
      (2 * log (√((varianceProxy c k + ρ)/ρ) / α))) ≤ |M k ω|} ≤ α :=
  subgaussian_robbins hM h₀ (fun k => (h k).integrable_exp_mul) h.bound hρ hα

end Martingales

section OrliczConversions
variable [IsProbabilityMeasure P]

/-- Forward conversion from the Orlicz exponential-square condition
`GenericChaining.HasPsi2Bound P X L` (requiring measurability and zero mean) to
Mathlib's `HasSubgaussianMGF` with variance proxy `9 * L ^ 2`. -/
theorem mgf_of_psi2 {L : ℝ} (hm : Measurable X) (hz : ∫ ω, X ω ∂P = 0)
    (h : GenericChaining.HasPsi2Bound P X L) :
    HasSubgaussianMGF X ⟨9 * L ^ 2, by positivity⟩ P :=
  DirksenMoments.mgf_of_psi hm hz h

/-- Same forward conversion into `SomeBounds.SubGaussian.IsSubGaussian` with variance proxy
`9 * L ^ 2`. -/
theorem isSubGaussian_of_psi2 {L : ℝ} (hm : Measurable X) (hz : ∫ ω, X ω ∂P = 0)
    (h : GenericChaining.HasPsi2Bound P X L) :
    IsSubGaussian P X (9 * L ^ 2) :=
  ofMGF_eq (mgf_of_psi2 hm hz h) rfl

/-- Converse from `HasSubgaussianMGF` (proxy `c ≤ 9 * L ^ 2`, allowing `L = 0`) to
`GenericChaining.HasPsi2Bound` at Orlicz scale `12 * L`. -/
theorem psi2_of_mgf {L : ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c P)
    (hL : 0 ≤ L) (hc : (c : ℝ) ≤ 9 * L ^ 2) :
    GenericChaining.HasPsi2Bound P X (12 * L) :=
  DirksenMoments.psi_of_mgf h hL hc

/-- Positive-scale converse from `HasSubgaussianMGF` (proxy `c ≤ 9 * M ^ 2`, `0 < M`) to
`GenericChaining.HasPsi2Bound` at Orlicz scale `12 * M`. -/
theorem psi2_of_mgf_pos {M : ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c P)
    (hM : 0 < M) (hc : (c : ℝ) ≤ 9 * M ^ 2) :
    GenericChaining.HasPsi2Bound P X (12 * M) :=
  DirksenMoments.psi_of_mgf_pos h hM hc

/-- Converse from `SomeBounds.SubGaussian.IsSubGaussian` (variance proxy `v ≤ 9 * L ^ 2`) to
`GenericChaining.HasPsi2Bound` at Orlicz scale `12 * L`. -/
theorem psi2_of_isSubGaussian {L : ℝ} (h : IsSubGaussian P X v)
    (hL : 0 ≤ L) (hv : v ≤ 9 * L ^ 2) :
    GenericChaining.HasPsi2Bound P X (12 * L) :=
  psi2_of_mgf (toMGF h) hL hv

end OrliczConversions
end SomeBounds.SubGaussian
