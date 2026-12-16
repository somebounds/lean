import Mathlib

/-!
# Quadratic decoupling for independent Euclidean rows

We prove the factor-four off-diagonal inequality of Vershynin (2018,
Theorem 6.1.1) for a supremum of quadratic forms. Swapping selected rows
with their copies and integrating out the copies leaves a rectangle of
entries. Each off-diagonal entry belongs to one quarter of the rectangles.

For the diagonal, we compare the centered squared row norm to the inner
product of two independent Gaussian rows. Integrating the tail bounds gives
a comparison for every convex test function. We apply it one row at a time
and recover the Gaussian diagonal by averaging over signs.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace QuadraticDecoupling

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Orlicz bound `‖X‖_{ψ₂} ≤ L` requires `X = 0` almost surely when `L = 0`. -/
def HasPsi2Bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧
  (L = 0 → ∀ᵐ ω ∂P, X ω = 0) ∧
  (0 < L → Integrable (fun ω ↦ Real.exp ((X ω / L) ^ 2)) P ∧
    ∫ ω, Real.exp ((X ω / L) ^ 2) ∂P ≤ 2)

/-- `L_p` norm `‖Z‖_{L_p} = (E[|Z|^p])^{1/p}` for `p > 0`. -/
noncomputable def lpNorm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ℝ) (Z : Ω → ℝ) : ℝ :=
  (∫ ω, |Z ω| ^ p ∂P) ^ p⁻¹

/-- Trace `tr(Sig) = ∑_k ⟨e_k, Sig e_k⟩` of a linear operator on `V n`. -/
noncomputable def opTrace {n : ℕ} (Sig : V n →L[ℝ] V n) : ℝ :=
  ∑ k : Fin n, ⟪EuclideanSpace.single k (1 : ℝ), Sig (EuclideanSpace.single k (1 : ℝ))⟫

/-- Row-wise independent mean-zero random matrix `ξ : Ω → Fin m → V n` with common
covariance operator `Sig` on `V n` and `ψ₂`-norm bound `K ≥ 1`. -/
structure IndepSubGaussianRows {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m n : ℕ} (ξ : Ω → Fin m → V n) (Sig : V n →L[ℝ] V n) (K : ℝ) : Prop where
  K_ge : 1 ≤ K
  meas : ∀ i, Measurable (fun ω ↦ ξ ω i)
  indep : iIndepFun (fun i ω ↦ ξ ω i) P
  mean_zero : ∀ i (u : V n), ∫ ω, ⟪u, ξ ω i⟫ ∂P = 0
  cov_eq : ∀ i (u v : V n), ∫ ω, ⟪u, ξ ω i⟫ * ⟪v, ξ ω i⟫ ∂P = ⟪u, Sig v⟫
  psi2_le : ∀ i (u : V n), HasPsi2Bound P (fun ω ↦ ⟪u, ξ ω i⟫) (K * Real.sqrt (max 0 ⟪u, Sig u⟫))

/-- Independent centered Gaussian rows with covariance `SigHalf ∘L SigHalf`
for a self-adjoint square root `SigHalf`. -/
structure IndepGaussianRows {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m n : ℕ} (g : Ω → Fin m → V n) (SigHalf : V n →L[ℝ] V n) : Prop where
  symm : ContinuousLinearMap.adjoint SigHalf = SigHalf
  meas : ∀ i, Measurable (fun ω ↦ g ω i)
  indep : iIndepFun (fun i ω ↦ g ω i) P
  law : ∀ i, Measure.map (fun ω ↦ g ω i) P = (stdGaussian (V n)).map SigHalf

/-- Squared-norm Bernstein concentration with constant `c_B > 0`
for each row `ξ_i` with covariance `Sig` and Frobenius norm squared
`‖Sig‖_F² = opTrace (Sig† ∘L Sig)`. -/
def RowNormBernstein {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m n : ℕ} (ξ : Ω → Fin m → V n) (Sig : V n →L[ℝ] V n) (K cB : ℝ) : Prop :=
  0 < cB ∧ ∀ i : Fin m, ∀ u : ℝ, 0 ≤ u →
    P.real {ω | u ≤ |‖ξ ω i‖ ^ 2 - ∫ ω', ‖ξ ω' i‖ ^ 2 ∂P|} ≤
      2 * Real.exp (-cB * min (u ^ 2 / (K ^ 4 * opTrace (ContinuousLinearMap.adjoint Sig ∘L Sig)))
        (u / (K ^ 2 * ‖Sig‖)))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {m n : ℕ} {p : ℝ} {S : V n →L[ℝ] V n} {K : ℝ}

private abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
private abbrev Table (m : ℕ) := Fin m → Fin m → ℝ
private def Bounded (T : Set (Mat m)) :=
  ∃ M : ℝ, ∀ B ∈ T, ∀ i j : Fin m, |B i j| ≤ M

/-! ### Finite moments of the entries -/

private def Moments {E : Type} [NormedAddCommGroup E] (P : Measure Ω) (X : Ω → E) :=
  ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp X q P

private lemma Moments.integrable {E : Type} [NormedAddCommGroup E] {X : Ω → E}
    (h : Moments P X) : Integrable X P :=
  memLp_one_iff_integrable.mp (h 1 (by simp))

private lemma Moments.inner {X Y : Ω → V n} (hX : Moments P X) (hY : Moments P Y) :
    Moments P (fun w ↦ ⟪X w, Y w⟫) := by
  intro q hq
  have : ENNReal.HolderTriple (2 * q) (2 * q) q := by
    constructor
    rw [← two_mul, ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h2 : 2 * q ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hq
  exact ((hX _ h2).norm.mul (hY _ h2).norm (r := q)).mono'
    (hX.integrable.aestronglyMeasurable.inner hY.integrable.aestronglyMeasurable)
    (.of_forall fun w ↦ norm_inner_le_norm _ _)

private lemma psi_moments {X : Ω → ℝ} {a : ℝ} (hm : Measurable X)
    (h : HasPsi2Bound P X a) : Moments P X := by
  intro q hq
  rcases h.1.eq_or_lt with ha | ha
  · exact MemLp.ae_eq (f := fun _ ↦ 0) ((h.2.1 ha.symm).mono fun _ he ↦ he.symm) MemLp.zero'
  lift q to ℝ≥0 using hq
  refine memLp_of_mem_interior_integrableExpSet ?_ q
  have hu : integrableExpSet X P = Set.univ := by
    refine Set.eq_univ_of_forall fun t ↦ ?_
    change Integrable (fun w ↦ exp (t * X w)) P
    refine ((h.2.2 ha).1.const_mul (exp ((t * a) ^ 2))).mono' (by fun_prop)
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_exp, ← exp_add, exp_le_exp]
    have he : t * X w = (t * a) * (X w / a) := by field_simp
    rw [he]
    nlinarith [sq_nonneg (t * a - X w / a)]
  simp [hu]

private lemma row_moments {ξ : Ω → Fin m → V n}
    (h : IndepSubGaussianRows P ξ S K) (i : Fin m) :
    Moments P (fun w ↦ ξ w i) := by
  intro q hq
  refine MemLp.of_eval_piLp fun j ↦ ?_
  have hm := h.meas i
  simpa [EuclideanSpace.inner_single_left] using
    psi_moments (measurable_const.inner hm) (h.psi2_le i (EuclideanSpace.single j 1)) q hq

private lemma gaussian_moments {g : Ω → Fin m → V n}
    (h : IndepGaussianRows P g S) (i : Fin m) :
    Moments P (fun w ↦ g w i) := by
  intro q hq
  have hi := IsGaussian.memLp_id ((stdGaussian (V n)).map S) q hq
  rw [← h.law i, memLp_map_measure_iff aestronglyMeasurable_id
    (h.meas i).aemeasurable] at hi
  exact hi

/-! ### The supremum over a bounded matrix class gives a convex loss -/

private def score (T : Set (Mat m)) (A : Table m) : ℝ :=
  sSup ((fun B : Mat m ↦ |∑ i, ∑ j, B i j * A i j|) '' T)

private def loss (T : Set (Mat m)) (p : ℝ) (A : Table m) := score T A ^ p

variable {T : Set (Matrix (Fin m) (Fin m) ℝ)}

private lemma score_le {A : Table m} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ B ∈ T, |∑ i, ∑ j, B i j * A i j| ≤ r) : score T A ≤ r := by
  rcases T.eq_empty_or_nonempty with he | hn
  · simpa [score, he] using hr
  exact csSup_le (hn.image _) (by rintro _ ⟨B, hB, rfl⟩; exact h B hB)

private lemma score_bound {M : ℝ} (h : ∀ B ∈ T, ∀ i j, |B i j| ≤ M)
    (A : Table m) (B : Mat m) (hB : B ∈ T) :
    |∑ i, ∑ j, B i j * A i j| ≤ ∑ i, ∑ j, |M| * |A i j| := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ ↦
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ ↦ ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((h B hB i j).trans (le_abs_self _)) (abs_nonneg _)

private lemma le_score (hT : Bounded T) {B : Mat m} (hB : B ∈ T) (A : Table m) :
    |∑ i, ∑ j, B i j * A i j| ≤ score T A := by
  obtain ⟨M, h⟩ := hT
  exact le_csSup ⟨_, by rintro _ ⟨B, hB, rfl⟩; exact score_bound h A B hB⟩ ⟨B, hB, rfl⟩

private lemma score_nn (hT : Bounded T) (A : Table m) : 0 ≤ score T A := by
  rcases T.eq_empty_or_nonempty with he | ⟨B,hB⟩
  · simp [score, he]
  exact (abs_nonneg _).trans (le_score hT hB A)

private lemma convex_loss (hT : Bounded T) (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (loss T p) := by
  refine ⟨convex_univ, fun A _ D _ a b ha hb hab ↦ ?_⟩
  have hA := score_nn hT A
  have hD := score_nn hT D
  have h : score T (a • A + b • D) ≤ a * score T A + b * score T D := by
    refine score_le (by positivity) fun B hB ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      mul_left_comm (B _ _) a, mul_left_comm (B _ _) b, sum_add_distrib, ← mul_sum]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_score hT hB A) ha)
      (mul_le_mul_of_nonneg_left (le_score hT hB D) hb)
  exact (rpow_le_rpow (score_nn hT _) h (zero_le_one.trans hp)).trans
    ((convexOn_rpow hp).2 hA hD ha hb hab)

private lemma continuous_loss (hT : Bounded T) (hp : 1 ≤ p) :
    Continuous (loss T p) :=
  continuousOn_univ.mp ((convex_loss hT hp).continuousOn isOpen_univ)

private lemma integrable_loss [IsProbabilityMeasure P] (hT : Bounded T) (hp : 1 ≤ p)
    {A : Ω → Table m} (hA : ∀ i j, Moments P (fun w ↦ A w i j)) :
    Integrable (fun w ↦ loss T p (A w)) P := by
  have hm : Integrable A P := .of_eval fun i ↦ .of_eval fun j ↦ (hA i j).integrable
  obtain ⟨M,h⟩ := hT
  have hb : MemLp (fun w ↦ ∑ i, ∑ j, |M| * |A w i j|) (ENNReal.ofReal p) P :=
    memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦
      (by simpa only [Real.norm_eq_abs] using (hA i j _ ENNReal.ofReal_ne_top).norm.const_mul |M|)
  have hn := zero_le_one.trans hp
  have hs : MemLp (fun w ↦ score T (A w)) (ENNReal.ofReal p) P := by
    have hc : Continuous (score T) := by
      have h1 : loss T 1 = score T := by ext; simp [loss]
      simpa [h1] using continuous_loss (T := T) ⟨M,h⟩ (le_refl (1 : ℝ))
    refine hb.mono' (hc.comp_aestronglyMeasurable hm.aestronglyMeasurable)
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (score_nn ⟨M,h⟩ _)]
    exact score_le (by positivity) (score_bound h _)
  simpa only [loss, Real.norm_eq_abs, abs_of_nonneg (score_nn (T := T) ⟨M,h⟩ _),
    ENNReal.toReal_ofReal hn] using hs.integrable_norm_rpow'

private lemma lp_le [IsProbabilityMeasure P] (hT : Bounded T) (hp : 1 ≤ p)
    {A D : Ω → Table m} {c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ i j, Moments P (fun w ↦ D w i j))
    (h : (∫ w, loss T p (A w) ∂P) ≤ ∫ w, loss T p (c • D w) ∂P) :
    lpNorm P p (fun w ↦ score T (A w)) ≤ c * lpNorm P p (fun w ↦ score T (D w)) := by
  have hn := zero_le_one.trans hp
  have hd := integrable_loss hT hp hD
  have hcD : ∀ i j, Moments P (fun w ↦ (c • D w) i j) :=
    fun i j q hq ↦ (hD i j q hq).const_mul c
  have hl : (∫ w, loss T p (c • D w) ∂P) ≤ ∫ w, c ^ p * loss T p (D w) ∂P := by
    refine integral_mono (integrable_loss hT hp hcD) (hd.const_mul _) fun w ↦ ?_
    unfold loss
    rw [← Real.mul_rpow hc (score_nn hT _)]
    refine rpow_le_rpow (score_nn hT _) (score_le (mul_nonneg hc (score_nn hT _)) ?_) hn
    intro B hB
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (B _ _) c, ← mul_sum,
      abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (le_score hT hB _) hc
  rw [integral_const_mul] at hl
  have h0 : 0 ≤ ∫ w, loss T p (D w) ∂P :=
    integral_nonneg fun _ ↦ rpow_nonneg (score_nn hT _) _
  have hu := rpow_le_rpow (integral_nonneg fun _ ↦ rpow_nonneg (score_nn hT _) _)
    (h.trans hl) (inv_nonneg.mpr hn)
  rw [Real.mul_rpow (rpow_nonneg hc p) h0, ← rpow_mul hc,
    mul_inv_cancel₀ (by linarith : p ≠ 0), rpow_one] at hu
  simpa only [lpNorm, loss, abs_of_nonneg (score_nn hT _)] using hu

/-! ### Pairing rows and averaging over cuts -/

private abbrev Rows (m n : ℕ) := Fin m → V n
private abbrev Pairs (m n : ℕ) := Fin m → V n × V n

private def cross (z : Pairs m n) : Table m := fun i j ↦ ⟪(z i).1, (z j).2⟫

private lemma push {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} {X : E → F} (h : MeasurePreserving X μ ν)
    {f : F → ℝ} (hf : Measurable f) : (∫ w, f (X w) ∂μ) = ∫ z, f z ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

private lemma pair_law [IsProbabilityMeasure P] {x y : Ω → Rows m n}
    (mx : ∀ i, Measurable (fun w ↦ x w i)) (my : ∀ i, Measurable (fun w ↦ y w i))
    (ix : iIndepFun (fun i w ↦ x w i) P) (iy : iIndepFun (fun i w ↦ y w i) P)
    (h : IndepFun x y P) :
    MeasurePreserving (fun w i ↦ (x w i, y w i)) P
      (Measure.pi fun i ↦ (P.map (fun w ↦ x w i)).prod (P.map (fun w ↦ y w i))) := by
  have hx : Measurable x := .of_eval mx
  have hy : Measurable y := .of_eval my
  have hm : MeasurePreserving (fun w ↦ (x w, y w)) P ((P.map x).prod (P.map y)) :=
    ⟨hx.prodMk hy, h.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable⟩
  rw [ix.map_fun_eq_pi_map (fun i ↦ (mx i).aemeasurable),
    iy.map_fun_eq_pi_map (fun i ↦ (my i).aemeasurable)] at hm
  exact (MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow
    (V n) (V n) (Fin m) (fun i ↦ P.map (fun w ↦ x w i))
      (fun i ↦ P.map (fun w ↦ y w i)))).comp hm

private abbrev Cuts (m : ℕ) := Fin m → Bool
private def wt (m : ℕ) : ℝ := (Fintype.card (Cuts m) : ℝ)⁻¹

private lemma weight_sum (m : ℕ) : ∑ _ : Cuts m, wt m = 1 := by
  simp [wt]

private lemma average_loss [IsProbabilityMeasure P] (hT : Bounded T) (hp : 1 ≤ p)
    {A : Ω → Table m} {D : Cuts m → Ω → Table m} {r : ℝ}
    (hA : ∀ i j, Moments P (fun w ↦ A w i j))
    (hD : ∀ d i j, Moments P (fun w ↦ D d w i j))
    (he : ∀ w, A w = ∑ d, wt m • D d w)
    (hb : ∀ d, (∫ w, loss T p (D d w) ∂P) ≤ r) :
    (∫ w, loss T p (A w) ∂P) ≤ r := by
  have hn : 0 ≤ wt m := by unfold wt; positivity
  have hi (d : Cuts m) (_ : d ∈ univ) :=
    (integrable_loss hT hp (hD d)).const_mul (wt m)
  refine (integral_mono (integrable_loss hT hp hA) (integrable_finsetSum _ hi) ?_).trans ?_
  · intro w
    dsimp only
    rw [he]
    exact (convex_loss hT hp).map_sum_le (fun _ _ ↦ hn) (weight_sum m)
      (fun d _ ↦ Set.mem_univ (D d w))
  rw [integral_finsetSum _ hi]
  calc
    _ ≤ ∑ _ : Cuts m, wt m * r := by
      refine sum_le_sum fun d _ ↦ ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hb d) hn
    _ = r := by rw [← sum_mul, weight_sum, one_mul]

private def flipAt (i : Fin m) : Equiv.Perm (Cuts m) :=
  let f := fun d : Cuts m ↦ Function.update d i (!(d i))
  have h : Function.Involutive f := by intro d; simp [f]
  h.toPerm

private lemma cut_sum {i j : Fin m} (h : i ≠ j) :
    ∑ d : Cuts m, (if d i = true ∧ d j = false then wt m else 0) = 1 / 4 := by
  let a (d : Cuts m) := if d i = true ∧ d j = false then wt m else 0
  let b (d : Cuts m) := if d j = false then wt m else 0
  have ha : (∑ d, a d) + ∑ d, a d = ∑ d, b d := by
    nth_rw 2 [← Equiv.sum_comp (flipAt i) a]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d _ ↦ ?_
    change a d + a (Function.update d i (!(d i))) = _
    cases hi : d i <;> simp [a,b,hi,h.symm]
  have hb : (∑ d, b d) + ∑ d, b d = 1 := by
    nth_rw 2 [← Equiv.sum_comp (flipAt j) b]
    rw [← sum_add_distrib, ← weight_sum m]
    refine sum_congr rfl fun d _ ↦ ?_
    change b d + b (Function.update d j (!(d j))) = _
    cases hj : d j <;> simp [b,hj]
  change ∑ d, a d = _
  linarith

private lemma mean_cross [IsProbabilityMeasure P] {x : Ω → Rows m n}
    (hx : IndepSubGaussianRows P x S K) {i j : Fin m} (hij : i ≠ j) :
    ∫ w, ⟪x w i, x w j⟫ ∂P = 0 := by
  let μ := P.map (fun w ↦ x w i)
  let ν := P.map (fun w ↦ x w j)
  have h : MeasurePreserving (fun w ↦ (x w i, x w j)) P (μ.prod ν) :=
    ⟨(hx.meas i).prodMk (hx.meas j), (hx.indep.indepFun hij).map_prod_eq_prod_map_map
      (hx.meas i).aemeasurable (hx.meas j).aemeasurable⟩
  let f := fun z : V n × V n ↦ ⟪z.1, z.2⟫
  have hf : Measurable f := by unfold f; fun_prop
  have hi : Integrable f (μ.prod ν) :=
    (h.integrable_comp hf.aestronglyMeasurable).mp
      ((row_moments hx i).inner (row_moments hx j)).integrable
  change (∫ w, f (x w i, x w j) ∂P) = _
  rw [push h hf, integral_prod _ hi]
  have he (u : V n) : (∫ v, f (u,v) ∂ν) = 0 := by
    unfold ν f
    rw [integral_map (hx.meas j).aemeasurable (by fun_prop)]
    exact hx.mean_zero j u
  simp_rw [he, integral_zero]

private def exchange (b : Bool) (z : V n × V n) := if b then z else z.swap

private lemma swap_law [IsProbabilityMeasure P] {x y : Ω → Rows m n}
    (hx : IndepSubGaussianRows P x S K) (hy : IndepSubGaussianRows P y S K)
    (hi : IndepFun x y P) (he : IdentDistrib x y P P) (d : Cuts m) :
    IdentDistrib (fun w : Ω × Ω ↦ fun i ↦ exchange (d i) (x w.1 i, x w.2 i))
      (fun w i ↦ (x w i, y w i)) (P.prod P) P := by
  let μ (i : Fin m) := P.map (fun w ↦ x w i)
  have mx : MeasurePreserving x P (Measure.pi μ) :=
    ⟨.of_eval hx.meas, hx.indep.map_fun_eq_pi_map fun i ↦ (hx.meas i).aemeasurable⟩
  have h1 := (MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow
    (V n) (V n) (Fin m) μ μ)).comp (mx.prod mx)
  have h2 : ∀ i, MeasurePreserving (exchange (n := n) (d i)) ((μ i).prod (μ i))
      ((μ i).prod (μ i)) := by
    intro i
    cases d i
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have h3 := (measurePreserving_pi _ _ h2).comp h1
  have h4 := pair_law hx.meas hy.meas hx.indep hy.indep hi
  have e : (fun i ↦ P.map (fun w ↦ y w i)) = μ :=
    funext fun i ↦ (he.comp (measurable_pi_apply i)).map_eq.symm
  simp only [show ∀ i, P.map (fun w ↦ y w i) = μ i from congrFun e] at h4
  exact ⟨h3.measurable.aemeasurable, h4.measurable.aemeasurable, h3.map_eq.trans h4.map_eq.symm⟩

private def rectangle (d : Cuts m) (x : Rows m n) : Table m :=
  fun i j ↦ if d i = true ∧ d j = false then 4 * ⟪x i, x j⟫ else 0

private def off (x : Rows m n) : Table m := fun i j ↦ if j = i then 0 else ⟪x i, x j⟫

private lemma off_avg (x : Rows m n) : off x = ∑ d, wt m • rectangle d x := by
  funext i j
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [off, Pi.smul_apply, rectangle, smul_eq_mul]
  by_cases h : i = j
  · subst j; simp
  · simp only [Ne.symm h, ↓reduceIte]
    have he (d : Cuts m) :
        wt m * (if d i = true ∧ d j = false then 4 * ⟪x i, x j⟫ else 0) =
        (if d i = true ∧ d j = false then wt m else 0) * (4 * ⟪x i, x j⟫) := by
      split <;> simp
    simp_rw [he, ← sum_mul, cut_sum h]
    ring

private lemma rectangle_moments {x : Ω → Rows m n} (hx : IndepSubGaussianRows P x S K)
    (d : Cuts m) (i j : Fin m) : Moments P (fun w ↦ rectangle d (x w) i j) := by
  unfold rectangle
  split_ifs
  · exact fun q hq ↦ (((row_moments hx i).inner (row_moments hx j)) q hq).const_mul _
  · exact fun _ _ ↦ MemLp.zero'

/-- Average the swapped form over the second copy. Each entry outside the
rectangle contains either one centered row or two distinct independent
centered rows from that copy. -/
private lemma rectangle_loss [IsProbabilityMeasure P] {x y : Ω → Rows m n}
    (hx : IndepSubGaussianRows P x S K) (hy : IndepSubGaussianRows P y S K)
    (hi : IndepFun x y P) (he : IdentDistrib x y P P) (hT : Bounded T)
    (hp : 1 ≤ p) (d : Cuts m) :
    (∫ w, loss T p (rectangle d (x w)) ∂P) ≤
      ∫ w, loss T p ((4 : ℝ) • cross (fun i ↦ (x w i, y w i))) ∂P := by
  let A (z : Ω × Ω) : Table m :=
    (4 : ℝ) • cross (fun i ↦ exchange (d i) (x z.1 i, x z.2 i))
  have hid := swap_law hx hy hi he d
  have hA (i j : Fin m) : Moments (P.prod P) (fun z ↦ A z i j) := by
    have hd := hid.comp (show Measurable (fun v : Pairs m n ↦ 4 * cross v i j) by
      unfold cross; fun_prop)
    exact fun q hq ↦ hd.symm.memLp_iff.mp
      ((((row_moments hx i).inner (row_moments hy j)) q hq).const_mul 4)
  have ha : Integrable A (P.prod P) :=
    .of_eval fun i ↦ .of_eval fun j ↦ (hA i j).integrable
  have hl := integrable_loss hT hp (A := A) hA
  have hm : Measurable (fun v : Pairs m n ↦ loss T p ((4 : ℝ) • cross v)) :=
    (continuous_loss hT hp).measurable.comp (by unfold cross; fun_prop)
  refine le_trans ?_ (hid.comp hm).integral_eq.le
  change _ ≤ ∫ z, loss T p (A z) ∂P.prod P
  rw [integral_prod _ hl]
  refine integral_mono_ae (integrable_loss hT hp (A := fun w ↦ rectangle d (x w))
    (rectangle_moments hx d)) hl.integral_prod_left ?_
  filter_upwards [ha.prod_right_ae, hl.prod_right_ae] with w hw hw'
  have hav : rectangle d (x w) = ∫ v, A (w,v) ∂P := by
    funext i j
    rw [eval_integral (fun i ↦ hw.eval i), eval_integral (fun j ↦ (hw.eval i).eval j)]
    simp only [A, Pi.smul_apply, smul_eq_mul, integral_const_mul, cross, rectangle, exchange]
    cases hi' : d i <;> cases hj' : d j
    · simp [real_inner_comm (x w j) _, hx.mean_zero]
    · have hij : i ≠ j := by rintro rfl; simp [hi'] at hj'
      simp [mean_cross hx hij]
    · simp
    · simp [hx.mean_zero]
  rw [hav]
  exact (convex_loss hT hp).map_integral_le (continuous_loss hT hp).continuousOn
    isClosed_univ (.of_forall fun _ ↦ Set.mem_univ _) hw hw'

private lemma score_off (T : Set (Mat m)) (x : Rows m n) :
    score T (off x) = sSup ((fun B : Mat m ↦
      |∑ i, ∑ j ∈ univ.erase i, B i j * ⟪x i, x j⟫|) '' T) := by
  unfold score
  congr 2
  funext B
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← add_sum_erase _ _ (mem_univ i)]
  simp only [off, ↓reduceIte, mul_zero, zero_add]
  refine sum_congr rfl fun j hj ↦ ?_
  simp [(mem_erase.mp hj).1]

/-- Off-diagonal decoupling with constant four. -/
theorem offDiagonal [IsProbabilityMeasure P] {x y : Ω → Fin m → V n}
    (hx : IndepSubGaussianRows P x S K) (hy : IndepSubGaussianRows P y S K)
    (hi : IndepFun x y P) (he : IdentDistrib x y P P)
    (hT : ∃ M : ℝ, ∀ B ∈ T, ∀ i j, |B i j| ≤ M) (hp : 1 ≤ p) :
    lpNorm P p (fun w ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
      |∑ i, ∑ j ∈ univ.erase i, B i j * ⟪x w i, x w j⟫|) '' T)) ≤
    4 * lpNorm P p (fun w ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
      |∑ i, ∑ j, B i j * ⟪x w i, y w j⟫|) '' T)) := by
  simp_rw [← score_off]
  refine lp_le (A := fun w ↦ off (x w)) (D := fun w ↦ cross (fun i ↦ (x w i, y w i)))
    hT hp (by norm_num) (fun i j ↦ (row_moments hx i).inner (row_moments hy j)) ?_
  refine average_loss (D := fun d w ↦ rectangle d (x w)) hT hp ?_ (rectangle_moments hx)
    (fun w ↦ off_avg (x w)) (rectangle_loss hx hy hi he hT hp)
  · intro i j
    unfold off
    split_ifs
    · exact fun _ _ ↦ MemLp.zero'
    · exact (row_moments hx i).inner (row_moments hx j)

/-! ### A common random sign on each Gaussian pair keeps precisely the diagonal -/

private def diag (x : Fin m → ℝ) : Table m := fun i j ↦ if j = i then x i else 0

private lemma diag_meas : Measurable (diag (m := m)) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  by_cases h : j = i <;> simp [diag, h, measurable_pi_apply]

private lemma score_diag (T : Set (Mat m)) (x : Fin m → ℝ) :
    score T (diag x) = sSup ((fun B : Mat m ↦ |∑ i, B i i * x i|) '' T) := by
  simp [score, diag]

private lemma diag_moments {x : Ω → Fin m → ℝ}
    (hx : ∀ i, Moments P (fun w ↦ x w i)) (i j : Fin m) :
    Moments P (fun w ↦ diag (x w) i j) := by
  unfold diag
  split_ifs
  · exact hx i
  · exact fun _ _ ↦ MemLp.zero'

private def rowLaw (S : V n →L[ℝ] V n) := (stdGaussian (V n)).map S
private def ip (z : V n × V n) := ⟪z.1, z.2⟫
private def chaos (S : V n →L[ℝ] V n) := ((rowLaw S).prod (rowLaw S)).map ip

private lemma ip_meas : Measurable (ip (n := n)) := by unfold ip; fun_prop

private instance row_prob : IsProbabilityMeasure (rowLaw S) :=
  by unfold rowLaw; infer_instance

private instance chaos_prob : IsProbabilityMeasure (chaos S) :=
  by unfold chaos; infer_instance

private lemma row_neg (S : V n →L[ℝ] V n) :
    MeasurePreserving (fun x ↦ -x) (rowLaw S) (rowLaw S) := by
  refine ⟨by fun_prop, ?_⟩
  have hn : (stdGaussian (V n)).map (fun x ↦ -x) = stdGaussian (V n) :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  unfold rowLaw
  rw [Measure.map_map (by fun_prop) S.continuous.measurable,
    show (fun x ↦ -x) ∘ S = S ∘ (fun x ↦ -x) by ext; simp,
    ← Measure.map_map S.continuous.measurable (by fun_prop), hn]

private lemma chaos_neg (S : V n →L[ℝ] V n) :
    MeasurePreserving (fun t ↦ -t) (chaos S) (chaos S) := by
  refine ⟨by fun_prop, ?_⟩
  have h := (row_neg S).prod (MeasurePreserving.id (rowLaw S))
  unfold chaos
  rw [Measure.map_map (by fun_prop) ip_meas,
    show (fun t ↦ -t) ∘ ip = ip ∘ Prod.map (fun x : V n ↦ -x) id by
      funext z; simp [ip],
    ← Measure.map_map ip_meas h.measurable, h.map_eq]

private lemma gauss_pairs [IsProbabilityMeasure P] {g g' : Ω → Rows m n}
    (hg : IndepGaussianRows P g S) (hg' : IndepGaussianRows P g' S)
    (hi : IndepFun g g' P) :
    MeasurePreserving (fun w i ↦ (g w i, g' w i)) P
      (Measure.pi fun _ ↦ (rowLaw S).prod (rowLaw S)) := by
  simpa only [rowLaw, hg.law, hg'.law] using
    pair_law hg.meas hg'.meas hg.indep hg'.indep hi

private def twist (b : Bool) (z : V n × V n) := if b then z else (-z.1,-z.2)

private lemma signed_average (c : ℝ) (z : Pairs m n) :
    diag (fun i ↦ c * ip (z i)) =
      ∑ d : Cuts m, wt m • c • cross (fun i ↦ twist (d i) (z i)) := by
  funext i j
  rw [Finset.sum_apply, Finset.sum_apply]
  let f (d : Cuts m) := wt m * (c * ⟪(twist (d i) (z i)).1, (twist (d j) (z j)).2⟫)
  change (if j = i then c * ip (z i) else 0) = ∑ d, f d
  by_cases h : j = i
  · subst j
    have he (d : Cuts m) : f d = wt m * (c * ip (z i)) := by
      cases he : d i <;> simp [f, twist, ip, he]
    simp_rw [he, ← sum_mul, weight_sum, one_mul]
    simp
  · have he : ∑ d, f (flipAt i d) = ∑ d, -f d := by
      refine sum_congr rfl fun d _ ↦ ?_
      change f (Function.update d i (!(d i))) = _
      cases hi : d i <;> simp [f, twist, hi, h]
    rw [Equiv.sum_comp, sum_neg_distrib] at he
    simp only [h, ↓reduceIte]
    linarith

private lemma diag_project [IsProbabilityMeasure P] {g g' : Ω → Rows m n}
    (hg : IndepGaussianRows P g S) (hg' : IndepGaussianRows P g' S)
    (hi : IndepFun g g' P) (hT : Bounded T) (hp : 1 ≤ p) (c : ℝ) :
    (∫ w, loss T p (diag (fun i ↦ c * ⟪g w i, g' w i⟫)) ∂P) ≤
    ∫ w, loss T p (c • cross (fun i ↦ (g w i, g' w i))) ∂P := by
  let Z := fun w i ↦ (g w i, g' w i)
  let D := fun (d : Cuts m) w ↦ c • cross (fun i ↦ twist (d i) (Z w i))
  have h := gauss_pairs hg hg' hi
  have he (d : Cuts m) : IdentDistrib (D d) (fun w ↦ c • cross (Z w)) P P := by
    have ht : ∀ i, MeasurePreserving (twist (d i)) ((rowLaw S).prod (rowLaw S))
        ((rowLaw S).prod (rowLaw S)) := by
      intro i
      cases d i
      · exact (row_neg S).prod (row_neg S)
      · exact MeasurePreserving.id _
    have h' := (measurePreserving_pi _ _ ht).comp h
    have hd : IdentDistrib (fun w i ↦ twist (d i) (Z w i)) Z P P :=
      ⟨h'.measurable.aemeasurable, h.measurable.aemeasurable, h'.map_eq.trans h.map_eq.symm⟩
    exact hd.comp (show Measurable (fun z : Pairs m n ↦ c • cross z) by unfold cross; fun_prop)
  have hm (i j : Fin m) : Moments P (fun w ↦ c * ⟪g w i, g' w j⟫) :=
    fun q hq ↦ (((gaussian_moments hg i).inner (gaussian_moments hg' j)) q hq).const_mul _
  refine average_loss (D := D) hT hp (diag_moments (fun i ↦ hm i i)) ?_
    (fun w ↦ signed_average c (Z w)) (fun d ↦ ((he d).comp
      (continuous_loss hT hp).measurable).integral_eq.le)
  intro d i j q hq
  exact ((he d).comp (show Measurable (fun A : Table m ↦ A i j) by fun_prop)).memLp_iff.mpr
    (hm i j q hq)

/-! ### From a scalar tail comparison to convex order

For a convex test function f, put h(x) = f(x) + f(-x) - 2 f(0).
Centering bounds the expected excess of f by the expectation of h.
For a symmetric variable the expected excess is exactly half this expectation.
Convexity absorbs the entire multiplier in the tail comparison into the scale.
-/

private lemma integrate_tails {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g ν)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t : ℝ, μ.real {x | t ≤ f x} ≤ M * ν.real {x | t ≤ g x}) :
    (∫ x, f x ∂μ) ≤ M * ∫ x, g x ∂ν := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (integral_nonneg ng))).mp
  rw [ENNReal.ofReal_mul hM, ofReal_integral_eq_lintegral_ofReal hf (.of_forall nf),
    ofReal_integral_eq_lintegral_ofReal hg (.of_forall ng),
    lintegral_eq_lintegral_meas_le μ (.of_forall nf) hf.aemeasurable,
    lintegral_eq_lintegral_meas_le ν (.of_forall ng) hg.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t ↦ ?_
  simpa only [ENNReal.ofReal_mul hM, measureReal_def, ENNReal.ofReal_toReal
    (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (h t)

private lemma even_part {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    let h := fun x ↦ f x + f (-x) - 2 * f 0
    (∀ x, 0 ≤ h x) ∧ (∀ x, h |x| = h x) ∧
    (∀ x a : ℝ, 0 ≤ a → a ≤ 1 → h (a * x) ≤ a * h x) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have h := hf.2 (Set.mem_univ x) (Set.mem_univ (-x))
      (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show 1/2 * x + 1/2 * -x = 0 by ring] at h
    linarith
  · intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, neg_neg, add_comm]
  · intro x a ha ha'
    have h (u : ℝ) := hf.2 (Set.mem_univ u) (Set.mem_univ 0) ha
      (sub_nonneg.mpr ha') (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero] at h
    rw [← mul_neg]
    linarith [h x, h (-x)]

private lemma even_tail {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {M : ℝ} (hM : 1 ≤ M)
    (ht : ∀ t : ℝ, 0 ≤ t → μ.real {x | t ≤ |x|} ≤ M * ν.real {x | 2 * M * t ≤ |x|})
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (u : ℝ) :
    let h := fun x ↦ f x + f (-x) - 2 * f 0
    μ.real {x | u ≤ h x} ≤ M * ν.real {x | u ≤ h x / (2 * M)} := by
  intro h
  obtain ⟨hn, he, hc⟩ := even_part hf
  change ∀ x, h |x| = h x at he
  have hm : 0 < M := by linarith
  have hmono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : h x ≤ h y := by
    rcases (hx.trans hxy).eq_or_lt with hy | hy
    · rw [show x = y by linarith]
    have hl := (div_le_one hy).mpr hxy
    have hb := hc y (x / y) (div_nonneg hx hy.le) hl
    rw [div_mul_cancel₀ _ hy.ne'] at hb
    exact hb.trans (mul_le_of_le_one_left (hn _) hl)
  let A := {x : ℝ | 0 ≤ x ∧ u ≤ h x}
  rcases A.eq_empty_or_nonempty with h0 | ha
  · have hz : {x | u ≤ h x} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
      have : |x| ∈ A := ⟨abs_nonneg _, (show u ≤ h x from hx).trans_eq (he x).symm⟩
      simp [h0] at this
    rw [hz, measureReal_empty]
    positivity
  have hf' := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hclosed : IsClosed A := by
    have hcon : Continuous h := by unfold h; fun_prop
    exact (isClosed_le (continuous_const (y := (0 : ℝ))) continuous_id).inter
      (isClosed_le continuous_const hcon)
  obtain ⟨⟨ha0,hau⟩,hmin⟩ := hclosed.isLeast_csInf ha ⟨0, fun _ hx ↦ hx.1⟩
  refine (measureReal_mono (s₂ := {x | sInf A ≤ |x|}) ?_).trans ((ht _ ha0).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hm.le))
  · intro x hx
    exact hmin ⟨abs_nonneg x, (show u ≤ h x from hx).trans_eq (he x).symm⟩
  · intro y hy
    have hp : 0 < 2 * M := by positivity
    have hb := hc (2 * M * sInf A) (2 * M)⁻¹ (by positivity)
      (inv_le_one_of_one_le₀ (by linarith))
    rw [inv_mul_cancel_left₀ hp.ne', ← div_eq_inv_mul] at hb
    change u ≤ h y / (2 * M)
    rw [← he y]
    exact hau.trans (hb.trans (div_le_div_of_nonneg_right
      (hmono (mul_nonneg hp.le ha0) hy) hp.le))

private def Dominated (μ ν : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → Integrable f μ →
    Integrable (fun x ↦ f (-x)) μ → Integrable f ν → (∫ x, f x ∂μ) ≤ ∫ y, f y ∂ν

private lemma convex_order {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hi : Integrable id μ) (h0 : (∫ x, x ∂μ) = 0)
    (hs : MeasurePreserving (fun x ↦ -x) ν ν) {M : ℝ} (hM : 1 ≤ M)
    (ht : ∀ t : ℝ, 0 ≤ t → μ.real {x | t ≤ |x|} ≤ M * ν.real {x | 2 * M * t ≤ |x|}) :
    Dominated μ ν := by
  intro f hf hfμ hneg hfν
  have hc := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hj := hf.map_integral_le hc.continuousOn isClosed_univ
    (.of_forall fun _ ↦ Set.mem_univ _) hi.neg hneg
  change f (∫ x, -x ∂μ) ≤ ∫ x, f (-x) ∂μ at hj
  rw [integral_neg (fun x : ℝ ↦ x), h0, neg_zero] at hj
  have hneg' : Integrable (fun x ↦ f (-x)) ν :=
    (hs.integrable_comp hfν.aestronglyMeasurable).mpr hfν
  have he := push hs hc.measurable
  have hn := (even_part hf).1
  have hm : 0 < M := by linarith
  have hb := integrate_tails ((hfμ.add hneg).sub (integrable_const (2 * f 0)))
    (((hfν.add hneg').sub (integrable_const (2 * f 0))).div_const (2 * M))
    hn (fun x ↦ div_nonneg (hn x) (by positivity)) hm.le (even_tail hM ht hf)
  have hu : Integrable (fun x ↦ f x + f (-x)) μ := hfμ.add hneg
  have hv : Integrable (fun x ↦ f x + f (-x)) ν := hfν.add hneg'
  change (∫ x, f x + f (-x) - 2 * f 0 ∂μ) ≤
    M * ∫ x, (f x + f (-x) - 2 * f 0) / (2 * M) ∂ν at hb
  rw [integral_div, integral_sub hu (integrable_const _), integral_sub hv (integrable_const _),
    integral_add hfμ hneg, integral_add hfν hneg', he,
    integral_const, integral_const, probReal_univ, probReal_univ, one_smul] at hb
  field_simp at hb
  linarith

/-! ### Replacing one independent coordinate at a time -/

private def test (T : Set (Mat m)) (p : ℝ) (x : Fin m → ℝ) := loss T p (diag x)

private lemma test_integrable (hT : Bounded T) (hp : 1 ≤ p)
    (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ i, Moments (μ i) id) :
    Integrable (test T p) (Measure.pi μ) := by
  have h (i : Fin m) : Moments (Measure.pi μ) (fun z ↦ z i) :=
    fun q hq ↦ (hm i q hq).comp_measurePreserving (measurePreserving_eval μ i)
  exact integrable_loss hT hp (A := fun z ↦ diag z) (diag_moments (x := id) h)

private lemma replace_one (hT : Bounded T) (hp : 1 ≤ p)
    (μ ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (hu : ∀ i, Moments (μ i) id)
    (hv : ∀ i, Moments (ν i) id) (i : Fin m) (hi : Dominated (μ i) (ν i))
    (he : ∀ j, j ≠ i → μ j = ν j) :
    (∫ z, test T p z ∂Measure.pi μ) ≤ ∫ z, test T p z ∂Measure.pi ν := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ k =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) ↦ ℝ) i).symm
    let R := Measure.pi fun j ↦ μ (i.succAbove j)
    have hμ : MeasurePreserving e ((μ i).prod R) (Measure.pi μ) :=
      MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove μ i)
    have hν : MeasurePreserving e ((ν i).prod R) (Measure.pi ν) := by
      have hr : R = Measure.pi (fun j ↦ ν (i.succAbove j)) :=
        congrArg Measure.pi (funext fun j ↦ he _ (i.succAbove_ne j))
      rw [hr]
      exact MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove ν i)
    let F := test T p ∘ e
    have hF : Integrable F ((μ i).prod R) :=
      (hμ.integrable_comp (test_integrable hT hp μ hu).aestronglyMeasurable).mpr
        (test_integrable hT hp μ hu)
    have hG : Integrable F ((ν i).prod R) :=
      (hν.integrable_comp (test_integrable hT hp ν hv).aestronglyMeasurable).mpr
        (test_integrable hT hp ν hv)
    rw [← hμ.integral_comp' (test T p), ← hν.integral_comp' (test T p)]
    change (∫ z, F z ∂(μ i).prod R) ≤ ∫ z, F z ∂(ν i).prod R
    rw [integral_prod_symm _ hF, integral_prod_symm _ hG]
    refine integral_mono_ae hF.integral_prod_right hG.integral_prod_right ?_
    filter_upwards [hF.prod_left_ae, hG.prod_left_ae] with z hz gz
    refine hi (fun t ↦ F (t,z)) ?_ hz ?_ gz
    · refine ⟨convex_univ, fun a _ b _ r s hr hs hrs ↦ ?_⟩
      have ha : diag (e (r • a + s • b,z)) =
          r • diag (e (a,z)) + s • diag (e (b,z)) := by
        funext l j
        by_cases hj : j = l
        · subst j
          simp only [diag, Pi.add_apply, Pi.smul_apply, ↓reduceIte, smul_eq_mul]
          revert l
          rw [i.forall_iff_succAbove]
          constructor
          · simp [e]
          · intro u
            simp [e, ← add_mul, hrs]
        · simp [diag, hj]
      change loss T p (diag (e (r • a + s • b,z))) ≤ _
      rw [ha]
      exact (convex_loss hT hp).2 (Set.mem_univ _) (Set.mem_univ _) hr hs hrs
    · refine integrable_loss hT hp (A := fun t ↦ diag (e (-t,z)))
        (diag_moments (x := fun t ↦ e (-t,z)) ?_)
      refine i.forall_iff_succAbove.mpr ⟨?_, fun j ↦ ?_⟩
      · simpa [e] using (show Moments (μ i) (fun t ↦ -t) from
          fun q hq ↦ (hu i q hq).neg)
      · simpa [e] using (show Moments (μ i) (fun _ ↦ z j) from fun _ _ ↦ memLp_const _)

private lemma tensor (hT : Bounded T) (hp : 1 ≤ p)
    (μ ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (hu : ∀ i, Moments (μ i) id)
    (hv : ∀ i, Moments (ν i) id) (hd : ∀ i, Dominated (μ i) (ν i)) :
    (∫ z, test T p z ∂Measure.pi μ) ≤ ∫ z, test T p z ∂Measure.pi ν := by
  let R (s : Finset (Fin m)) (i : Fin m) := if i ∈ s then ν i else μ i
  have hR (s : Finset (Fin m)) (i : Fin m) : IsProbabilityMeasure (R s i) := by
    unfold R; split <;> infer_instance
  have hM (s : Finset (Fin m)) (i : Fin m) : Moments (R s i) id := by
    unfold R; split
    · exact hv i
    · exact hu i
  have h (s : Finset (Fin m)) : (∫ z, test T p z ∂Measure.pi μ) ≤
      ∫ z, test T p z ∂Measure.pi (R s) := by
    induction s using Finset.induction_on with
    | empty => simp [R]
    | @insert i s hi ih =>
      refine ih.trans (replace_one hT hp _ _ (hM s) (hM (insert i s)) i ?_ ?_)
      · simpa [R,hi] using hd i
      · intro j hj
        simp [R,hj]
  simpa [R] using h univ

/-! ### Lower tails of the Gaussian inner product -/

private def a₀ := (√(2 * π))⁻¹ * exp (-1)
private def b₀ := a₀ * exp (-1) / 2

private lemma a_pos : 0 < a₀ := by unfold a₀; positivity
private lemma b_pos : 0 < b₀ := by unfold b₀; have := a_pos; positivity

/-- Integrate the density over the unit interval starting at t. -/
private lemma normal_lower {t : ℝ} (ht : 0 ≤ t) :
    a₀ * exp (-(t ^ 2)) ≤ (gaussianReal 0 1).real (Set.Icc t (t+1)) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      (fun x _ ↦ gaussianPDFReal_nonneg _ _ x))]
  calc
    _ = ∫ _ in Set.Icc t (t+1), a₀ * exp (-(t ^ 2)) := by
      rw [setIntegral_const, volume_real_Icc_of_le (by linarith)]
      simp
    _ ≤ _ := by
      refine setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Icc fun x hx ↦ ?_
      simp only [a₀, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, mul_assoc,
        ← exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp]
      nlinarith [mul_self_le_mul_self (ht.trans hx.1) hx.2, sq_nonneg (t-1)]

private lemma normal_projection (u : V n) {t : ℝ} (ht : 0 ≤ t) :
    a₀ * exp (-(t ^ 2)) ≤ (stdGaussian (V n)).real {x | ‖u‖ * t ≤ |⟪u,x⟫|} := by
  have he : (stdGaussian (V n)).map (innerSL ℝ u) = (gaussianReal 0 1).map (‖u‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
  let A := {s : ℝ | ‖u‖ * t ≤ |s|}
  have hm : MeasurableSet A := measurableSet_le measurable_const measurable_id.abs
  change _ ≤ (stdGaussian (V n)).real ((innerSL ℝ u) ⁻¹' A)
  rw [← map_measureReal_apply (innerSL ℝ u).continuous.measurable hm, he,
    map_measureReal_apply (by fun_prop) hm]
  refine (normal_lower ht).trans (measureReal_mono fun x hx ↦ ?_)
  exact (mul_le_mul_of_nonneg_left hx.1 (norm_nonneg _)).trans (le_abs_self _)

private def frobSq (S : V n →L[ℝ] V n) :=
  opTrace (ContinuousLinearMap.adjoint S ∘L S)

private def basisVec (i : Fin n) : V n := EuclideanSpace.single i 1

private lemma frob_eq (S : V n →L[ℝ] V n) :
    frobSq S = ∑ i, ‖S (basisVec i)‖ ^ 2 := by
  simp only [frobSq, opTrace, basisVec, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

private lemma proj_coord (hs : ContinuousLinearMap.adjoint S = S) (i : Fin n) (x : V n) :
    ⟪S (basisVec i), x⟫ = (S x) i := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hs]
  simp [basisVec, EuclideanSpace.inner_single_left]

private lemma frob_pos (hs : ContinuousLinearMap.adjoint S = S) (hne : S ≠ 0) :
    0 < frobSq S := by
  rw [frob_eq]
  have hn : ∃ i, S (basisVec i) ≠ 0 := by
    by_contra! hz
    apply hne
    ext x i
    rw [← proj_coord hs, hz, inner_zero_left]
    rfl
  obtain ⟨i,hi⟩ := hn
  exact sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩

/-- Sum the squared lengths of the rows whose Gaussian projection has
magnitude at least one standard deviation. The sum is bounded by both
the squared Frobenius norm and the realized squared norm. -/
private lemma frob_lower (hs : ContinuousLinearMap.adjoint S = S) (hne : S ≠ 0) :
    b₀ ≤ (stdGaussian (V n)).real {x | √(b₀ * frobSq S) ≤ ‖S x‖} := by
  let μ := stdGaussian (V n)
  let w := fun i ↦ ‖S (basisVec i)‖ ^ 2
  let E := fun i ↦ {x : V n | ‖S (basisVec i)‖ ≤ |⟪S (basisVec i), x⟫|}
  let W := fun x ↦ ∑ i, (E i).indicator (fun _ ↦ w i) x
  let A := {x : V n | √(b₀ * frobSq S) ≤ ‖S x‖}
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  have hE (i) : MeasurableSet (E i) := measurableSet_le measurable_const (by fun_prop)
  have hW (i) (_ : i ∈ univ) : Integrable ((E i).indicator (fun _ ↦ w i)) μ :=
    (integrable_const _).indicator (hE i)
  have hF : frobSq S = ∑ i, w i := frob_eq _
  have hf := frob_pos hs hne
  have hb := b_pos
  have hl : 2 * b₀ * frobSq S ≤ ∫ x, W x ∂μ := by
    unfold W
    rw [integral_finsetSum _ hW, hF, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [integral_indicator_const _ (hE i), smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h := normal_projection (S (basisVec i)) zero_le_one
    rw [show 2 * b₀ = a₀ * exp (-1) by unfold b₀; ring]
    simpa [μ,E] using h
  have hu : (∫ x, W x ∂μ) ≤ ∫ x, b₀ * frobSq S + A.indicator (fun _ ↦ frobSq S) x ∂μ := by
    refine integral_mono (integrable_finsetSum _ hW)
      ((integrable_const _).add ((integrable_const _).indicator hA)) fun x ↦ ?_
    change W x ≤ b₀ * frobSq S + A.indicator (fun _ ↦ frobSq S) x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [hF]
      refine sum_le_sum fun i _ ↦ ?_
      by_cases hi : x ∈ E i <;> simp [hi, w]
    · rw [Set.indicator_of_notMem hx, add_zero]
      have hx' : ‖S x‖ < √(b₀ * frobSq S) := lt_of_not_ge hx
      refine le_trans (b := ‖S x‖ ^ 2) ?_ (by
        nlinarith [sq_sqrt (mul_pos hb hf).le, norm_nonneg (S x)])
      rw [EuclideanSpace.real_norm_sq_eq]
      refine sum_le_sum fun i _ ↦ ?_
      by_cases hi : x ∈ E i
      · rw [Set.indicator_of_mem hi]
        change ‖S (basisVec i)‖ ≤ |⟪S (basisVec i), x⟫| at hi
        rw [proj_coord hs] at hi
        simpa [w] using pow_le_pow_left₀ (norm_nonneg _) hi 2
      · rw [Set.indicator_of_notMem hi]
        exact sq_nonneg _
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hA),
    integral_const, probReal_univ, one_smul, integral_indicator_const _ hA, smul_eq_mul] at hu
  change b₀ ≤ μ.real A
  apply le_of_mul_le_mul_right _ hf
  linarith

/-- One direction on which the operator is at least half as large as its norm
suffices for the large-deviation bound. -/
private lemma op_lower (hs : ContinuousLinearMap.adjoint S = S) (hne : S ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) :
    a₀ * exp (-(u ^ 2)) ≤
      (stdGaussian (V n)).real {x | ‖S‖ / 2 * u ≤ ‖S x‖} := by
  obtain ⟨v, hv, he⟩ := S.exists_lt_apply_of_lt_opNorm (half_lt_self (norm_pos_iff.mpr hne))
  refine (normal_projection (S v) hu).trans (measureReal_mono fun x hx ↦ ?_)
  change ‖S v‖ * u ≤ |⟪S v, x⟫| at hx
  rw [← ContinuousLinearMap.adjoint_inner_right, hs] at hx
  exact (mul_le_mul_of_nonneg_right he.le hu).trans (hx.trans
    ((abs_real_inner_le_norm v (S x)).trans (mul_le_of_le_one_left (norm_nonneg _) hv.le)))

private lemma cond_lower {H : V n →L[ℝ] V n} (hh : ContinuousLinearMap.adjoint H = H)
    {r u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ r * u) :
    (stdGaussian (V n)).real {x | r ≤ ‖(H ∘L H) x‖} * (a₀ * exp (-(u ^ 2))) ≤
      (chaos H).real {y | t ≤ |y|} := by
  let μ := stdGaussian (V n)
  let A := {x : V n | r ≤ ‖(H ∘L H) x‖}
  let E := {z : V n × V n | t ≤ |⟪H z.1, H z.2⟫|}
  let b := a₀ * exp (-(u ^ 2))
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  have hE : MeasurableSet E := measurableSet_le measurable_const (by fun_prop)
  have hm : MeasurePreserving H μ (rowLaw H) := ⟨H.continuous.measurable, rfl⟩
  have he : (chaos H).real {y | t ≤ |y|} = (μ.prod μ).real E := by
    unfold chaos
    have hd : MeasurableSet {y : ℝ | t ≤ |y|} := measurableSet_le measurable_const measurable_id.abs
    rw [map_measureReal_apply ip_meas hd, ← (hm.prod hm).map_eq,
      map_measureReal_apply (hm.prod hm).measurable (ip_meas hd)]
    rfl
  have hi : Integrable (E.indicator (1 : V n × V n → ℝ)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).indicator hE
  rw [he, ← integral_indicator_one hE, integral_prod _ hi]
  change μ.real A * b ≤ _
  rw [← smul_eq_mul, ← integral_indicator_const b hA]
  refine integral_mono ((integrable_const b).indicator hA) hi.integral_prod_left fun x ↦ ?_
  let D := {y : V n | t ≤ |⟪H x, H y⟫|}
  have hd : MeasurableSet D := measurableSet_le measurable_const (by fun_prop)
  have hed : (fun y ↦ E.indicator 1 (x,y)) = D.indicator (1 : V n → ℝ) := by
    funext y
    simp [Set.indicator, E, D]
  dsimp only
  rw [hed, integral_indicator_one hd]
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    refine (normal_projection ((H ∘L H) x) hu).trans (measureReal_mono fun y hy ↦ ?_)
    change t ≤ |⟪H x, H y⟫|
    rw [← ContinuousLinearMap.adjoint_inner_left, hh]
    exact ht.trans ((mul_le_mul_of_nonneg_right hx hu).trans hy)
  · rw [Set.indicator_of_notMem hx]
    exact measureReal_nonneg

private def mass := min (b₀ * a₀) (a₀ * a₀)
private def rate := b₀⁻¹ + 4
private lemma mass_pos : 0 < mass := lt_min (mul_pos b_pos a_pos) (mul_pos a_pos a_pos)

/-- Conditioning gives a normal variable with scale ‖H²x‖. A fixed lower
quantile of this scale gives the quadratic exponent. A large projection
of x in one direction gives the linear exponent. -/
private lemma chaos_lower {H : V n →L[ℝ] V n} (hh : ContinuousLinearMap.adjoint H = H)
    (hne : H ∘L H ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    let S := H ∘L H
    mass * exp (-rate * min (t ^ 2 / frobSq S) (t / ‖S‖)) ≤
      (chaos H).real {y | t ≤ |y|} := by
  intro S
  have hs : ContinuousLinearMap.adjoint S = S := by
    unfold S; rw [ContinuousLinearMap.adjoint_comp, hh]
  have hn : 0 < ‖S‖ := norm_pos_iff.mpr hne
  have hf := frob_pos hs hne
  have hb := b_pos
  have ha := a_pos
  rcases le_total (t ^ 2 / frobSq S) (t / ‖S‖) with h | h
  · rw [min_eq_left h]
    let r := √(b₀ * frobSq S)
    have hr : 0 < r := sqrt_pos.mpr (mul_pos hb hf)
    have hr2 : r ^ 2 = b₀ * frobSq S := sq_sqrt (by positivity)
    have he : (t / r) ^ 2 = b₀⁻¹ * (t ^ 2 / frobSq S) := by
      rw [div_pow, hr2]; field_simp
    refine le_trans ?_ (cond_lower hh (div_nonneg ht hr.le)
      (le_of_eq (mul_div_cancel₀ t hr.ne').symm))
    calc
      _ ≤ b₀ * a₀ * exp (-((t / r) ^ 2)) := by
        refine mul_le_mul (min_le_left _ _) (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
        rw [he]
        unfold rate
        linarith [div_nonneg (sq_nonneg t) hf.le]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (frob_lower hs hne) (by positivity)
  · rw [min_eq_right h]
    let u := √(2 * t / ‖S‖)
    have hu : 0 ≤ u := sqrt_nonneg _
    have hu2 : u ^ 2 = 2 * t / ‖S‖ := sq_sqrt (by positivity)
    have he : t = ‖S‖ / 2 * u * u := by
      rw [mul_assoc, ← sq, hu2]; field_simp
    refine le_trans ?_ (cond_lower hh hu he.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (op_lower hs hne hu)
      (mul_nonneg ha.le (exp_pos _).le))
    rw [mul_mul_mul_comm a₀ _ a₀ _, ← exp_add, hu2]
    refine mul_le_mul (min_le_right _ _) (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
    unfold rate
    rw [mul_div_assoc]
    linarith [mul_nonneg (inv_pos.mpr hb).le (div_nonneg ht hn.le)]

/-! ### Matching the Bernstein bound to the Gaussian law -/

private def mult := max 1 (2 / mass)
private def stretch (c : ℝ) := max 1 (rate / c)
private def dec (c : ℝ) := 2 * mult * stretch c

private lemma mult_ge : 1 ≤ mult := le_max_left _ _
private lemma stretch_ge (c : ℝ) : 1 ≤ stretch c := le_max_left _ _
private lemma dec_ge (c : ℝ) : 1 ≤ dec c :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) mult_ge)
    (stretch_ge _)

private lemma rescale {c K F R t : ℝ} (hc : 0 < c) (hk : 1 ≤ K)
    (hf : 0 < F) (hr : 0 < R) (ht : 0 ≤ t) :
    let u := stretch c * K ^ 2 * t
    2 * exp (-c * min (u ^ 2 / (K ^ 4 * F)) (u / (K ^ 2 * R))) ≤
      mult * (mass * exp (-rate * min (t ^ 2 / F) (t / R))) := by
  intro u
  have hK : 0 < K := by linarith
  have hl := stretch_ge c
  have hl' : 0 < stretch c := by linarith
  have hr' : rate ≤ c * stretch c :=
    (div_le_iff₀' hc).mp (le_max_right _ _)
  have h1 : u ^ 2 / (K ^ 4 * F) = stretch c ^ 2 * (t ^ 2 / F) := by
    unfold u; field_simp
  have h2 : u / (K ^ 2 * R) = stretch c * (t / R) := by
    unfold u; field_simp
  rw [h1, h2, ← mul_assoc mult]
  refine mul_le_mul ((div_le_iff₀ mass_pos).mp (le_max_right _ _))
    (exp_le_exp.mpr ?_) (exp_pos _).le (mul_nonneg (zero_le_one.trans mult_ge) mass_pos.le)
  rw [neg_mul, neg_mul, neg_le_neg_iff, mul_min_of_nonneg _ _ hc.le]
  have hr2 : rate ≤ c * stretch c ^ 2 :=
    hr'.trans (mul_le_mul_of_nonneg_left (by nlinarith) hc.le)
  rw [← mul_assoc, ← mul_assoc c]
  exact le_min
    (mul_le_mul hr2 (min_le_left _ _) (le_min (by positivity) (by positivity)) (by positivity))
    (mul_le_mul hr' (min_le_right _ _) (le_min (by positivity) (by positivity)) (by positivity))

private def centered (P : Measure Ω) (x : Ω → Rows m n) (i : Fin m) (w : Ω) :=
  ‖x w i‖ ^ 2 - ∫ v, ‖x v i‖ ^ 2 ∂P

private lemma centered_meas {x : Ω → Rows m n} (hx : IndepSubGaussianRows P x S K)
    (i : Fin m) : Measurable (centered P x i) :=
  ((hx.meas i).norm.pow_const 2).sub measurable_const

private lemma sq_moments {x : Ω → Rows m n} (hx : IndepSubGaussianRows P x S K)
    (i : Fin m) : Moments P (fun w ↦ ‖x w i‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using (row_moments hx i).inner (row_moments hx i)

private lemma centered_moments [IsProbabilityMeasure P] {x : Ω → Rows m n}
    (hx : IndepSubGaussianRows P x S K) (i : Fin m) :
    Moments (P.map (centered P x i)) id := by
  intro q hq
  rw [memLp_map_measure_iff aestronglyMeasurable_id (centered_meas hx i).aemeasurable]
  exact (sq_moments hx i q hq).sub (memLp_const _)

private lemma centered_zero {x : Ω → Rows m n}
    (hx : IndepSubGaussianRows P x S K) (i : Fin m) (hs : S = 0) :
    ∀ᵐ w ∂P, centered P x i w = 0 := by
  have h (j : Fin n) : ∀ᵐ w ∂P, (x w i) j = 0 := by
    simpa [basisVec, EuclideanSpace.inner_single_left] using
      (hx.psi2_le i (basisVec j)).2.1 (by simp [hs])
  have ha : (fun w ↦ ‖x w i‖ ^ 2) =ᵐ[P] fun _ ↦ 0 := by
    filter_upwards [ae_all_iff.mpr h] with w hw
    have hz : x w i = 0 := by ext j; exact hw j
    simp [hz]
  unfold centered
  rw [integral_congr_ae ha, integral_zero]
  simp only [sub_zero]
  exact ha

private def scaled (S : V n →L[ℝ] V n) (c : ℝ) := (chaos S).map (c * ·)
private instance scaled_prob {c : ℝ} : IsProbabilityMeasure (scaled S c) :=
  by unfold scaled; infer_instance

private lemma scaled_neg (S : V n →L[ℝ] V n) (c : ℝ) :
    MeasurePreserving (fun t ↦ -t) (scaled S c) (scaled S c) := by
  refine ⟨by fun_prop, ?_⟩
  unfold scaled
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    show (fun t ↦ -t) ∘ (c * ·) = (c * ·) ∘ (fun t ↦ -t) by funext t; simp,
    ← Measure.map_map (by fun_prop) (chaos_neg S).measurable, (chaos_neg S).map_eq]

private lemma row_comparison [IsProbabilityMeasure P] {x : Ω → Rows m n} {c : ℝ}
    (hx : IndepSubGaussianRows P x (S ∘L S) K)
    (hb : RowNormBernstein P x (S ∘L S) K c)
    (hs : ContinuousLinearMap.adjoint S = S) (i : Fin m) :
    Dominated (P.map (centered P x i)) (scaled S (dec c * K ^ 2)) := by
  have hm := centered_meas hx i
  have h0 : (∫ z, z ∂P.map (centered P x i)) = 0 := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    unfold centered
    rw [integral_sub (sq_moments hx i).integrable (integrable_const _)]
    simp
  refine convex_order (centered_moments hx i).integrable h0 (scaled_neg _ _) mult_ge ?_
  intro u hu
  have hM := mult_ge
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hx.K_ge
  have hl : 0 < stretch c := lt_of_lt_of_le zero_lt_one (stretch_ge _)
  have hD : 0 < dec c := lt_of_lt_of_le zero_lt_one (dec_ge _)
  have hmeas (t : ℝ) : MeasurableSet {z : ℝ | t ≤ |z|} :=
    measurableSet_le measurable_const measurable_id.abs
  rw [map_measureReal_apply hm (hmeas u)]
  change P.real {w | u ≤ |centered P x i w|} ≤ _
  rcases hu.eq_or_lt with hz | hu'
  · subst u
    simpa [abs_nonneg] using hM
  by_cases he : S ∘L S = 0
  · have hz : {w | u ≤ |centered P x i w|} =ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [centered_zero hx i he] with w hw
      simp [hw, hu'.not_ge]
    rw [measureReal_congr hz, measureReal_empty]
    positivity
  have hsym : ContinuousLinearMap.adjoint (S ∘L S) = S ∘L S := by
    rw [ContinuousLinearMap.adjoint_comp, hs]
  let t := u / (stretch c * K ^ 2)
  have ht : 0 ≤ t := by unfold t; positivity
  have hut : stretch c * K ^ 2 * t = u := mul_div_cancel₀ _ (by positivity)
  have hb' := rescale hb.1 hx.K_ge (frob_pos hsym he) (norm_pos_iff.mpr he) ht
  dsimp only at hb'
  rw [hut] at hb'
  refine (hb.2 i u hu).trans (hb'.trans (mul_le_mul_of_nonneg_left
    ((chaos_lower hs he ht).trans ?_) (zero_le_one.trans hM)))
  unfold scaled
  rw [map_measureReal_apply (by fun_prop) (hmeas _)]
  refine measureReal_mono fun z hz ↦ ?_
  change 2 * mult * u ≤ |dec c * K ^ 2 * z|
  rw [abs_mul, abs_of_pos (by positivity : 0 < dec c * K ^ 2)]
  refine le_trans (b := dec c * K ^ 2 * t) ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [← hut]
  unfold dec
  exact le_of_eq (by ring)

private lemma scaled_pairs [IsProbabilityMeasure P] {g g' : Ω → Rows m n}
    (hg : IndepGaussianRows P g S) (hg' : IndepGaussianRows P g' S)
    (hi : IndepFun g g' P) (c : ℝ) :
    MeasurePreserving (fun w i ↦ c * ⟪g w i, g' w i⟫) P
      (Measure.pi fun _ ↦ scaled S c) := by
  have h : MeasurePreserving ip ((rowLaw S).prod (rowLaw S)) (chaos S) := ⟨ip_meas, rfl⟩
  have h' : MeasurePreserving (c * ·) (chaos S) (scaled S c) := ⟨by fun_prop, rfl⟩
  exact (measurePreserving_pi _ _ (fun _ : Fin m ↦ h'.comp h)).comp (gauss_pairs hg hg' hi)

private lemma diagonal_loss [IsProbabilityMeasure P] {x g g' : Ω → Rows m n} {c : ℝ}
    (hx : IndepSubGaussianRows P x (S ∘L S) K)
    (hb : RowNormBernstein P x (S ∘L S) K c)
    (hg : IndepGaussianRows P g S) (hg' : IndepGaussianRows P g' S)
    (hi : IndepFun g g' P) (hT : Bounded T) (hp : 1 ≤ p) :
    (∫ w, test T p (fun i ↦ centered P x i w) ∂P) ≤
    ∫ w, test T p (fun i ↦ dec c * K ^ 2 * ⟪g w i, g' w i⟫) ∂P := by
  let a := dec c * K ^ 2
  let μ := fun i ↦ P.map (centered P x i)
  let ν := fun _ : Fin m ↦ scaled S a
  have hx' : iIndepFun (centered P x) P :=
    hx.indep.comp (fun i v ↦ ‖v‖ ^ 2 - ∫ w, ‖x w i‖ ^ 2 ∂P) (by intro i; fun_prop)
  have h1 : MeasurePreserving (fun w i ↦ centered P x i w) P (Measure.pi μ) :=
    ⟨.of_eval (centered_meas hx), hx'.map_fun_eq_pi_map
      (fun i ↦ (centered_meas hx i).aemeasurable)⟩
  have h2 := scaled_pairs hg hg' hi a
  have hy (i : Fin m) : Moments (ν i) id := by
    have h := (measurePreserving_eval ν i).comp h2
    intro q hq
    rw [← h.map_eq, memLp_map_measure_iff aestronglyMeasurable_id h.measurable.aemeasurable]
    exact (((gaussian_moments hg i).inner (gaussian_moments hg' i)) q hq).const_mul a
  have hm : Measurable (test T p) := (continuous_loss hT hp).measurable.comp diag_meas
  exact (push h1 hm).le.trans ((tensor hT hp μ ν (centered_moments hx) hy
    (row_comparison hx hb hg.symm)).trans (push h2 hm).ge)

/-- The diagonal comparison uses a constant depending only on the Bernstein exponent. -/
theorem diagonalComparison (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {m n : ℕ} (x g g' : Ω → Fin m → V n) (S : V n →L[ℝ] V n) (K : ℝ)
        (T : Set (Matrix (Fin m) (Fin m) ℝ)),
        IndepSubGaussianRows P x (S ∘L S) K → RowNormBernstein P x (S ∘L S) K c →
        IndepGaussianRows P g S → IndepGaussianRows P g' S → IndepFun g g' P →
        (∃ M : ℝ, ∀ B ∈ T, ∀ i j, |B i j| ≤ M) → ∀ p : ℝ, 1 ≤ p →
        lpNorm P p (fun w ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
          |∑ i, B i i * (‖x w i‖ ^ 2 - ∫ v, ‖x v i‖ ^ 2 ∂P)|) '' T)) ≤
        C * K ^ 2 * lpNorm P p (fun w ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
          |∑ i, ∑ j, B i j * ⟪g w i, g' w j⟫|) '' T)) := by
  refine ⟨dec c, dec_ge c, ?_⟩
  intro Ω _ P _ m n x g g' S K T hx hb hg hg' hi hT p hp
  have hl := diagonal_loss (c := c) hx ⟨hc, hb.2⟩ hg hg' hi hT hp
  have hr := diag_project hg hg' hi hT hp (dec c * K ^ 2)
  have h := lp_le (A := fun w ↦ diag (fun i ↦ centered P x i w))
    (D := fun w ↦ cross (fun i ↦ (g w i, g' w i))) hT hp
    (mul_nonneg (zero_le_one.trans (dec_ge c)) (sq_nonneg K))
    (fun i j ↦ (gaussian_moments hg i).inner (gaussian_moments hg' j)) (hl.trans hr)
  simp_rw [score_diag] at h
  exact h

/-- The two row predicates are inferred from the expected type. The projections
identify the consumer's row assumptions with the library assumptions. -/
theorem quadraticDecoupling
    {SubRows : ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω →
      ∀ {m n : ℕ}, (Ω → Fin m → V n) → (V n →L[ℝ] V n) → ℝ → Prop}
    {GaussRows : ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω →
      ∀ {m n : ℕ}, (Ω → Fin m → V n) → (V n →L[ℝ] V n) → Prop}
    (toSub : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {m n : ℕ} {x : Ω → Fin m → V n} {S : V n →L[ℝ] V n} {K : ℝ},
      SubRows P x S K → IndepSubGaussianRows P x S K := by
        intro Ω _ P m n x S K h
        exact ⟨h.K_ge, h.meas, h.indep, h.mean_zero, h.cov_eq, h.psi2_le⟩)
    (toGauss : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {m n : ℕ} {g : Ω → Fin m → V n} {S : V n →L[ℝ] V n},
      GaussRows P g S → IndepGaussianRows P g S := by
        intro Ω _ P m n g S h
        exact ⟨h.symm, h.meas, h.indep, h.law⟩) :
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m n : ℕ} (ξ ξ' : Ω → Fin m → V n) (Sig : V n →L[ℝ] V n) (K : ℝ)
    (𝓑 : Set (Matrix (Fin m) (Fin m) ℝ)),
    SubRows P ξ Sig K →
    SubRows P ξ' Sig K →
    IndepFun ξ ξ' P →
    IdentDistrib ξ ξ' P P →
    (∃ M : ℝ, ∀ B ∈ 𝓑, ∀ i j : Fin m, |B i j| ≤ M) →
    ∀ p : ℝ, 1 ≤ p →
      lpNorm P p (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
        |∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, B i j * ⟪ξ ω i, ξ ω j⟫|) '' 𝓑)) ≤
      4 * lpNorm P p (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
        |∑ i : Fin m, ∑ j : Fin m, B i j * ⟪ξ ω i, ξ' ω j⟫|) '' 𝓑))) ∧
  (∀ cB : ℝ, 0 < cB → ∃ C_dec : ℝ, 1 ≤ C_dec ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m n : ℕ} (ξ g g' : Ω → Fin m → V n) (SigHalf : V n →L[ℝ] V n) (K : ℝ)
      (𝓑 : Set (Matrix (Fin m) (Fin m) ℝ)),
      let Sig := SigHalf ∘L SigHalf
      SubRows P ξ Sig K →
      RowNormBernstein P ξ Sig K cB →
      GaussRows P g SigHalf →
      GaussRows P g' SigHalf →
      IndepFun g g' P →
      (∃ M : ℝ, ∀ B ∈ 𝓑, ∀ i j : Fin m, |B i j| ≤ M) →
      ∀ p : ℝ, 1 ≤ p →
        lpNorm P p (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
          |∑ i : Fin m, B i i * (‖ξ ω i‖ ^ 2 - ∫ ω', ‖ξ ω' i‖ ^ 2 ∂P)|) '' 𝓑)) ≤
        C_dec * K ^ 2 * lpNorm P p (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
          |∑ i : Fin m, ∑ j : Fin m, B i j * ⟪g ω i, g' ω j⟫|) '' 𝓑))) := by
  constructor
  · intro Ω _ P _ m n x y S K T hx hy hi he hT p hp
    exact offDiagonal (toSub hx) (toSub hy) hi he hT hp
  · intro c hc
    obtain ⟨C, hC, h⟩ := diagonalComparison c hc
    refine ⟨C, hC, ?_⟩
    intro Ω _ P _ m n x g g' S K T Sig hx hb hg hg' hi hT p hp
    exact h P x g g' S K T (toSub hx) hb (toGauss hg) (toGauss hg') hi hT p hp

end QuadraticDecoupling
