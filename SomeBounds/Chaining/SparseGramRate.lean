import SomeBounds.Chaining.SparseGramGrid

/-!
# The rate in the sparse-blocks lemma

For t ≤ 2, the net dimension q satisfies t² q ≤ 16. Thus the logarithm of the
net size, including the grid factor, costs at most a constant times log(2d)/t².
This gives the two terms in the sparse-blocks bound in SDID.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
namespace GenericChaining

variable {m d N : ℕ} {a b t : ℝ}

theorem sparseDim_mul_sq (d : ℕ) (ht : 0 < t) (ht' : t ≤ 2) :
    t ^ 2 * sparseDim d t ≤ 16 := by
  have hu : sparseDim d t ≤ 2 * ⌈4 / t ^ 2⌉₊ :=
    (min_le_right _ _).trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  have hv : (sparseDim d t : ℝ) ≤ 2 * (⌈4 / t ^ 2⌉₊ : ℝ) := by exact_mod_cast hu
  have hx := Nat.ceil_lt_add_one (show 0 ≤ 4 / t ^ 2 by positivity)
  calc
    _ ≤ t ^ 2 * (2 * (4 / t ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    _ = 8 + 2 * t ^ 2 := by field_simp; ring
    _ ≤ 16 := by nlinarith

private theorem net_log (hd : 1 ≤ d) (q : ℕ) (hq : q ≤ d) :
    log (4 * ((9 ^ q * d.choose q : ℕ) : ℝ)) ≤
      (2 + 4 * q) * log (2 * d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hN : 0 < (9 ^ q * d.choose q : ℕ) :=
    Nat.mul_pos (by positivity) (Nat.choose_pos hq)
  have hu : ((9 ^ q * d.choose q : ℕ) : ℝ) ≤ (9 * (d : ℝ)) ^ q := by
    rw [mul_pow]
    exact_mod_cast Nat.mul_le_mul_left (9 ^ q) (Nat.choose_le_pow d q)
  have h9 : 9 * (d : ℝ) ≤ (2 * (d : ℝ)) ^ 4 := by
    rw [mul_pow]
    nlinarith [le_self_pow₀ hd' (show (4 : ℕ) ≠ 0 by decide)]
  have h2 : (4 : ℝ) ≤ (2 * d : ℝ) ^ 2 := by nlinarith
  calc
    _ ≤ log ((2 * d : ℝ) ^ 2 * ((2 * d : ℝ) ^ 4) ^ q) :=
      log_le_log (by positivity) (mul_le_mul h2
        (hu.trans (pow_le_pow_left₀ (by positivity) h9 _)) (by positivity) (by positivity))
    _ = _ := by
      rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
      push_cast
      ring

theorem sparseLog_grid_le (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : (N : ℝ) ≤ (2 * d : ℝ) ^ b) (ht : 0 < t) (ht' : t ≤ 2) :
    t ^ 2 * sparseLog d t (gridLevel a d N ^ 2) ≤
      (76 + 4 * (a+b)) * log (2 * d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog := log_nonneg (show (1 : ℝ) ≤ 2 * d by linarith)
  have hg := pow_le_pow_left₀ (gridLevel_nonneg a d N) (gridLevel_le a hd hN hc) 2
  rw [sq_sqrt (by positivity)] at hg
  have hnet := net_log hd (sparseDim d t) (min_le_left _ _)
  refine (mul_le_mul_of_nonneg_left (add_le_add hnet hg) (sq_nonneg t)).trans ?_
  have h4 : t ^ 2 ≤ 4 := by nlinarith
  have hx : t ^ 2 * (2 + 4 * (sparseDim d t : ℝ) + (a + b + 1)) ≤ 76 + 4 * (a+b) := by
    nlinarith [sparseDim_mul_sq d ht ht', mul_le_mul_of_nonneg_right h4 (add_nonneg ha hb)]
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx hlog

/-- When the joint covariance is bounded by 1/m, a single threshold applies
at each t on a grid of at most (2d)^b radii. -/
def sparseGramRate (m d : ℕ) (a b t : ℝ) : ℝ :=
  let K := 76 + 4 * (a+b)
  8 * √(8 * K) * t * √(log (2 * d) / m) + 64 * K * (log (2 * d) / m)

theorem gramLevel_le_rate (hd : 1 ≤ d) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : (N : ℝ) ≤ (2 * d : ℝ) ^ b)
    (ht : 0 < t) (ht' : t ≤ 2) :
    gramLevel m d (1 / m) t (gridLevel a d N ^ 2) ≤ sparseGramRate m d a b t := by
  let K := 76 + 4 * (a+b)
  let u := sparseLog d t (gridLevel a d N ^ 2)
  have hK : 0 ≤ K := by unfold K; positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : t ^ 2 * u ≤ K * log (2 * d) := sparseLog_grid_le hd hN ha hb hc ht ht'
  have hroot : t * √(8 * (m : ℝ) * u) ≤ √(8 * K) * √(log (2 * d) / m) * m := by
    calc
      _ = √(t ^ 2 * (8 * m * u)) := by rw [sqrt_mul (sq_nonneg t), sqrt_sq ht.le]
      _ ≤ √((8 * K) * (log (2 * d) / m) * (m : ℝ) ^ 2) := by
        apply sqrt_le_sqrt
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left h hm'.le]
      _ = _ := by
        rw [sqrt_mul' _ (sq_nonneg (m : ℝ)), sqrt_sq hm'.le, sqrt_mul (by positivity)]
  have hroot' := mul_le_mul_of_nonneg_left hroot ht.le
  change 8 * (1 / (m : ℝ) * (√(8 * m * u) + 8 * u)) * t ^ 2 ≤
    8 * √(8 * K) * t * √(log (2 * d) / m) + 64 * K * (log (2 * d) / m)
  apply le_of_mul_le_mul_left _ hm'
  have hx : (m : ℝ) * (8 * (1 / (m : ℝ) * (√(8 * m * u) + 8 * u)) * t ^ 2) =
      8 * t * (t * √(8 * m * u)) + 64 * (t ^ 2 * u) := by field_simp; ring
  have hy : (m : ℝ) * (64 * K * (log (2 * d) / m)) = 64 * (K * log (2 * d)) := by
    field_simp
  rw [hx, mul_add, hy]
  nlinarith only [h, hroot']

theorem sparse_gram_rate_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure (EuclideanSpace ℝ (Fin m × Fin d))} [IsGaussian μ]
    (hd : 1 ≤ d) (hm : 1 ≤ m) (B : Ω → Fin m → V d)
    (hG : HasLaw (fun ω ↦ (WithLp.toLp 2 (fun ij : Fin m × Fin d ↦ B ω ij.1 ij.2) :
      EuclideanSpace ℝ (Fin m × Fin d))) μ P)
    (hmean : ∫ v, v ∂μ = 0) (hcov : ‖covarianceBilin μ‖ ≤ 1 / m)
    (G : Finset ℝ) (hG₀ : G.Nonempty) (ht : ∀ t ∈ G, 0 < t ∧ t ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : (G.card : ℝ) ≤ (2 * d : ℝ) ^ b) :
    P.real {ω | ∃ t ∈ G, ∃ x ∈ localL1Ball d t,
      sparseGramRate m d a b t < |sparseGram P B ω x|} ≤ exp (-(a * log (2 * d))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (sparse_gram_grid hd hm B hG hmean (one_div_pos.mpr hm') hcov G hG₀
      (fun t h => (ht t h).1) ha)
  rintro ω ⟨t, htG, x, hx, h⟩
  exact ⟨t, htG, x, hx, lt_of_le_of_lt
    (gramLevel_le_rate hd hm hG₀.card_pos ha hb hc (ht t htG).1 (ht t htG).2) h⟩

end GenericChaining
