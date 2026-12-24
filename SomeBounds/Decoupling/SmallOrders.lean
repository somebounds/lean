module

public import SomeBounds.Decoupling.Uncap

/-!
# The low-moment Rosenthal estimate

Taking the rth power, with r between zero and one, makes the sum
subadditive in its set of terms. The moment order p/r is now above one.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.Low
open Rows

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {F : Finset K → (J → I → E) → ℝ} {a : Finset K} {L q : ℝ}

variable {H : K → (J → I → E) → ℝ} {p r : ℝ}

def power (r : ℝ) (H : K → (J → I → E) → ℝ) (s : Finset K) (x : J → I → E) :=
  row s H x ^ r

lemma high {r p : ℝ} (hr : 0 < r) (hp : r < p) : 1 < p/r :=
  (one_lt_div hr).mpr hp

lemma power_lp {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hn : ∀ x, 0 ≤ f x) (hm : Measurable f) (hi : MemLp f (ENNReal.ofReal p) μ)
    (hr : 0 < r) (hp : r < p) :
    MemLp (fun x => f x ^ r) (ENNReal.ofReal (p/r)) μ := by
  have hq := zero_lt_one.trans (high hr hp)
  have he (x) : (f x ^ r)^(p/r) = f x ^ p := by
    rw [← Real.rpow_mul (hn x),mul_div_cancel₀ _ hr.ne']
  refine (integrable_norm_rpow_iff (hm.pow_const r).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp ?_
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (hn _) r), ENNReal.toReal_ofReal hq.le,he]
    using int_power hn (hr.trans hp).le hi

lemma finite (h : Rows.Array ν d p H) (hr : 0 < r) (hp : r < p) :
    FiniteMoment ν (p/r) (power r H) := by
  have hm (s) : Measurable (row s H) := Finset.measurable_fun_sum s fun k _ => h.meas k
  exact ⟨fun _ _ => Real.rpow_nonneg (row_nn h.nn _ _) _,
    fun s => (hm s).pow_const r,fun s => power_lp (row_nn h.nn s) (hm s) (h.row_lp s) hr hp⟩

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma increasing (h : Rows.Array ν d p H) (hr : 0 ≤ r)
    ⦃s t : Finset K⦄ (hst : s ⊆ t) (x) : power r H s x ≤ power r H t x :=
  Real.rpow_le_rpow (row_nn h.nn s x)
    (sum_le_sum_of_subset_of_nonneg hst fun k _ _ => h.nn k x) hr

lemma min_sub {a b c z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hc : c ≤ a + b) : min c z ≤ min a z + min b z := by
  by_cases h : a ≤ z
  · rw [min_eq_left h]
    rcases le_total b z with h'|h'
    · rw [min_eq_left h']
      exact (min_le_left _ _).trans hc
    rw [min_eq_right h']
    exact (min_le_right _ _).trans (le_add_of_nonneg_left ha)
  rw [min_eq_right (le_of_not_ge h)]
  exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min hb hz))

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma bounded (h : Rows.Array ν d p H) (hr : 0 < r) (hr' : r ≤ 1) (n : ℕ) :
    Bounded d n (cap n (power r H)) := by
  constructor
  · intro x
    simp [cap,power,row,Real.zero_rpow hr.ne']
  · exact fun _ _ hst x => min_le_min (increasing h hr.le hst x) le_rfl
  · intro s t x
    have hu : row (s ∪ t) H x ≤ row s H x + row t H x := by
      refine (le_add_of_nonneg_right (row_nn h.nn (s ∩ t) x)).trans_eq ?_
      exact sum_union_inter
    exact min_sub (Real.rpow_nonneg (row_nn h.nn s x) r)
      (Real.rpow_nonneg (row_nn h.nn t x) r) (Nat.cast_nonneg _)
      ((Real.rpow_le_rpow (row_nn h.nn _ _) hu hr.le).trans
        (Real.rpow_add_le_add_rpow (row_nn h.nn s x) (row_nn h.nn t x) hr.le hr'))
  · intro s x y hxy
    have he : row s H x = row s H y := sum_congr rfl fun k hk => h.uses k x y (hxy k hk)
    simp only [cap,power,he]
  · intro s
    have hm : Measurable (row s H) := Finset.measurable_fun_sum s fun k _ => h.meas k
    exact (hm.pow_const r).min measurable_const
  · exact fun _ _ => min_le_right _ _

def term (ν : J → I → Measure E) (d : J → K → I) (p r : ℝ) (ha : a.Nonempty)
    (H : K → (J → I → E) → ℝ) (A : Finset J) :=
  value ν d (p/r) ha A Aᶜ (power r H)

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma cost_power (h : Rows.Array ν d p H) (hr : 0 < r) (a : Finset K) :
    cost (rows ν) (p/r) (power r H a) = ∫ x, row a H x ^ p ∂law ν := by
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change (row a H x ^ r)^(p/r) = row a H x ^ p
  rw [← Real.rpow_mul (row_nn h.nn _ _), mul_div_cancel₀ _ hr.ne']

lemma empty_term (ν : J → I → Measure E) [∀ j i, IsProbabilityMeasure (ν j i)]
    (d : J → K → I) (ha : a.Nonempty) (H : K → (J → I → E) → ℝ) (p r : ℝ) :
    term ν d p r ha H ∅ = (∫ x, row a H x ^ r ∂law ν) ^ (p/r) := by
  have he (x y : J → I → E) : draw univ x y = y := by funext j; simp [draw]
  simp only [term,value,peak_empty,compl_empty,cost,marginal,he,integral_const,
    probReal_univ,one_smul,power,law]

/-- Every conditional maximum is controlled by the full moment. -/
theorem lower (h : Rows.Array ν d p H) (hr : 0 < r) (hp : r < p)
    (ha : a.Nonempty) (A : Finset J) :
    term ν d p r ha H A ≤ ∫ x, row a H x ^ p ∂law ν :=
  ((finite h hr hp).lower (high hr hp).le (increasing h hr.le) d ha A Aᶜ).trans_eq
    (cost_power h hr a)

/-- The converse holds with a constant depending only on the order
of the array and the ratio p/r. No lower bound on p is needed. -/
theorem rosenthal (h : Rows.Array ν d p H) (hr : 0 < r) (hr' : r ≤ 1) (hp : r < p)
    (ha : a.Nonempty) (hl : ∀ A, term ν d p r ha H A ≤ L) :
    (∫ x, row a H x ^ p ∂law ν) ≤ factor (Fintype.card J) (p/r) * L := by
  have hn := hl ∅
  rw [empty_term] at hn
  have hL := (Real.rpow_nonneg
    (integral_nonneg fun x => Real.rpow_nonneg (row_nn h.nn a x) r) (p/r)).trans hn
  rw [← cost_power h hr a]
  exact (finite h hr hp).upper (high hr hp).le (bounded h hr hr') ha hL hl

end SomeBounds.Decoupling.LargeTerms.Low
end
