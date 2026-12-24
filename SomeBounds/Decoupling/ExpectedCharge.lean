import SomeBounds.Decoupling.ExpectedSections

/-!
# Integrating the two powers against the same array

All maxima here use a single draw of the independent rows. In particular
overlapping label tuples share their observations. Conditioning the sum of
squares on a group of rows gives the one-block section squared.
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.SectionMaximum
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails LargeTerms

variable {D C S : Type*} [Fintype D] [Fintype C] {n : ℕ} [NeZero n]
    [MeasurableSpace S] {p R : ℝ}
    {ν : D → Fin n → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
    {u : D → Fin n → S → C} {g : (D → Fin n) → (D → S) → ℝ}
    (H : Input ν u g)

def coord (j : D) (l : D → Fin n) := l j

def squares (ν : D → Fin n → Measure S) (u : D → Fin n → S → C)
    (g : (D → Fin n) → (D → S) → ℝ) (l : D → Fin n) (X : D → Fin n → S) : ℝ :=
  table ν u g (pick l (encode u X)) ^ 2

def largest (H : Input ν u g) (p : ℝ) (i : Index D) (X : D → Fin n → S) : ℝ :=
  univ.sup' univ_nonempty fun l : D → Fin n =>
    pricedSq (weights H) (table ν u g) p i (pick l (encode u X))

/-- The one-block terms are expressed as conditional second moments. In
the second family each operator norm is already multiplied by its price.
The half-order norm of a squared maximum is the original p-norm squared. -/
structure Controls (H : Input ν u g) (p R : ℝ) : Prop where
  energy : ∀ B : Finset D, (p/2) ^ B.card *
    Rows.moment (rows ν) (p/2) (Rows.biggest ν coord univ_nonempty B (squares ν u g)) ≤ R ^ 2
  sections : ∀ i : Index D, Rows.moment (rows ν) (p/2) (largest H p i) ≤ R ^ 2

omit [NeZero n] in
include H in
lemma sq_array (hp : 2 ≤ p) :
    Rows.Array ν coord (p/2) (squares ν u g) := by
  refine ⟨fun _ _ => sq_nonneg _, ?_, ?_, ?_⟩
  · intro l
    exact read_measurable (row_cells H.cells) (fun X => table ν u g (pick l X) ^ 2)
  · intro l
    exact encode_lp H.cells (fun X => table ν u g (pick l X) ^ 2) _ (by linarith)
  · intro l X Y e
    have hpick : pick l (encode u X) = pick l (encode u Y) := by
      funext j
      exact Prod.ext rfl (congrArg (u j (l j)) (e j))
    rw [squares, squares, hpick]

lemma largest_nn (p : ℝ) (i : Index D) (X : D → Fin n → S) : 0 ≤ largest H p i X := by
  obtain ⟨l,hl⟩ := (univ_nonempty : (univ : Finset (D → Fin n)).Nonempty)
  exact (sq_nonneg _).trans (le_sup' (fun k : D → Fin n =>
    pricedSq (weights H) (table ν u g) p i (pick k (encode u X))) hl)

lemma pay_two (hp : 2 ≤ p) (i : Index D) :
    summedTerm (weights H) (table ν u g) p i ≤ (p ^ exponent univ i) ^ 2 *
      ∫ X, row univ (squares ν u g) X * largest H p i X ^ (p/2-1) ∂rows ν := by
  refine (charge _ _ hp i).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  let v (z : D → Fin n × C) := table ν u g z ^ 2 *
    pricedSq (weights H) (table ν u g) p i z ^ (p/2-1)
  rw [sum_law H v]
  have hi (l : D → Fin n) : Integrable (fun X => v (pick l (encode u X))) (rows ν) :=
    encode_integrable ν H.cells (fun X => v (pick l X))
  have hj : Integrable (fun X => row univ (squares ν u g) X *
      largest H p i X ^ (p/2-1)) (rows ν) :=
    encode_integrable ν H.cells fun X =>
      (∑ l : D → Fin n, table ν u g (pick l X) ^ 2) *
        (univ.sup' univ_nonempty fun k : D → Fin n =>
          pricedSq (weights H) (table ν u g) p i (pick k X)) ^ (p/2-1)
  rw [← integral_finsetSum univ (fun l _ => hi l)]
  refine integral_mono (integrable_finsetSum univ (fun l _ => hi l)) hj fun X => ?_
  simp only [row, sum_mul]
  refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sq_nonneg _) ?_ (by linarith)) (sq_nonneg _)
  exact le_sup' (fun k : D → Fin n =>
    pricedSq (weights H) (table ν u g) p i (pick k (encode u X))) hl

lemma two_moments (hp : 2 ≤ p) (hC : Controls H p R) (i : Index D) :
    (∫ X, row univ (squares ν u g) X * largest H p i X ^ (p/2 - 1) ∂rows ν) ≤
      Rows.orderConstant (Fintype.card D) * (R ^ 2) ^ (p/2) := by
  have hq : 1 ≤ p/2 := by linarith
  have hA := sq_array H hp
  have hZ := hA.rosenthal hq univ_nonempty hC.energy
  rcases hq.eq_or_lt with hq | hq
  · rw [← hq] at hZ ⊢
    simp only [Rows.moment, inv_one, Real.rpow_one] at hZ
    simpa only [sub_self, Real.rpow_zero, mul_one, Real.rpow_one] using hZ
  let v (X : D → Fin n → C) := univ.sup' univ_nonempty fun k : D → Fin n =>
    pricedSq (weights H) (table ν u g) p i (pick k X)
  have hM := largest_nn H p i
  have he := Rows.holder hq (row_nn hA.nn univ) hM (read_measurable (row_cells H.cells) v)
    (hA.row_lp univ) (encode_lp H.cells v _ (by linarith))
  refine he.trans ((mul_le_mul hZ
    (Real.rpow_le_rpow (Rows.moment_nn hM _ _) (hC.sections i) (by linarith))
      (Real.rpow_nonneg (Rows.moment_nn hM _ _) _)
      (mul_nonneg ((show (0 : ℝ) ≤ 1 by norm_num).trans (Rows.orderConstant_one _))
        (sq_nonneg R))).trans_eq ?_)
  rw [mul_assoc, ← Real.rpow_one_add' (sq_nonneg R) (by linarith),
    show 1 + (p/2 - 1) = p/2 by ring]

end SomeBounds.Decoupling.SectionMaximum
