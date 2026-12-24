import SomeBounds.Decoupling.ExpectedEnergy
import SomeBounds.Decoupling.ExpectedMoment

/-!
# The one-block partition pays for the conditional second moment

For a set B of fixed rows take the partition with the single block Bᶜ,
or the empty partition if all rows are fixed. Its squared section norm
is precisely the sum of conditional second moments. Consequently the
price of that partition covers the entire nonnegative Rosenthal bound.
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.SectionMaximum
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails LargeTerms

lemma moment_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {c p : ℝ}
    (hc : 0 ≤ c) (hp : 0 < p) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Rows.moment μ p (fun x => c * f x) = c * Rows.moment μ p f := by
  unfold Rows.moment
  simp only [fun x => Real.mul_rpow hc (hf x) (z := p), integral_const_mul]
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) (integral_nonneg fun x => Real.rpow_nonneg (hf x) _),
    Real.rpow_rpow_inv hc hp.ne']

variable {D C S : Type*} [Fintype D] [Fintype C] {n : ℕ} [NeZero n]
    [MeasurableSpace S] {p R : ℝ}
    {ν : D → Fin n → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
    {u : D → Fin n → S → C} {g : (D → Fin n) → (D → S) → ℝ}
    (H : Input ν u g)

theorem conditional_section (p : ℝ) (B : Finset D) :
    ∃ i : Index D, i.1 = univ \ B ∧ ∀ X, largest H p i X =
      (p ^ exponent univ i)^2 * Rows.biggest ν coord univ_nonempty B (squares ν u g) X := by
  obtain ⟨J,hJ⟩ := one_partition (weights H) (univ \ B)
  let i : Index D := ⟨univ \ B, J⟩
  refine ⟨i,rfl,fun X => ?_⟩
  let f (l : D → Fin n) := Rows.block ν coord univ B (squares ν u g) l X
  let w := (p ^ exponent univ i)^2
  have eq (l : D → Fin n) : pricedSq (weights H) (table ν u g) p i
      (pick l (encode u X)) = w * f l := by
    rw [pricedSq, mul_pow]
    dsimp only [f]
    rw [block_eq H, hJ]
    rfl
  have hw : 0 ≤ w := sq_nonneg _
  change _ = w * (univ.sup' univ_nonempty f)
  unfold largest
  simp only [eq]
  refine le_antisymm (sup'_le _ _ fun l hl =>
    mul_le_mul_of_nonneg_left (le_sup' f hl) hw) ?_
  obtain ⟨l,hl,he⟩ := exists_mem_eq_sup' univ_nonempty f
  rw [he]
  exact le_sup' (fun k => w * f k) hl

lemma sections_suffice (hp : 2 ≤ p)
    (hs : ∀ i : Index D, Rows.moment (rows ν) (p/2) (largest H p i) ≤ R^2) :
    Controls H p R := by
  refine ⟨fun B => ?_,hs⟩
  obtain ⟨i,hi,he⟩ := conditional_section H p B
  have hb := (sq_array H hp).biggest_nn univ_nonempty B
  have hq : 0 < p/2 := by linarith
  have hd : univ \ i.1 = B := by rw [hi, Finset.sdiff_sdiff_eq_self (subset_univ B)]
  have hc : (B.card : ℝ) ≤ exponent univ i := by
    unfold exponent
    rw [hd]
    exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg i.2.parts.card) zero_le_two)
  have hp1 : 1 ≤ p := by linarith
  have hw : (p/2)^B.card ≤ (p ^ exponent univ i)^2 := by
    have hx := Real.rpow_le_rpow_of_exponent_le hp1 hc
    rw [Real.rpow_natCast] at hx
    exact ((pow_le_pow_left₀ hq.le (by linarith : p/2 ≤ p) B.card).trans hx).trans
      (le_self_pow₀ (Real.one_le_rpow hp1 ((Nat.cast_nonneg _).trans hc)) (by decide))
  refine le_trans ?_ (hs i)
  have e : largest H p i =
      fun X => (p ^ exponent univ i)^2 * Rows.biggest ν coord univ_nonempty B
        (squares ν u g) X := funext he
  rw [e, moment_mul _ (sq_nonneg _) hq hb]
  exact mul_le_mul_of_nonneg_right hw (Rows.moment_nn hb _ _)

end SomeBounds.Decoupling.SectionMaximum
