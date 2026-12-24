import SomeBounds.Decoupling.ExpectedMaximum
import SomeBounds.Decoupling.TableTransfer.UResult

/-!
# The two powers paid by the full sum of squares

For each section factor out its p-2 power. Replace the remaining two powers
by the squared Hilbert norm, as in Adamczak (2006), proof of Theorem 6.
Summing over outside labels puts the same sum of squares under each maximum.
This lets us apply the nonnegative row bound just once, to the whole array.
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.SectionMaximum
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails LargeTerms

variable {D C S : Type*} [Fintype D] [Fintype C] {n : ℕ}
  {p : ℝ} (P : Marginals D (Fin n) C) (h : ArraySpace D (Fin n) C ℝ)

def pricedSq (p : ℝ) (i : Index D) (z : D → Fin n × C) : ℝ :=
  (p ^ exponent univ i * sliceNorm P i.2 h (fun j => z j)) ^ 2

theorem charge (hp : 2 ≤ p) (i : Index D) :
    summedTerm P h p i ≤ (p ^ exponent univ i) ^ 2 *
      ∑ z, fullWeight P z * (h z ^ 2 * pricedSq P h p i z ^ (p/2 - 1)) := by
  have hp0 : 0 ≤ p := by linarith
  let w := p ^ exponent univ i
  have hw : 0 ≤ w := Real.rpow_nonneg hp0 _
  rw [← (BlockTests.join i.1).sum_comp
    (fun z => fullWeight P z * (h z ^ 2 * pricedSq P h p i z ^ (p/2 - 1))),
     Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun x _ => ?_
  let f := fun y => h (BlockTests.join i.1 (x,y))
  let v := sliceNorm P i.2 h x
  have hv : 0 ≤ v := slice_nn _ _ _ _
  have he : v ^ 2 ≤ energy P i.1 f :=
    (pow_le_pow_left₀ hv (operator_le P i.2 f) 2).trans_eq (sq_sqrt (energy_nn P f))
  have hprice (y) : pricedSq P h p i (BlockTests.join i.1 (x,y)) = (w * v) ^ 2 := by
    unfold pricedSq
    simp only [BlockTests.outer]
    rfl
  have hpw : (w * v) ^ p = ((w * v) ^ 2) ^ (p / 2 - 1) * (w ^ 2 * v ^ 2) := by
    rw [split_power (mul_nonneg hw hv) hp, ← mul_pow, ← Real.rpow_natCast_mul (mul_nonneg hw hv)]
    simp only [Nat.cast_ofNat, show (2 : ℝ) * (p/2 - 1) = p-2 by ring]
  change outerWeight P i.1 x * (w * v) ^ p ≤ _
  rw [hpw]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg w))
      (Real.rpow_nonneg (sq_nonneg _) _)) (outer_nn P x)).trans_eq ?_
  simp only [energy, mul_sum, weight_join, hprice]
  refine sum_congr rfl fun y _ => ?_
  dsimp only [f, w]
  ring

variable [MeasurableSpace S] {ν : D → Fin n → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
    {u : D → Fin n → S → C} {g : (D → Fin n) → (D → S) → ℝ}

lemma read_measurable {J T : Type*} [Fintype J] [MeasurableSpace T]
    {q : J → T → C} (hc : partitioned q) (v : (J → C) → ℝ) :
    Measurable (read q v) := by
  rw [read_sum]
  exact Finset.measurable_fun_sum _ fun z _ => measurable_const.indicator (cell_meas hc z)

lemma encode_lp (hc : ∀ j i c, MeasurableSet (u j i ⁻¹' {c})) (v : (D → Fin n → C) → ℝ)
    (q : ℝ) (hq : 0 < q) :
    MemLp (fun X => v (encode u X)) (ENNReal.ofReal q) (rows ν) := by
  have hm : Measurable (fun X => v (encode u X)) := read_measurable (row_cells hc) v
  refine (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hq.le]
  exact encode_integrable _ hc (fun X => ‖v X‖ ^ q)

def pick (l : D → Fin n) (X : D → Fin n → C) (j : D) := (l j, X j (l j))

theorem sum_law (H : Input ν u g) (v : (D → Fin n × C) → ℝ) :
    (∑ z, fullWeight (weights H) z * v z) =
      ∑ l : D → Fin n, ∫ X, v (pick l (encode u X)) ∂rows ν := by
  let e := Equiv.arrowProdEquivProdArrow D (fun _ => Fin n) (fun _ => C)
  rw [← e.symm.sum_comp (fun z => fullWeight (weights H) z * v z), Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  let w := fun y : D → C => v (fun j => (l j,y j))
  have hc : partitioned (maps u l) := fun j => H.cells j (l j)
  have hl := Rows.selected_law (ν := ν) (fun j (k : D → Fin n) => k j) l
  have ht := read_integral (fun j => ν j (l j)) hc w
  rw [← hl.map_eq, integral_map hl.measurable.aemeasurable
    (read_measurable hc w).aestronglyMeasurable] at ht
  exact ht.symm

end SomeBounds.Decoupling.SectionMaximum
