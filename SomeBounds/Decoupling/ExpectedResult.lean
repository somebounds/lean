import SomeBounds.Decoupling.ExpectedPartition

/-!
# Expected maxima in the scalar partition bound

For bounded canonical kernels this is the finite-grid form of Adamczak,
Moment inequalities for U-statistics, Theorem 6 (p. 21). A single grid
works simultaneously for all the terms at the given moment order. The
maximum is taken before integration, with one draw for the whole array.
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.SectionMaximum
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails LargeTerms ScalarSections

variable {D C S : Type*} [Fintype D] [Fintype C] {n : ℕ} [NeZero n]
    [MeasurableSpace S] {p : ℝ}
    {ν : D → Fin n → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
    {u : D → Fin n → S → C} {g : (D → Fin n) → (D → S) → ℝ}

section Grid
variable (H : Input ν u g)

/-- Inside labels do not occur in a slice, so repeating them in the
maximum has no effect. -/
def maximum (i : Index D) (X : D → Fin n → S) :=
  univ.sup' univ_nonempty fun l : D → Fin n =>
    sliceNorm (weights H) i.2 (table ν u g) (fun j => pick l (encode u X) j)

lemma maximum_nn (i : Index D) (X : D → Fin n → S) : 0 ≤ maximum H i X := by
  obtain ⟨l,hl⟩ := (univ_nonempty : (univ : Finset (D → Fin n)).Nonempty)
  exact (slice_nn _ _ _ _).trans (le_sup' (fun k : D → Fin n =>
    sliceNorm (weights H) i.2 (table ν u g) (fun j => pick k (encode u X) j)) hl)

lemma largest_eq (hp : 2 ≤ p) (i : Index D) (X : D → Fin n → S) :
    largest H p i X = (p ^ exponent univ i * maximum H i X)^2 := by
  let f (l : D → Fin n) :=
    sliceNorm (weights H) i.2 (table ν u g) (fun j => pick l (encode u X) j)
  let w := p ^ exponent univ i
  have hw : 0 ≤ w := Real.rpow_nonneg (by linarith) _
  change (univ.sup' univ_nonempty fun l => (w * f l)^2) =
    (w * univ.sup' univ_nonempty f)^2
  refine le_antisymm (sup'_le _ _ fun l hl => pow_le_pow_left₀
    (mul_nonneg hw (show 0 ≤ f l from slice_nn _ _ _ _))
    (mul_le_mul_of_nonneg_left (le_sup' f hl) hw) _) ?_
  obtain ⟨l,hl,he⟩ := exists_mem_eq_sup' univ_nonempty f
  rw [he]
  exact le_sup' (fun k => (w * f k)^2) hl

def cost (p : ℝ) (i : Index D) := p ^ exponent univ i * Rows.moment (rows ν) p (maximum H i)

lemma cost_nn (hp : 2 ≤ p) (i : Index D) : 0 ≤ cost H p i :=
  mul_nonneg (Real.rpow_nonneg (by linarith) _) (Rows.moment_nn (maximum_nn H i) _ _)

lemma cost_sq (hp : 2 ≤ p) (i : Index D) :
    Rows.moment (rows ν) (p/2) (largest H p i) = cost H p i ^ 2 := by
  let f (X : D → Fin n → S) := p ^ exponent univ i * maximum H i X
  have hw : 0 ≤ p ^ exponent univ i := Real.rpow_nonneg (by linarith) _
  have hf (X) : 0 ≤ f X := mul_nonneg hw (maximum_nn H i X)
  have hpow (X) : largest H p i X ^ (p/2) = f X ^ p := by
    rw [largest_eq H hp]
    change (f X ^ 2) ^ (p/2) = _
    rw [← Real.rpow_natCast_mul (hf X)]
    simp only [Nat.cast_ofNat, show (2:ℝ) * (p/2) = p by ring]
  have he : Rows.moment (rows ν) p f = cost H p i :=
    moment_mul _ hw (by linarith : 0 < p) (maximum_nn H i)
  rw [← he]
  simp only [Rows.moment, hpow]
  have hn := integral_nonneg (μ := rows ν) (fun X => Real.rpow_nonneg (hf X) p)
  rw [← Real.rpow_two, ← Real.rpow_mul hn, inv_div, div_eq_mul_inv, mul_comm (2 : ℝ)]

lemma radius_max (hp : 2 ≤ p) :
    ∃ i ∈ terms (univ : Finset D), radius H p ≤ cost H p i := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' (terms_nonempty (univ : Finset D)) (cost H p)
  refine ⟨i,hi,radius_le H (cost_nn H hp i) (sections_suffice H hp fun j => ?_)⟩
  have hj : j ∈ terms (univ : Finset D) :=
    mem_sigma.mpr ⟨mem_powerset.mpr (subset_univ _),mem_univ _⟩
  rw [cost_sq H hp, ← he]
  exact pow_le_pow_left₀ (cost_nn H hp j) (le_sup' (cost H p) hj) 2

end Grid

def constant (D : Type*) [Fintype D] :=
  (2 * TableTransfer.multiplierOf D) * ((terms (univ : Finset D)).card : ℝ) *
    exp (2 * (Fintype.card D : ℝ)) * Rows.orderConstant (Fintype.card D)

lemma constant_nn (D : Type*) [Fintype D] : 0 ≤ constant D := by
  have hk := zero_le_one.trans (multiplier_ge_one D)
  have hc := zero_le_one.trans (Rows.orderConstant_one (Fintype.card D))
  unfold constant
  positivity

variable [Nonempty D] (H : Kernels ν g 2) {M : ℝ}

theorem one_term (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) :
    ∃ (Q : Questions S) (i : Index D), i ∈ terms (univ : Finset D) ∧
      (∫ X, ‖original g X‖ ^ p ∂rows ν) ^ p⁻¹ ≤
        constant D * cost (H.input le_rfl Q) p i := by
  obtain ⟨Q,hQ⟩ := expected_maximum H hm hv hp
  obtain ⟨i,hi,he⟩ := radius_max (H.input le_rfl Q) hp
  refine ⟨Q,i,hi,hQ.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left he (constant_nn D)

theorem moment (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) :
    ∃ Q : Questions S, (∫ X, ‖original g X‖ ^ p ∂rows ν) ≤ constant D ^ p *
      ∑ i ∈ terms (univ : Finset D), (p ^ exponent univ i) ^ p *
        ∫ X, maximum (H.input le_rfl Q) i X ^ p ∂rows ν := by
  obtain ⟨Q,i,hi,he⟩ := one_term H hm hv hp
  let T := H.input le_rfl Q
  have hn := integral_nonneg (μ := rows ν)
    (fun X => Real.rpow_nonneg (norm_nonneg (original g X)) p)
  have hp0 : 0 < p := by linarith
  have hk := constant_nn D
  have h := (Real.rpow_inv_le_iff_of_pos hn (mul_nonneg hk (cost_nn T hp i)) hp0).mp he
  rw [Real.mul_rpow hk (cost_nn T hp i), cost, Real.mul_rpow (Real.rpow_nonneg hp0.le _)
    (Rows.moment_nn (maximum_nn T i) _ _), Rows.moment_pow (maximum_nn T i) hp0] at h
  refine ⟨Q,h.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hk _))⟩
  exact single_le_sum (f := fun j => (p ^ exponent univ j)^p *
    ∫ X, maximum T j X ^ p ∂rows ν) (fun j _ => mul_nonneg
      (Real.rpow_nonneg (Real.rpow_nonneg hp0.le _) _)
      (integral_nonneg fun X => Real.rpow_nonneg (maximum_nn T j X) _)) hi

end SomeBounds.Decoupling.SectionMaximum
