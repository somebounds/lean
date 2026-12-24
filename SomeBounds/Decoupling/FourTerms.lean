module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Four scales for order-two canonical sums

The probability bound applies to any real random variable satisfying
the four-term moment inequality. A zero coefficient imposes no restriction
on the exponent chosen in Markov's inequality.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.FourTerms

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Z : Ω → ℝ} {K A B C D t p u r s : ℝ}

/-- The moment hypothesis, with the integral included so it is meaningful
also for a variable whose higher moments have not yet been checked. -/
def MomentBound (μ : Measure Ω) (Z : Ω → ℝ) (K C D B A : ℝ) : Prop :=
  ∀ p : ℝ, 2 ≤ p → Integrable (fun x => |Z x| ^ p) μ ∧
    (∫ x, |Z x| ^ p ∂μ) ^ p⁻¹ ≤
      K * (Real.sqrt p * C + p * D + p ^ (3/2 : ℝ) * B + p ^ 2 * A)

/-- Markov at the real order p. -/
lemma markov_exp (hp : 0 < p) (ht : 0 < t)
    (hi : Integrable (fun x => |Z x| ^ p) μ)
    (hm : (∫ x, |Z x| ^ p ∂μ) ^ p⁻¹ ≤ t / Real.exp 1) :
    μ.real {x | t ≤ |Z x|} ≤ Real.exp (-p) := by
  have hn : ∀ x, 0 ≤ |Z x| ^ p := fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hi0 : 0 ≤ ∫ x, |Z x| ^ p ∂μ := integral_nonneg hn
  have he := Real.rpow_le_rpow (Real.rpow_nonneg hi0 p⁻¹) hm hp.le
  rw [Real.rpow_inv_rpow hi0 hp.ne', Real.div_rpow ht.le (Real.exp_pos _).le,
    ← Real.exp_mul, one_mul] at he
  have hsub : {x | t ≤ |Z x|} ⊆ {x | t ^ p ≤ |Z x| ^ p} :=
    fun _ hx => Real.rpow_le_rpow ht.le hx hp.le
  apply (measureReal_mono hsub).trans
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos ht p)).mp
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hn) hi _).trans he

/-- Choose any order at which each of the four summands costs at most
one fourth of the threshold after multiplication by e K. -/
theorem tail_at (h : MomentBound μ Z K C D B A) (ht : 0 < t)
    (hC : 4 * Real.exp 1 * K * (Real.sqrt u * C) ≤ t)
    (hD : 4 * Real.exp 1 * K * (u * D) ≤ t)
    (hB : 4 * Real.exp 1 * K * (u ^ (3/2 : ℝ) * B) ≤ t)
    (hA : 4 * Real.exp 1 * K * (u ^ 2 * A) ≤ t) :
    μ.real {x | t ≤ |Z x|} ≤ Real.exp (2-u) := by
  rcases le_total 2 u with hu | hu
  · obtain ⟨hi, hm⟩ := h u hu
    apply le_trans (b := Real.exp (-u)) _ (Real.exp_le_exp.mpr (by linarith))
    apply markov_exp (by linarith) ht hi
    refine hm.trans ((le_div_iff₀ (Real.exp_pos 1)).mpr ?_)
    linarith only [hC, hD, hB, hA]
  · exact measureReal_le_one.trans (Real.one_le_exp (sub_nonneg.mpr hu))

/-- The same factor 1/M² works for every power s at least one half. -/
lemma scaled_term {L M : ℝ} (hM : 1 ≤ M) (ht : 0 < t) (hr : 0 ≤ r)
    (hs : 1/2 ≤ s) (hL : 0 ≤ L) (h : L = 0 ∨ r ≤ (t/L) ^ s⁻¹) :
    M * ((r / M^2) ^ s * L) ≤ t := by
  rcases h with h | h
  · simpa [h] using ht.le
  rcases hL.eq_or_lt with h0 | hl
  · simpa [← h0] using ht.le
  have hs0 : 0 < s := by linarith
  have hM0 : 0 < M := by linarith
  have hrL : r ^ s * L ≤ t := by
    apply (le_div_iff₀ hl).mp
    have hh := Real.rpow_le_rpow hr h hs0.le
    rwa [Real.rpow_inv_rpow (div_nonneg ht.le hl.le) hs0.ne'] at hh
  have hpow : M ≤ (M^2) ^ s := by
    rw [← Real.rpow_two, ← Real.rpow_mul hM0.le]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM
      (show 1 ≤ 2*s by linarith)
  rw [Real.div_rpow hr (sq_nonneg M), div_mul_eq_mul_div, ← mul_div_assoc]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (pow_pos hM0 2) s)).mpr
  exact (mul_le_mul_of_nonneg_left hrL hM0.le).trans
    ((mul_le_mul_of_nonneg_right hpow ht.le).trans_eq (mul_comm _ _))

/-- Any common lower bound on the rates with nonzero denominators works.
Taking the largest such r gives the minimum over the active scales. -/
theorem tail (h : MomentBound μ Z K C D B A) (hK : 1 ≤ K) (ht : 0 < t)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (rC : C = 0 ∨ r ≤ (t/C)^2) (rD : D = 0 ∨ r ≤ t/D)
    (rB : B = 0 ∨ r ≤ (t/B)^(2/3 : ℝ)) (rA : A = 0 ∨ r ≤ Real.sqrt (t/A)) :
    μ.real {x | t ≤ |Z x|} ≤ Real.exp (2 - r / (4 * Real.exp 1 * K)^2) := by
  have hM : 1 ≤ 4 * Real.exp 1 * K := by
    have h1 := Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)
    nlinarith
  apply tail_at h ht
  · rw [Real.sqrt_eq_rpow]
    apply scaled_term hM ht hr le_rfl hC
    norm_num [Real.rpow_two] at *
    exact rC
  · have h1 := scaled_term (s := 1) hM ht hr (by norm_num) hD
      (by simpa only [inv_one, Real.rpow_one] using rD)
    simpa only [Real.rpow_one] using h1
  · apply scaled_term hM ht hr (by norm_num) hB
    rwa [show (3/2 : ℝ)⁻¹ = 2/3 by norm_num]
  · rw [← Real.rpow_two (r / _)]
    apply scaled_term hM ht hr (by norm_num) hA
    simpa only [Real.sqrt_eq_rpow, one_div] using rA

/-- The usual four-rate formula when the four scales are positive. -/
theorem tail_min (h : MomentBound μ Z K C D B A) (hK : 1 ≤ K) (ht : 0 < t)
    (hC : 0 < C) (hD : 0 < D) (hB : 0 < B) (hA : 0 < A) :
    μ.real {x | t ≤ |Z x|} ≤ Real.exp (2 -
      min (min ((t/C)^2) (t/D)) (min ((t/B)^(2/3 : ℝ)) (Real.sqrt (t/A))) /
        (4 * Real.exp 1 * K)^2) := by
  apply tail h hK ht hC.le hD.le hB.le hA.le
  · exact le_min (le_min (sq_nonneg _) (div_nonneg ht.le hD.le))
      (le_min (Real.rpow_nonneg (div_nonneg ht.le hB.le) _) (Real.sqrt_nonneg _))
  · exact .inr ((min_le_left _ _).trans (min_le_left _ _))
  · exact .inr ((min_le_left _ _).trans (min_le_right _ _))
  · exact .inr ((min_le_right _ _).trans (min_le_left _ _))
  · exact .inr ((min_le_right _ _).trans (min_le_right _ _))

/-- If all four coefficients vanish, already the second moment vanishes. -/
theorem tail_zero (h : MomentBound μ Z K 0 0 0 0) (ht : 0 < t) :
    μ.real {x | t ≤ |Z x|} = 0 := by
  obtain ⟨hi, hm⟩ := h 2 le_rfl
  simp only [mul_zero, add_zero] at hm
  have hn : ∀ x, 0 ≤ |Z x| ^ (2:ℝ) := fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have h2 : (0:ℝ) < 2 := by norm_num
  have he := (Real.rpow_inv_le_iff_of_pos (integral_nonneg hn) le_rfl h2).mp hm
  rw [Real.zero_rpow h2.ne'] at he
  have hsub : {x | t ≤ |Z x|} ⊆ {x | t ^ (2:ℝ) ≤ |Z x| ^ (2:ℝ)} :=
    fun _ hx => Real.rpow_le_rpow ht.le hx h2.le
  refine le_antisymm ((measureReal_mono hsub).trans ?_) measureReal_nonneg
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos ht (2:ℝ))).mp
  rw [mul_zero]
  exact (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hn) hi _).trans he

lemma cube_le_exp (hp : 2 ≤ p) : p^3 ≤ (9:ℝ)^p := by
  have h1 : p ≤ Real.exp (p/2) := by
    rw [show p/2 = (p/2-1)+1 by ring, Real.exp_add]
    have he := Real.add_one_le_exp (p/2-1)
    linarith [mul_le_mul_of_nonneg_left (Real.exp_one_gt_two.le) (Real.exp_pos (p/2-1)).le]
  have h2 : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  calc
    p^3 ≤ Real.exp (p/2)^3 := pow_le_pow_left₀ (by linarith) h1 _
    _ = Real.exp (3*(p/2)) := by simpa using (Real.exp_nat_mul (p/2) 3).symm
    _ ≤ Real.exp (2*p) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (9:ℝ)^p := by
      rw [Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_pos _).le h2 (by linarith)

/-- Interpolate the column and entry moments with the same argument.
In the two applications w is p√p or p². No positivity of L is needed. -/
lemma interpolate {w L Y : ℝ} (hp : 2 ≤ p) (hw : 0 ≤ w) (hw' : w ≤ p^2)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hY : 0 ≤ Y) (h : Y ≤ L^(p-2)*C^2) :
    w * Y ^ p⁻¹ ≤ 9 * (w*L + Real.sqrt p*C) := by
  have hp0 : 0 < p := by linarith
  let R := w*L + Real.sqrt p*C
  have hR : 0 ≤ R := by unfold R; positivity
  have h2 : (w*C)^2 ≤ (9:ℝ)^p * R^2 := by
    calc
      (w*C)^2 ≤ (p^2*C)^2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hw' hC) _
      _ = p^3 * (Real.sqrt p*C)^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hp0.le]
        ring
      _ ≤ (9:ℝ)^p * R^2 := mul_le_mul (cube_le_exp hp)
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (mul_nonneg hw hL)) 2)
        (sq_nonneg _) (by positivity)
  have he : w ^ p = w ^ (p-2) * w^2 := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg hw (by linarith) (by norm_num),
      show p-2+2=p by ring]
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp0).mp
  rw [Real.mul_rpow hw (Real.rpow_nonneg hY _), Real.rpow_inv_rpow hY hp0.ne',
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 9) hR]
  calc
    w^p * Y ≤ w^p * (L^(p-2)*C^2) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hw _)
    _ = (w*L)^(p-2) * (w*C)^2 := by rw [Real.mul_rpow hw hL, he]; ring
    _ ≤ R^(p-2) * ((9:ℝ)^p * R^2) := mul_le_mul
      (Real.rpow_le_rpow (mul_nonneg hw hL) (le_add_of_nonneg_right (by positivity)) (by linarith))
      h2 (sq_nonneg _) (Real.rpow_nonneg hR _)
    _ = (9:ℝ)^p * R^p := by
      rw [mul_left_comm, ← Real.rpow_two R,
        ← Real.rpow_add_of_nonneg hR (by linarith) (by norm_num), show p-2+2=p by ring]

lemma hilbert_scale (hp : 2 ≤ p) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) :
    Real.sqrt ((p*B)^2 + Real.exp 2 * (5*C^2 + 2*p*D^2)) ≤
      p*B + 9*C + 6*Real.sqrt p*D := by
  have hp0 : 0 < p := by linarith
  have he : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  have hx : 0 ≤ p*B * (9*C) := by positivity
  have hy : 0 ≤ (p*B + 9*C) * (6*Real.sqrt p*D) := by positivity
  have hz : (6*Real.sqrt p*D)^2 = 36*p*D^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp0.le]
    ring
  linarith only [hx, hy, hz, sq_nonneg C, mul_nonneg hp0.le (sq_nonneg D),
    mul_le_mul_of_nonneg_right he (show 0 ≤ 5*C^2 + 2*p*D^2 by positivity)]

/-- Combine the two scalar estimates, the estimate on the conditional
standard deviation and the column and entry moments. Here z is the norm
of the target sum, w that of the conditional standard deviation, and v
the norm over columns with counting measure on their labels. -/
theorem assemble {z w v Y H : ℝ} (hp : 2 ≤ p)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hz : z ≤ 2 * Real.sqrt p * w + 2*p * v)
    (hw : w ≤ Real.sqrt ((p*B)^2 + Real.exp 2 * (5*C^2 + 2*p*D^2)))
    (hv : v ≤ 2 * Real.sqrt p * Y ^ p⁻¹ + 2*p * H ^ p⁻¹)
    (hY : 0 ≤ Y) (hY' : Y ≤ B^(p-2) * C^2)
    (hH : 0 ≤ H) (hH' : H ≤ A^(p-2) * C^2) :
    z ≤ 90 * (Real.sqrt p * C + p*D + p^(3/2 : ℝ)*B + p^2*A) := by
  have hp0 : 0 < p := by linarith
  have hsq : Real.sqrt p ≤ p :=
    Real.sqrt_le_iff.mpr ⟨hp0.le, by nlinarith⟩
  have h1 := interpolate (w := p * Real.sqrt p) hp (by positivity)
    (by rw [sq]; exact mul_le_mul_of_nonneg_left hsq hp0.le) hC hB hY hY'
  have h2 := interpolate hp (sq_nonneg p) le_rfl hC hA hH hH'
  have h3 := mul_le_mul_of_nonneg_left (hw.trans (hilbert_scale hp hC hD hB))
    (show 0 ≤ 2 * Real.sqrt p by positivity)
  have h4 := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*p by positivity)
  have h5 : Real.sqrt p * Real.sqrt p * D = p*D := by
    rw [← sq, Real.sq_sqrt hp0.le]
  have he : p ^ (3/2 : ℝ) = p * Real.sqrt p := by
    rw [Real.sqrt_eq_rpow, show (3/2 : ℝ) = 1+1/2 by norm_num,
      Real.rpow_add hp0, Real.rpow_one]
  rw [he]
  linarith only [hz, h1, h2, h3, h4, h5, show 0 ≤ p*D by positivity,
    show 0 ≤ p * Real.sqrt p * B by positivity, show 0 ≤ p^2 * A by positivity]

end SomeBounds.Decoupling.FourTerms
