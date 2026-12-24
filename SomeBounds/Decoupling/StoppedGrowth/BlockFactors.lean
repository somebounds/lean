import SomeBounds.Decoupling.BelowTwo

/-!
# From the square function to growth of an independent rectangle

Use all choices of one block per row. Jensen's inequality converts the
square function to the mean of the individual block moments. The number
of choices grows fast enough to pay for the sign comparison in each row.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {p : ℝ}

/-- For powers up to two, the mean square controls the mean power. -/
lemma block_average {K : Type*} [Fintype K] [Nonempty K]
    (hp : 1 ≤ p) (hu : p ≤ 2) (V : K → ℝ) :
    (Fintype.card K : ℝ)^(p/2) * (𝔼 k, |V k|^p) ≤ (∑ k, V k ^ 2)^(p/2) := by
  have hp0 := zero_lt_one.trans_le hp
  have h : (𝔼 k, |V k|^p) ≤ (𝔼 k, V k ^ 2)^(p/2) := by
    have hm : 0 ≤ 𝔼 k, |V k|^p := expect_nonneg fun _ _ => by positivity
    have hq : 0 ≤ 𝔼 k, V k ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
    rw [← inv_div]
    refine (Real.le_rpow_inv_iff_of_pos hm hq (by positivity : 0 < 2/p)).mpr ?_
    have hh := FiniteOrder.convex_power ((one_le_div hp0).mpr hu) (fun k => |V k|^p)
      (fun _ => by positivity)
    have eq (k) : (|V k|^p)^(2/p) = V k ^ 2 := by
      rw [← Real.rpow_mul (abs_nonneg _),mul_div_cancel₀ _ hp0.ne',Real.rpow_two,sq_abs]
    simpa only [eq] using hh
  have hq : 0 ≤ 𝔼 k, V k ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  rw [← Fintype.card_mul_expect (fun k => V k ^ 2),Real.mul_rpow (by positivity) hq]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma cost_signs {m : ℕ} (hm : 0 < m) (hp : 1 ≤ p) :
    (4:ℝ)^p * (loss m p * ((2:ℝ)^m)^p) ≤ ((256:ℝ)^m)^p := by
  have hp0 := zero_le_one.trans hp
  have h16 : (16:ℝ) * 9^m / 9 ≤ ((16:ℝ)^m)^p := by
    have h : (16:ℝ) * 9^m / 9 ≤ (16:ℝ)^m := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [pow_succ,pow_succ]
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9)
        (by norm_num : (9:ℝ) ≤ 16) n]
    refine h.trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16) (n := m)) hp
  have he : loss m p = 2^p * (16 * 9^m / 9) := by
    rw [loss,div_div_eq_mul_div,mul_div_assoc]
  have hs : (4:ℝ) * (2 * (16:ℝ)^m * (2:ℝ)^m) ≤ (256:ℝ)^m := by
    have h8 : (8:ℝ) ≤ 8^m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hm
    calc
      _ = 8 * (16^m * 2^m) := by ring
      _ ≤ 8^m * (16^m * 2^m) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = _ := by rw [← mul_pow,← mul_pow]; norm_num
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h16 (by positivity : (0:ℝ) ≤ 2^p)) (by positivity)) (by positivity)) ?_
  simpa only [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0 ≤ 2 * (16:ℝ)^m * 2^m),
    Real.mul_rpow (by positivity : (0:ℝ) ≤ 2 * (16:ℝ)^m) (by positivity : 0 ≤ (2:ℝ)^m),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ (16:ℝ)^m)]
    using Real.rpow_le_rpow (by positivity) hs hp0

lemma block_count (K J : Type*) [Fintype K] [Fintype J] [Nonempty J]
    (hk : 65536 ≤ Fintype.card K) (hp : 1 ≤ p) :
    (4:ℝ)^p * (loss (Fintype.card J) p * ((2:ℝ)^Fintype.card J)^p) ≤
    (Fintype.card (J → K) : ℝ)^(p/2) := by
  let m := Fintype.card J
  refine (cost_signs Fintype.card_pos hp).trans ?_
  rw [Fintype.card_fun,Nat.cast_pow]
  have hk' : (256:ℝ)^2 ≤ (Fintype.card K : ℝ) := by norm_num; exact_mod_cast hk
  have hh := Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by positivity) hk' m)
    (by linarith : 0 ≤ p/2)
  rw [← pow_mul,Nat.mul_comm, pow_mul,← Real.rpow_natCast_mul (by positivity : 0 ≤ (256:ℝ)^m),
    show (↑(2:ℕ) : ℝ) * (p/2) = p by push_cast;ring] at hh
  exact hh

end SomeBounds.Decoupling.StoppedBlocks
end
