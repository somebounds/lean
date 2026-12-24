import SomeBounds.Discrepancy.DonskerChains
import SomeBounds.Chaining.GenericChaining.AdmissibleChain

/-!
# The cutoff from the proof of Theorem 5.1

Mendelson, arXiv:1104.1508v1, pp. 33–34. With c₆ = 1, the last admissible
level satisfies (ρ/4) log₂ n < 2^s ≤ (ρ/2) log₂ n. The fallback is zero if
there is no such level. This differs from the printed statement on p. 30.
The elementary bounds here apply to 0 < ρ ≤ 2, in particular to 0 < ρ < 1/2.
-/

noncomputable section
open Real MendelsonPartialColoring.Links
open scoped Classical
namespace SomeBounds.Discrepancy.Mendelson

def cutoff (ρ : ℝ) (n : ℕ) :=
  Nat.findGreatest (fun s => (cap s : ℝ) ≤ (n : ℝ) ^ (ρ/2)) n

variable {ρ : ℝ} {n : ℕ}

private lemma room (s : ℕ) : s < cap s :=
  (Nat.lt_two_pow_self (n := s)).trans (Nat.lt_two_pow_self (n := 2 ^ s))

private lemma fits (h : 2 ≤ (n : ℝ) ^ (ρ/2)) :
    (cap (cutoff ρ n) : ℝ) ≤ (n : ℝ) ^ (ρ/2) := by
  exact Nat.findGreatest_spec (P := fun s => (cap s : ℝ) ≤ (n : ℝ) ^ (ρ/2)) (Nat.zero_le n) (by simpa [cap] using h :
    (cap 0 : ℝ) ≤ (n : ℝ) ^ (ρ/2))

/-- Explicit base-two window from p. 34 whenever some level fits. -/
theorem cutoff_window (hn : 1 ≤ n) (hr : ρ ≤ 2) (h : 2 ≤ (n : ℝ) ^ (ρ/2)) :
    ρ/4 * (log n / log 2) < (2 : ℝ) ^ cutoff ρ n ∧
    (2 : ℝ) ^ cutoff ρ n ≤ ρ/2 * (log n / log 2) := by
  let s := cutoff ρ n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ht : (n : ℝ) ^ (ρ/2) ≤ n :=
    (rpow_le_rpow_of_exponent_le hn' (show ρ/2 ≤ 1 by linarith)).trans_eq (rpow_one _)
  have hsn : s+1 ≤ n := (room _).trans_le (by exact_mod_cast (fits h).trans ht)
  have hx : (n : ℝ) ^ (ρ/2) < cap (s+1) :=
    lt_of_not_ge (Nat.findGreatest_is_greatest
      (P := fun j => (cap j : ℝ) ≤ (n : ℝ) ^ (ρ/2)) (show s < s+1 by omega) hsn)
  have hp : (0 : ℝ) < cap s := by exact_mod_cast (Nat.zero_lt_of_lt (room s))
  have hl := log_lt_log (rpow_pos_of_pos hn0 (ρ/2)) hx
  have hu := log_le_log hp (fits h)
  have hlog (j : ℕ) : log (cap j) = (2 : ℝ) ^ j * log 2 := GenericChaining.log_capacity j
  rw [log_rpow hn0, hlog, pow_succ] at hl
  rw [log_rpow hn0, hlog] at hu
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [← mul_div_assoc, div_lt_iff₀ h2, ← mul_div_assoc (ρ/2), le_div_iff₀ h2]
  change ρ / 4 * log n < (2 : ℝ)^s * log 2 ∧ (2 : ℝ)^s * log 2 ≤ _
  constructor <;> linarith

private lemma cutoff_size (hn : 1 ≤ n) (hr : 0 < ρ) :
    (cap (cutoff ρ n) : ℝ) ≤ 2 * (n : ℝ) ^ (ρ/2) := by
  have ht : 1 ≤ (n : ℝ) ^ (ρ/2) := one_le_rpow (by exact_mod_cast hn) (by positivity)
  by_cases h : 2 ≤ (n : ℝ) ^ (ρ/2)
  · linarith [fits h]
  have hz : cutoff ρ n = 0 := by
    apply Nat.findGreatest_eq_zero_iff.mpr
    intro i _ _ hi
    exact h ((show (2 : ℝ) ≤ cap i by exact_mod_cast cap_two i).trans hi)
  rw [hz]
  norm_num [cap]
  linarith

private lemma w_sq_le (s : ℕ) : w s ^ 2 ≤ (cap s : ℝ) := by
  rw [w_sq]
  exact_mod_cast (Nat.lt_two_pow_self (n := 2 ^ s)).le

private lemma coarse_coeff (s : ℕ) :
    16384 * (cap s : ℝ) + 96 ≤ 16480 * (cap s : ℝ) := by
  have h : (2 : ℝ) ≤ cap s := by exact_mod_cast cap_two s
  linarith

/-- The factor left over from the coarse rounds for an arbitrary subset. -/
theorem cutoff_coarse (hn : 1 ≤ n) (hr : 0 < ρ) :
    w (cutoff ρ n) * (16384 * (cap (cutoff ρ n) : ℝ) + 96) ≤
      65920 * (n : ℝ) ^ ρ := by
  let s := cutoff ρ n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : w s ≤ (cap s : ℝ) := by
    have h : (2 : ℝ) ≤ cap s := by exact_mod_cast cap_two s
    nlinarith [w_sq_le s]
  have hl : (cap s : ℝ) ≤ 2 * (n : ℝ) ^ (ρ/2) := cutoff_size hn hr
  calc
    _ ≤ (2 * (n : ℝ) ^ (ρ/2)) * (16480 * (2 * (n : ℝ) ^ (ρ/2))) :=
      mul_le_mul (hw.trans hl) ((coarse_coeff s).trans
        (mul_le_mul_of_nonneg_left hl (by norm_num))) (by positivity) (by positivity)
    _ = 65920 * (n : ℝ) ^ ρ := by
      rw [show (n : ℝ) ^ ρ = (n : ℝ) ^ (ρ/2) * (n : ℝ) ^ (ρ/2) by
        rw [← rpow_add hn0]; ring_nf]
      ring

/-- When the subset is the full sample, absorb the logarithm as well. -/
theorem cutoff_full (hn : 1 ≤ n) (hr : 0 < ρ) :
    w (cutoff ρ n) * √(1 + log (n : ℝ)) * (16384 * (cap (cutoff ρ n) : ℝ) + 96) ≤
      32960 * √(2 * (1 + 2/ρ)) * (n : ℝ) ^ ρ := by
  let s := cutoff ρ n
  let u := (n : ℝ) ^ (ρ/2)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hl : (cap s : ℝ) ≤ 2 * u := cutoff_size hn hr
  have ha : 1 + log (n : ℝ) ≤ (1 + 2/ρ) * u := by
    have h := log_le_sub_one_of_pos hu
    change log ((n : ℝ) ^ (ρ/2)) ≤ u - 1 at h
    rw [log_rpow hn0] at h
    have h1 : 1 ≤ u := one_le_rpow hn1 (by positivity)
    field_simp
    nlinarith
  have hw : w s * √(1 + log (n : ℝ)) ≤ √(2 * (1 + 2/ρ)) * u := by
    have hnlog := log_nonneg hn1
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    exact (mul_le_mul ((w_sq_le s).trans hl) ha (by positivity) (by positivity)).trans_eq (by ring)
  refine (mul_le_mul hw ((coarse_coeff s).trans
    (mul_le_mul_of_nonneg_left hl (by norm_num))) (by positivity) (by positivity)).trans_eq ?_
  have he : (n : ℝ) ^ ρ = u * u := by unfold u; rw [← rpow_add hn0]; ring_nf
  rw [he]
  ring

end SomeBounds.Discrepancy.Mendelson
