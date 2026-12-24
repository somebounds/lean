import SomeBounds.Discrepancy.DonskerChains

/-!
# Signing an adaptive sequence of supports

Mendelson, *Discrepancy, chaining and subgaussian processes*, arXiv:1104.1508v1,
pp. 30–34. We use the iteration in the proof of Theorem 5.1 with the direct
restricted link bound in place of Theorem 4.2. Vectors are unnormalized.
At start s the distinguished nodes number at most M = 2^(2^s). They are
included in the level-s family, with their own labels. The increments from
that start begin at s+1. There is no second union at level s.

Use partial signs for r ≥ 2^20 M² and coins below that threshold. Cauchy
bounds both rounds. The bound on a fixed finite set of labels consumes the
adaptive estimate once, after all supports and signs have been chosen.
-/

noncomputable section

open Finset Real MendelsonPartialColoring.Links
open SomeBounds.Discrepancy.DonskerColoring
open scoped Classical

namespace SomeBounds.Discrepancy.Mendelson

variable {k : ℕ}

def rate (k r : ℕ) : ℝ := √((r : ℝ) * (1 + log ((k : ℝ) / r)))

def fee (I : Finset (Fin k)) (j : ℕ) (z : Vec k) : ℝ :=
  min (w j) (√(I.card : ℝ)) * rad I z

lemma rate_le (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    rate k r ≤ √(1 + log (k : ℝ)) * √(r : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [rate]
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold rate
  rw [sqrt_mul (Nat.cast_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by
    have := log_le_log (show 0 < (k : ℝ) / r by positivity)
      (div_le_self (Nat.cast_nonneg _) hr')
    linarith)) (sqrt_nonneg _)

private lemma capped {I J : Finset (Fin k)} (hJ : J ⊆ I)
    {j : ℕ} {z : Vec k} {e : Fin k → Bool}
    (h : |signed J e z| ≤ 16 * w j * rad I z) :
    |signed J e z| ≤ 16 * fee I j z := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt I (fun _ => (1 : ℝ)) (fun i => |z i|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at cs
  have hcs : |signed J e z| ≤ √(I.card : ℝ) * rad I z := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ cs)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hJ (fun i _ _ => abs_nonneg (z i)))
    exact sum_le_sum fun i _ => by simp [apply_ite abs]
  unfold fee
  rcases le_total (w j) (√(I.card : ℝ)) with hl | hl
  · rw [min_eq_left hl, ← mul_assoc]
    exact h
  · rw [min_eq_right hl]
    linarith only [hcs, abs_nonneg (signed J e z)]

/-- The potential pays for all the narrow bins. Its total is at most 96. -/
private def reserve (r : ℕ) : ℝ := 96 * (1 - 1 / ((r : ℝ) + 1))

private lemma reserve_nn (r : ℕ) : 0 ≤ reserve r := by
  unfold reserve
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (div_le_self (by norm_num) (by simp)))

private lemma reserve_drop {r q : ℕ} (hr : 1 ≤ r) (hq : 4 * q ≤ 3 * r) :
    exp (-√(r : ℝ)) * √(r : ℝ) + reserve q ≤ reserve r := by
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0 : ℝ) < r := by linarith
  have hq' : 4 * (q : ℝ) ≤ 3 * r := by exact_mod_cast hq
  have he : exp (-√(r : ℝ)) * √(r : ℝ) ≤ 6 / (r : ℝ) := by
    have h := pow_div_factorial_le_exp (√(r : ℝ)) (sqrt_nonneg _) 3
    rw [pow_succ, sq_sqrt hp.le] at h
    norm_num [Nat.factorial] at h
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), ← mul_div_assoc, le_div_iff₀ hp]
    linarith
  refine (add_le_add_left he _).trans ?_
  unfold reserve
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hq' hp.le,
    mul_le_mul_of_nonneg_left hq' (show (0 : ℝ) ≤ 1 by norm_num),
    mul_le_mul_of_nonneg_left h1 hp.le]

private lemma join_signs (I R : Finset (Fin k)) (h : R ⊆ I) (e g : Fin k → Bool) :
    ∃ c : Fin k → Bool, ∀ z : Vec k,
      signed I c z = signed (I \ R) e z + signed R g z := by
  let c i := if i ∈ R then g i else e i
  refine ⟨c, fun z => ?_⟩
  unfold signed
  rw [← sum_sdiff h (f := fun i => (if c i then (1:ℝ) else -1) * z i)]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [c, (mem_sdiff.mp hi).2]
  · exact sum_congr rfl fun i hi => by simp [c, hi]

private lemma rounds (s : ℕ) (T : Finset (Vec k)) (S : ℕ → Finset (Vec k))
    (hT : T.card ≤ cap s) (hsub : T ⊆ S s) (hS : ∀ j, (S j).card ≤ cap (j+1))
    {C : ℝ} (hC : 0 ≤ C) (hroot : ∀ J : Finset (Fin k), 1 ≤ J.card →
      ∀ z ∈ T, fee J s z ≤ C * √(J.card : ℝ))
    (I : Finset (Fin k)) (hi : 1 ≤ I.card) :
    ∃ (n : ℕ) (U : ℕ → Finset (Fin k)) (e : Fin k → Bool),
      1 ≤ n ∧ U 0 = I ∧ (∀ i < n, 1 ≤ (U i).card) ∧
      (∀ i, i+1 < n → 4 * (U (i+1)).card ≤ 3 * (U i).card) ∧
      (∀ z ∈ T, |signed I e z| ≤ C * (16384 * (cap s : ℝ) + reserve I.card)) ∧
      ∀ j, ∀ z ∈ S j, |signed I e z| ≤ 16 * ∑ i ∈ range n, fee (U i) j z := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases big : 1048576 * (cap s : ℝ)^2 ≤ I.card
    · have hk : 384 ≤ I.card := by
        have hm : (2 : ℝ) ≤ cap s := by exact_mod_cast cap_two s
        have hr : (384 : ℝ) ≤ I.card := by nlinarith
        exact_mod_cast hr
      have hsmall : 1048576 * (T.card : ℝ)^2 ≤ I.card := by
        refine le_trans ?_ big
        gcongr
      obtain ⟨R, hr, hlo, hhi, e, hco, hf⟩ := partial_links I T S hk hsmall hS
      obtain ⟨n, U, g, hn, hU, hp, hd, ht, hu⟩ :=
        ih R ⟨hr, fun h => by have := card_le_card h; omega⟩ (by omega)
      obtain ⟨c, hc⟩ := join_signs I R hr e g
      refine ⟨n+1, (fun i => Nat.casesOn i I U), c, by omega, rfl, ?_, ?_, ?_, ?_⟩
      · rintro (_ | i) hi'
        · exact hi
        · exact hp i (by omega)
      · rintro (_ | i) hi'
        · change 4 * (U 0).card ≤ 3 * I.card
          rwa [hU]
        · exact hd i (by omega)
      · intro z hz
        have hm : 1 ≤ min (w s) (√(I.card : ℝ)) :=
          le_min (w_ge s) (one_le_sqrt.mpr (by exact_mod_cast hi))
        have hb := (le_mul_of_one_le_left (rad_nn I z) hm).trans (hroot I hi z hz)
        rw [hc]
        refine (abs_add_le _ _).trans ((add_le_add ((hco z hz).trans
          (mul_le_mul_of_nonneg_left hb (exp_pos _).le)) (ht z hz)).trans ?_)
        linarith only [mul_le_mul_of_nonneg_left (reserve_drop hi hhi) hC]
      · intro j z hz
        rw [hc, sum_range_succ']
        refine (abs_add_le _ _).trans ((add_le_add
          (capped sdiff_subset (hf j z hz)) (hu j z hz)).trans ?_)
        change 16 * fee I j z + 16 * (∑ i ∈ range n, fee (U i) j z) ≤
          16 * ((∑ i ∈ range n, fee (U i) j z) + fee I j z)
        exact le_of_eq (by ring)
    · obtain ⟨e, he⟩ := coin_links I S hS
      refine ⟨1, fun _ => I, e, le_rfl, rfl, fun _ _ => hi, fun i h => by omega, ?_, ?_⟩
      · intro z hz
        have hl : √(I.card : ℝ) ≤ 1024 * (cap s : ℝ) := by
          rw [sqrt_le_iff]
          exact ⟨by positivity, by nlinarith [lt_of_not_ge big]⟩
        refine (capped Subset.rfl (he s z (hsub hz))).trans ?_
        linarith only [mul_le_mul_of_nonneg_left hl hC, hroot I hi z hz,
          mul_nonneg hC (reserve_nn I.card)]
      · intro j z hz
        simpa using capped (I := I) (J := I) Subset.rfl (he j z hz)


variable {H : ℕ → Type*}

/-- The consequence of the adaptive event used for chaining. A path uses
the same finite set of labels in every round. -/
def Adaptive (v : ∀ j, H j → Vec k) (L : ∀ j, H j → ℝ) (D : ℝ) : Prop :=
  ∀ (n : ℕ) (U : ℕ → Finset (Fin k)) (A : Finset (Σ j, H j)) (B : ℝ),
    (∀ i < n, 1 ≤ (U i).card) →
    (∀ i, i+1 < n → 4 * (U (i+1)).card ≤ 3 * (U i).card) →
    0 ≤ B → (∑ p ∈ A, w p.1 * L p.1 p.2) ≤ B →
    ∑ i ∈ range n, ∑ p ∈ A, fee (U i) p.1 (v p.1 p.2) ≤ D * B * rate k (U 0).card

def coarse (k s : ℕ) (D R : ℝ) : ℝ :=
  D * (w s * R) * √(1 + log (k : ℝ)) * (16384 * (cap s : ℝ) + 96)

/-- The same signs work for every root and every finite set of labelled
increments. In particular the signs do not depend on a chain truncation. -/
theorem assemble [∀ j, Fintype (H j)] {v : ∀ j, H j → Vec k} {L : ∀ j, H j → ℝ}
    {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hH : ∀ j, Fintype.card (H j) ≤ cap (j+1)) (ha : Adaptive v L D)
    (s : ℕ) (T : Finset (H s)) (hT : T.card ≤ cap s) (hL : ∀ z ∈ T, L s z ≤ R)
    (I : Finset (Fin k)) (hi : 1 ≤ I.card) :
    ∃ e : Fin k → Bool,
      (∀ z ∈ T, |signed I e (v s z)| ≤ coarse k s D R) ∧
      ∀ (A : Finset (Σ j, H j)) (B : ℝ), 0 ≤ B →
        (∑ p ∈ A, w p.1 * L p.1 p.2) ≤ B →
        ∑ p ∈ A, |signed I e (v p.1 p.2)| ≤ 16 * (D * B * rate k I.card) := by
  let S (j : ℕ) := univ.image (v j)
  let C := D * (w s * R) * √(1 + log (k : ℝ))
  have hs := (w_pos s).le
  have hC : 0 ≤ C := by unfold C; positivity
  have hS (j : ℕ) : (S j).card ≤ cap (j+1) :=
    card_image_le.trans ((card_univ.trans_le (hH j)))
  have hroot (J : Finset (Fin k)) (hj : 1 ≤ J.card) (z : Vec k) (hz : z ∈ T.image (v s)) :
      fee J s z ≤ C * √(J.card : ℝ) := by
    obtain ⟨a, hat, rfl⟩ := mem_image.mp hz
    have hb := ha 1 (fun _ => J) {⟨s,a⟩} (w s * R) (fun _ _ => hj)
      (fun _ h => by omega) (mul_nonneg hs hR)
      (by simpa only [sum_singleton] using mul_le_mul_of_nonneg_left (hL a hat) hs)
    simp only [sum_range_one, sum_singleton] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left (rate_le k hj)
      (by positivity : 0 ≤ D * (w s * R))).trans_eq (by unfold C; ring))
  obtain ⟨n, U, e, -, hU, hp, hd, ht, hu⟩ := rounds s (T.image (v s)) S
    (card_image_le.trans hT) (image_subset_image (subset_univ _)) hS hC hroot I hi
  refine ⟨e, ?_, ?_⟩
  · intro a hat
    refine (ht _ (mem_image_of_mem _ hat)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact add_le_add_right (by unfold reserve; linarith [show 0 ≤ 1 / ((I.card : ℝ) + 1) by positivity]) _
  · intro A B hB hb
    have h := ha n U A B hp hd hB hb
    rw [hU] at h
    refine le_trans (sum_le_sum fun p (_ : p ∈ A) =>
      hu p.1 _ (mem_image_of_mem _ (mem_univ p.2))) ?_
    rw [← mul_sum, sum_comm]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

end SomeBounds.Discrepancy.Mendelson
