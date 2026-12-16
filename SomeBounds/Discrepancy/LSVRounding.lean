module

public import Mathlib

/-!
# Integer rounding by hereditary discrepancy

Lovász–Spencer–Vesztergombi rounding in the signed normalization of Bansal's
IPCO notes, Theorem 2.1. A coloring rounds the midpoint of two binary vectors
at cost at most half the hereditary discrepancy. Iterating this step on the
binary digits of the fractional parts gives the integer rounding theorem.
-/

@[expose] public noncomputable section

open Finset Filter Topology

namespace LSVRounding

variable {ι : Type*} {s : Finset ι} {F : Set (ι → ℝ)} {H : ℝ}

private def bit (b : Bool) : ℝ := if b then 1 else 0

private def Hereditary (s : Finset ι) (F : Set (ι → ℝ)) (H : ℝ) : Prop :=
  ∀ t ⊆ s, ∃ c : ι → Bool, ∀ f ∈ F,
    |∑ i ∈ t, (if c i then (1 : ℝ) else -1) * f i| ≤ H

/-- Only coordinates on which the vectors disagree need coloring. -/
private lemma midpoint (hered : Hereditary s F H) (u v : ι → Bool) :
    ∃ w : ι → Bool, (∀ i, u i = v i → w i = u i) ∧
      ∀ f ∈ F, |∑ i ∈ s, (2 * bit (w i) - bit (u i) - bit (v i)) * f i| ≤ H := by
  classical
  obtain ⟨c, hc⟩ := hered (s.filter fun i => u i ≠ v i) (filter_subset _ _)
  let w i := if u i = v i then u i else c i
  refine ⟨w, fun i h => by simp [w, h], fun f hf => ?_⟩
  have h := hc f hf
  rw [sum_filter] at h
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) h
  intro i _
  by_cases h : u i = v i
  · simp [w, h, two_mul]
  · have aux (a b d : Bool) (hne : a ≠ b) :
        2 * bit d - bit a - bit b = if d then 1 else -1 := by
      cases a <;> cases b <;> cases d <;> first | exact (hne rfl).elim | norm_num [bit]
    simp [w, h, aux _ _ (c i) h]

/-- After n digits, the unrounded tail costs at most 2⁻ⁿ times the row's
ℓ¹ norm. A zero fractional part stays zero at every stage. -/
private lemma digits (hered : Hereditary s F H) (n : ℕ) (r : ι → ℝ)
    (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    ∃ w : ι → Bool, (∀ i, r i = 0 → w i = false) ∧
      ∀ f ∈ F, |∑ i ∈ s, (bit (w i) - r i) * f i| ≤
        H + (1 / 2 : ℝ)^n * ∑ i ∈ s, |f i| := by
  induction n generalizing r with
  | zero =>
    refine ⟨fun _ => false, fun _ _ => rfl, fun f hf => ?_⟩
    obtain ⟨c, hc⟩ := hered ∅ (empty_subset _)
    have hH : 0 ≤ H := by simpa using hc f hf
    rw [pow_zero, one_mul]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (le_add_of_nonneg_left hH))
    intro i _
    simpa [bit, abs_mul, abs_of_nonneg (hr i).1] using
      mul_le_mul_of_nonneg_right (hr i).2.le (abs_nonneg (f i))
  | succ n ih =>
    let u i := decide (1 ≤ 2 * r i)
    let t i := 2 * r i - bit (u i)
    have ht (i) : t i ∈ Set.Ico (0 : ℝ) 1 := by
      simp only [t, bit, u, decide_eq_true_eq, Set.mem_Ico]
      split <;> constructor <;> linarith [(hr i).1, (hr i).2]
    obtain ⟨v, vz, hv⟩ := ih t ht
    obtain ⟨w, same, hw⟩ := midpoint hered u v
    refine ⟨w, fun i hi => ?_, fun f hf => ?_⟩
    · have hu : u i = false := by norm_num [u, hi]
      have h := vz i (by simp [t, hu, hi, bit])
      exact (same i (hu.trans h.symm)).trans hu
    · have eq :
          (∑ i ∈ s, (bit (w i) - r i) * f i) =
          ((∑ i ∈ s, (2 * bit (w i) - bit (u i) - bit (v i)) * f i) +
            ∑ i ∈ s, (bit (v i) - t i) * f i) / 2 := by
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun i _ => by dsimp [t]; ring
      rw [eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_succ]
      refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
        (add_le_add (hw f hf) (hv f hf))) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      exact le_of_eq (by ring)

/-- Integer rounding with the same bound as the signed colorings on all
subsets of the columns. The finite-row hypothesis matches the matrix statement. -/
theorem lsvIntegerMatrix {ι : Type*} (s : Finset ι) (F : Set (ι → ℝ)) (_finite : F.Finite)
    (H : ℝ) (hered : ∀ t ⊆ s, ∃ c : ι → Bool, ∀ f ∈ F,
      |∑ i ∈ t, (if c i then (1 : ℝ) else -1) * f i| ≤ H) (q : ι → ℝ) :
    ∃ z : ι → ℤ, (∀ i ∈ s, |(z i : ℝ) - q i| < 1) ∧
      ∀ f ∈ F, |∑ i ∈ s, ((z i : ℝ) - q i) * f i| ≤ H := by
  classical
  let r i := q i - ⌊q i⌋
  have hr (i) : r i ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _), Int.fract_lt_one (q i)⟩
  choose w wz hw using fun n => digits (s := s) (F := F) (H := H) hered n r hr
  -- Some restriction to s occurs at arbitrarily high precisions.
  have reps : ∃ᶠ n in atTop, ∃ b : ↥s → Bool, ∀ i : ↥s, w n i = b i :=
    (Eventually.of_forall fun n => ⟨fun i => w n i, fun _ => rfl⟩).frequently
  obtain ⟨b, hb⟩ := frequently_exists.mp reps
  let z i : ℤ := ⌊q i⌋ + if hi : i ∈ s then (if b ⟨i, hi⟩ then 1 else 0) else 0
  have eq (n : ℕ) (hn : ∀ i : ↥s, w n i = b i) (i : ι) (hi : i ∈ s) :
      (z i : ℝ) - q i = bit (w n i) - r i := by
    have e : w n i = b ⟨i, hi⟩ := hn ⟨i, hi⟩
    simp only [z, dite_eq_left hi, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
      bit, e, r]
    ring
  refine ⟨z, fun i hi => ?_, fun f hf => ?_⟩
  · obtain ⟨n, hn⟩ := hb.exists
    rw [eq n hn i hi, abs_lt]
    by_cases h : r i = 0
    · norm_num [wz n i h, bit, h]
    · have hp := lt_of_le_of_ne (hr i).1 (Ne.symm h)
      unfold bit
      split <;> constructor <;> linarith [(hr i).2]
  · have lim : Tendsto (fun n : ℕ => H + (1 / 2 : ℝ)^n * ∑ i ∈ s, |f i|) atTop (𝓝 H) := by
      simpa using (tendsto_const_nhds (x := H)).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
          (by norm_num)).mul_const (∑ i ∈ s, |f i|))
    refine le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds lim (hb.mono ?_)
    intro n hn
    have e := sum_congr (s₁ := s) rfl fun i hi => congrArg (· * f i) (eq n hn i hi)
    exact (le_of_eq (congrArg abs e)).trans (hw n f hf)

end LSVRounding
