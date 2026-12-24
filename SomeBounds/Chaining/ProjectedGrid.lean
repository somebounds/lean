import Mathlib

/-!
# Simultaneous tail bounds on a finite grid of radii

Suppose that for each radius `t` in a nonempty finite grid `G` and every
`z ≥ 0` an event `E t z` has probability at most `2 exp(-z²)`. Taking
`z² = a log(2d) + log(2|G|)` makes the union over the grid fail with
probability at most `exp(-a log(2d)) = (2d)^(-a)`. No independence across
radii and no measurable selection are needed, because the grid is finite.

If `|G| ≤ (2d)^b` then `z ≤ √((a+b+1) log(2d))`, and `z t ≤ 2z` on
`[0, 2]`. A fixed-radius threshold `θ t + κ z t` therefore holds for every
radius in the grid at the common level `θ t + 2κ√((a+b+1) log(2d))`.

This is the union over radii in the last sentence of the proof of the
sparse-blocks lemma in the SDID appendix for the
simultaneous bound.
-/

noncomputable section
open MeasureTheory Finset Real

namespace GenericChaining

/-- The tail level `√(a log(2d) + log(2N))` for a grid of `N` radii. -/
def gridLevel (a : ℝ) (d N : ℕ) : ℝ := √(a * log (2 * d) + log (2 * N))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem log_two_d_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ log (2 * (d : ℝ)) := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact log_nonneg (by linarith)

theorem gridLevel_nonneg (a : ℝ) (d N : ℕ) : 0 ≤ gridLevel a d N := sqrt_nonneg _

theorem gridLevel_sq {a : ℝ} (ha : 0 ≤ a) {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    gridLevel a d N ^ 2 = a * log (2 * d) + log (2 * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact sq_sqrt (add_nonneg (mul_nonneg ha (log_two_d_nonneg hd)) (log_nonneg (by linarith)))

/-- **Union over a finite grid.** If every event in the family has
probability at most `2 exp(-z²)` at every level `z ≥ 0`, the union over a
nonempty grid at level `gridLevel a d |G|` has probability at most
`exp(-a log(2d))`. -/
theorem grid_union_tail {ι : Type*} (G : Finset ι) (hG : G.Nonempty) (E : ι → ℝ → Set Ω)
    (hE : ∀ t ∈ G, ∀ z : ℝ, 0 ≤ z → P.real (E t z) ≤ 2 * exp (-z ^ 2))
    {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a) :
    P.real (⋃ t ∈ G, E t (gridLevel a d G.card)) ≤ exp (-(a * log (2 * d))) := by
  set z := gridLevel a d G.card
  have hN : (1 : ℝ) ≤ G.card := by exact_mod_cast hG.card_pos
  have hz2 : z ^ 2 = a * log (2 * d) + log (2 * G.card) := gridLevel_sq ha hd hG.card_pos
  have h2N : (0 : ℝ) < 2 * G.card := by linarith
  calc P.real (⋃ t ∈ G, E t z)
      ≤ ∑ t ∈ G, P.real (E t z) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ G, 2 * exp (-z ^ 2) := sum_le_sum fun t ht ↦ hE t ht z (gridLevel_nonneg _ _ _)
    _ = G.card * (2 * exp (-z ^ 2)) := by rw [sum_const, nsmul_eq_mul]
    _ = exp (-(a * log (2 * d))) := by
        have key (Y : ℝ) : (G.card : ℝ) * (2 * (Y * (2 * (G.card : ℝ))⁻¹)) = Y := by
          rw [show (G.card : ℝ) * (2 * (Y * (2 * (G.card : ℝ))⁻¹)) =
              Y * ((2 * (G.card : ℝ)) * (2 * (G.card : ℝ))⁻¹) by ring,
            mul_inv_cancel₀ h2N.ne', mul_one]
        rw [hz2, neg_add, exp_add, exp_neg (log _), exp_log h2N]
        exact key _

/-- A grid of at most `(2d)^b` radii keeps the level below
`√((a+b+1) log(2d))`. -/
theorem gridLevel_le (a : ℝ) {b : ℝ} {d N : ℕ} (hd : 1 ≤ d)
    (hN : 1 ≤ N) (hcard : (N : ℝ) ≤ (2 * d : ℝ) ^ b) :
    gridLevel a d N ≤ √((a + b + 1) * log (2 * d)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL := log_two_d_nonneg hd
  have hlogN : log N ≤ b * log (2 * d) := by
    rw [← Real.log_rpow (x := 2 * (d : ℝ)) (by linarith) b]
    exact log_le_log (by linarith) hcard
  have hlog2 : log 2 ≤ log (2 * (d : ℝ)) := log_le_log (by norm_num) (by linarith)
  have hsplit : log (2 * (N : ℝ)) = log 2 + log N :=
    log_mul (by norm_num) (by positivity)
  refine sqrt_le_sqrt ?_
  rw [hsplit]
  nlinarith

/-- On radii in `[0, 2]` the level costs at most `2√((a+b+1) log(2d))`. -/
theorem gridLevel_mul_le (a : ℝ) {b : ℝ} {d N : ℕ} (hd : 1 ≤ d)
    (hN : 1 ≤ N) (hcard : (N : ℝ) ≤ (2 * d : ℝ) ^ b) {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    gridLevel a d N * t ≤ 2 * √((a + b + 1) * log (2 * d)) := by
  have h := mul_le_mul (gridLevel_le a hd hN hcard) ht2 ht0 (sqrt_nonneg _)
  linarith

/-- **Simultaneous thresholds on a grid of radii.** Suppose that for each
radius `t` in the grid and every `z ≥ 0`, the quantity `X t` exceeds
`θ t + κ z t` with probability at most `2 exp(-z²)`. If the grid lies in
`[0, 2]` and has at most `(2d)^b` points, then except with probability
`exp(-a log(2d))`, every `t` in the grid satisfies
`X t ≤ θ t + 2κ √((a+b+1) log(2d))`. -/
theorem grid_simultaneous [IsFiniteMeasure P] (G : Finset ℝ) (hG : G.Nonempty)
    (hG2 : ∀ t ∈ G, 0 ≤ t ∧ t ≤ 2) {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a)
    (hcard : (G.card : ℝ) ≤ (2 * d : ℝ) ^ b)
    (X : ℝ → Ω → ℝ) (θ : ℝ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hX : ∀ t ∈ G, ∀ z : ℝ, 0 ≤ z →
      P.real {ω | θ t + κ * z * t < X t ω} ≤ 2 * exp (-z ^ 2)) :
    P.real {ω | ∃ t ∈ G, θ t + 2 * κ * √((a + b + 1) * log (2 * d)) < X t ω} ≤
      exp (-(a * log (2 * d))) := by
  set z := gridLevel a d G.card
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (grid_union_tail G hG (fun t z ↦ {ω | θ t + κ * z * t < X t ω}) hX hd ha)
  rintro ω ⟨t, ht, hlt⟩
  refine Set.mem_iUnion₂.mpr ⟨t, ht, ?_⟩
  have hzt := gridLevel_mul_le a hd hG.card_pos hcard (hG2 t ht).1 (hG2 t ht).2
  change θ t + κ * z * t < X t ω
  have hκz : κ * (z * t) ≤ κ * (2 * √((a + b + 1) * log (2 * d))) :=
    mul_le_mul_of_nonneg_left hzt hκ
  nlinarith

/-- **Simultaneous thresholds for monotone events.** The same grid step
for events `A t s` that shrink as the threshold `s` grows, such as
`{ω | ∃ x ∈ S_t, s < F x ω}`. No measurability of a supremum is needed. -/
theorem grid_simultaneous_events [IsFiniteMeasure P] (G : Finset ℝ) (hG : G.Nonempty)
    (hG2 : ∀ t ∈ G, 0 ≤ t ∧ t ≤ 2) {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a)
    (hcard : (G.card : ℝ) ≤ (2 * d : ℝ) ^ b)
    (A : ℝ → ℝ → Set Ω) (hA : ∀ t ∈ G, ∀ s s' : ℝ, s ≤ s' → A t s' ⊆ A t s)
    (θ : ℝ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hX : ∀ t ∈ G, ∀ z : ℝ, 0 ≤ z → P.real (A t (θ t + κ * z * t)) ≤ 2 * exp (-z ^ 2)) :
    P.real (⋃ t ∈ G, A t (θ t + 2 * κ * √((a + b + 1) * log (2 * d)))) ≤
      exp (-(a * log (2 * d))) := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (grid_union_tail G hG (fun t z ↦ A t (θ t + κ * z * t)) hX hd ha)
  refine Set.iUnion₂_mono fun t ht ↦ hA t ht _ _ ?_
  have hzt := gridLevel_mul_le a hd hG.card_pos hcard (hG2 t ht).1 (hG2 t ht).2
  have hκz := mul_le_mul_of_nonneg_left hzt hκ
  nlinarith

/-- **The common threshold, with its constant.** Let the fixed-radius
threshold be `K (A t √r + B √log(2d))` with slope `K C_z` in the level.
Then the grid threshold is at most `K C (t √r + √log(2d))` with
`C = max A (B + 2 C_z √(a+b+1))`. For `K = 1/√m` this is proportional to
`(t √r + √log(2d))/√m`. -/
theorem grid_threshold_le {K A B Cz a b t r L : ℝ} (hK : 0 ≤ K) (hab : 0 ≤ a + b + 1)
    (ht : 0 ≤ t) :
    K * (A * t * √r + B * √L) + 2 * (K * Cz) * √((a + b + 1) * L) ≤
      K * max A (B + 2 * Cz * √(a + b + 1)) * (t * √r + √L) := by
  rw [Real.sqrt_mul hab L]
  have h1 : A * (t * √r) ≤ max A (B + 2 * Cz * √(a + b + 1)) * (t * √r) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h2 : (B + 2 * Cz * √(a + b + 1)) * √L ≤ max A (B + 2 * Cz * √(a + b + 1)) * √L :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK
  nlinarith [h3]

end GenericChaining
