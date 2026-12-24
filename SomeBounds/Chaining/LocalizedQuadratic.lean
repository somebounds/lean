import SomeBounds.Chaining.SparseBlocks
import SomeBounds.Chaining.SparseNet

/-!
# Quadratic forms on the localized ℓ₁ ball from one sparse net

Let `d ≥ 1`, `t > 0`, `k = min(d, ⌈4/t²⌉)` and `q = min(d, 2k)`. The sparse
net of `SparseNet.exists_sparse_net_pair` has at most `9^q (d choose q)` vectors
of norm at most one. If `|⟪v, M v⟫| ≤ a` on the net for a self-adjoint `M`,
then `|⟪u, M w⟫| ≤ 2a ‖u‖ ‖w‖` for any two vectors on at most `k` coordinates each.
Split `x, y ∈ S_t` into sparse blocks by `sparse_blocks_localL1Ball`, each with
total norm at most `2t`. Expanding `⟪x, M y⟫` over pairs of blocks and summing
the pair bounds, as in `SDID.sparse_sum` with `A = 2a`, gives `8 a t²`.

Everything here is deterministic.
-/

noncomputable section
open Finset Real
open scoped RealInnerProductSpace

namespace GenericChaining

/-- `SDID.sparse_sum` from the sparse-blocks argument in
the SDID appendix, restated with the same hypotheses and proof: pair bounds
`|B i j| ≤ A x_i y_j` with `∑ x_i ≤ 2t` and `∑ y_j ≤ 2u` give `|∑∑ B| ≤ 4Atu`. -/
theorem sparse_sum :
    ∀ {I J : Type} [Fintype I] [Fintype J] (B : I → J → ℝ)
      (x : I → ℝ) (y : J → ℝ) (t u A : ℝ),
    0 ≤ A → (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) →
    ∑ i, x i ≤ 2 * t → ∑ j, y j ≤ 2 * u →
    (∀ i j, |B i j| ≤ A * x i * y j) →
    |∑ i, ∑ j, B i j| ≤ 4 * A * t * u := by
  intro I J _ _ B x y t u A hA hx hy ht hu hB
  have hx0 := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hx i)
  have hy0 := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hy j)
  calc
    _ ≤ ∑ i, ∑ j, A * x i * y j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hB i j)
    _ = A * (∑ i, x i) * (∑ j, y j) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ A * (2 * t) * (2 * u) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht hA) hu hy0 (mul_nonneg hA (hx0.trans ht))
    _ = _ := by ring

/-- **One net for the localized quadratic bound.** For `d ≥ 1` and `t > 0`, with
`k = min(d, ⌈4/t²⌉)` and `q = min(d, 2k)`, a single set `N` of at most
`9^q (d choose q)` vectors of norm at most one works for every self-adjoint `M`
and `a ≥ 0` with `|⟪v, M v⟫| ≤ a` on `N`. For all `x, y ∈ S_t`,
`|⟪x, M y⟫| ≤ 8 a t²`. -/
theorem localized_quadratic {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    ∃ N : Finset (V d), (∀ v ∈ N, ‖v‖ ≤ 1) ∧
      N.card ≤ 9 ^ min d (2 * min d ⌈4 / t ^ 2⌉₊) *
        d.choose (min d (2 * min d ⌈4 / t ^ 2⌉₊)) ∧
      ∀ M : V d →L[ℝ] V d, IsSelfAdjoint M →
      ∀ a : ℝ, 0 ≤ a → (∀ v ∈ N, |⟪v, M v⟫| ≤ a) →
      ∀ x ∈ localL1Ball d t, ∀ y ∈ localL1Ball d t, |⟪x, M y⟫| ≤ 8 * a * t ^ 2 := by
  have hk : 1 ≤ min d ⌈4 / t ^ 2⌉₊ :=
    le_min hd (Nat.one_le_iff_ne_zero.mpr
      (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity))))
  obtain ⟨N, hN1, hNcard, hpair⟩ := SparseNet.exists_sparse_net_pair hk (min_le_left _ _)
  refine ⟨N, hN1, hNcard, fun M hM a ha hN x hx y hy => ?_⟩
  obtain ⟨n, u, hu, husupp, hunorm⟩ := sparse_blocks_localL1Ball ht hx
  obtain ⟨m, w, hw, hwsupp, hwnorm⟩ := sparse_blocks_localL1Ball ht hy
  -- Expand over pairs of blocks.
  have hexp : ⟪x, M y⟫ = ∑ i, ∑ j, ⟪u i, M (w j)⟫ := by
    rw [← hu, ← hw, map_sum, sum_inner]
    exact sum_congr rfl fun i _ => inner_sum _ _ _
  -- Each pair of blocks obeys the net bound.
  have hB (i : Fin n) (j : Fin m) : |⟪u i, M (w j)⟫| ≤ 2 * a * ‖u i‖ * ‖w j‖ := by
    obtain ⟨I₁, hI₁, hu0⟩ := husupp i
    obtain ⟨I₂, hI₂, hw0⟩ := hwsupp j
    exact hpair M hM a ha hN I₁ I₂ (u i) (w j) hI₁ hI₂ hu0 hw0
  rw [hexp]
  calc |∑ i, ∑ j, ⟪u i, M (w j)⟫| ≤ 4 * (2 * a) * t * t :=
        sparse_sum (fun i j => ⟪u i, M (w j)⟫) (fun i => ‖u i‖) (fun j => ‖w j‖) t t (2 * a)
          (by positivity) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hunorm hwnorm hB
    _ = 8 * a * t ^ 2 := by ring

/-- The diagonal case: `|⟪x, M x⟫| ≤ 8 a t²` on `S_t`. -/
theorem localized_quadratic_diag {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    ∃ N : Finset (V d), (∀ v ∈ N, ‖v‖ ≤ 1) ∧
      N.card ≤ 9 ^ min d (2 * min d ⌈4 / t ^ 2⌉₊) *
        d.choose (min d (2 * min d ⌈4 / t ^ 2⌉₊)) ∧
      ∀ M : V d →L[ℝ] V d, IsSelfAdjoint M →
      ∀ a : ℝ, 0 ≤ a → (∀ v ∈ N, |⟪v, M v⟫| ≤ a) →
      ∀ x ∈ localL1Ball d t, |⟪x, M x⟫| ≤ 8 * a * t ^ 2 := by
  obtain ⟨N, hN1, hNcard, h⟩ := localized_quadratic hd ht
  exact ⟨N, hN1, hNcard, fun M hM a ha hN x hx => h M hM a ha hN x hx x hx⟩

end GenericChaining
