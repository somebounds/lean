import SomeBounds.Concentration.PermutationSymmetrization

/-!
# Permutation averages compared with independent sampling

For a convex loss minimized at zero, a reflected independent sum controls
the permutation sum, without any centering hypothesis on its rows. This
allows the row functions to include the full population centering before
conditioning on covariates. Jensen's inequality removes the conditional
mean using the same joint rank vector for every test.
-/

open Finset
noncomputable section
namespace SomeBounds.PermutationSymmetrization

variable {n : ℕ} {T : Type*}

private lemma midpoint {Φ : (T → ℝ) → ℝ} (h : ConvexOn ℝ Set.univ Φ) (x y : T → ℝ) :
    Φ (x + y) ≤ (Φ ((2:ℝ) • x) + Φ ((2:ℝ) • y)) / 2 := by
  have hm := h.2 (Set.mem_univ ((2:ℝ) • x)) (Set.mem_univ ((2:ℝ) • y))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [smul_smul, smul_smul] at hm
  norm_num [smul_eq_mul, add_div, one_div, inv_mul_eq_div] at hm ⊢
  linarith

private lemma dilate {Φ : (T → ℝ) → ℝ} (h : ConvexOn ℝ Set.univ Φ)
    (h0 : ∀ x, Φ 0 ≤ Φ x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (x : T → ℝ) :
    Φ (a • x) ≤ Φ (b • x) := by
  have hr := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  have l := h.2 (Set.mem_univ (b • x)) (Set.mem_univ 0)
    (div_nonneg ha hb.le) hr (by ring)
  rw [smul_smul, div_mul_cancel₀ _ hb.ne', smul_zero, add_zero, smul_eq_mul, smul_eq_mul] at l
  nlinarith [mul_le_mul_of_nonneg_left (h0 (b • x)) hr]

/-- Centering by an arbitrary vector is allowed inside the row functions. -/
theorem compare_uncentered (hn : 2 ≤ n) (A : Fin n → Fin n → T → ℝ)
    {Φ : (T → ℝ) → ℝ} (h : ConvexOn ℝ Set.univ Φ) (h0 : ∀ x, Φ 0 ≤ Φ x) :
    finiteMean (fun σ : Equiv.Perm (Fin n) => Φ (rankSum A σ)) ≤
      finiteMean (fun r : Fin n → Fin n =>
        (Φ ((2 * cD) • rankSum A r) + Φ (-((2 * cD) • rankSum A r))) / 2) := by
  let R := Fin n → Fin n
  let : Nonempty (Fin n → Fin n) := ⟨id⟩
  let M (t : T) := ∑ i, (∑ j, A i j t) / n
  let C (i j : Fin n) (t : T) := A i j t - (∑ k, A i k t) / n
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hz (i : Fin n) (t : T) : ∑ j, C i j t = 0 := by
    simp [C, sum_sub_distrib, nsmul_eq_mul, mul_div_cancel₀ _ hn']
  let X := rankSum A
  have e (r : R) : (fun t => ∑ i, C i (r i) t) = X r - M := by
    ext t; simp only [C, sum_sub_distrib, Pi.sub_apply, X, rankSum, M]
  let N : ℝ := Fintype.card R
  have hnN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hM : N⁻¹ • ∑ r, X r = M := by
    have z : ∑ r, (X r - M) = 0 := by
      simp_rw [← e]
      funext t
      simp only [Finset.sum_apply, Pi.zero_apply]
      rw [sum_comm]
      exact sum_eq_zero fun i _ => Coupling.iid_sum_zero _ (hz i t) i
    rw [sum_sub_distrib, sum_const, card_univ, sub_eq_zero] at z
    rw [z, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hnN.ne']
  let Ψ := fun x => Φ (x + M)
  have hΨ : ConvexOn ℝ Set.univ Ψ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have r := h.2 (Set.mem_univ (x + M)) (Set.mem_univ (y + M)) ha hb hab
    unfold Ψ
    convert r using 2
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  have key := Coupling.comparison hn C hz hΨ (γ := 12) (by norm_num)
  simp only [Ψ, e, sub_add_cancel] at key
  refine key.trans ?_
  let F (x : T → ℝ) := Φ ((2 * cD) • x)
  let G (x : T → ℝ) := Φ (-((2 * cD) • x))
  have d : 32 ≤ cD := cD_ge
  have up (x : T → ℝ) :
      Φ ((12:ℝ) • (x - M) + M) ≤ (F x + G M) / 2 := by
    rw [show (12:ℝ) • (x - M) + M = (12:ℝ) • x + (11:ℝ) • (-M) by module]
    refine (midpoint h _ _).trans (div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num))
    · rw [smul_smul]; exact dilate h h0 (by norm_num) (by linarith) (by linarith) _
    · rw [smul_smul]; unfold G; rw [← smul_neg]
      exact dilate h h0 (by norm_num) (by linarith) (by linarith) _
  have dn (x : T → ℝ) :
      Φ (-((12:ℝ) • (x - M)) + M) ≤ (G x + F M) / 2 := by
    rw [show -((12:ℝ) • (x - M)) + M = (12:ℝ) • (-x) + (13:ℝ) • M by module]
    refine (midpoint h _ _).trans (div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num))
    · rw [smul_smul]; unfold G; rw [← smul_neg]
      exact dilate h h0 (by norm_num) (by linarith) (by linarith) _
    · rw [smul_smul]; exact dilate h h0 (by norm_num) (by linarith) (by linarith) _
  have jm (a : ℝ) : N * Φ (a • M) ≤ ∑ r, Φ (a • X r) := by
    have j := Coupling.jensen h fun r => a • X r
    rw [← smul_sum, smul_comm, hM] at j
    exact (le_inv_mul_iff₀ hnN).mp j
  have jf : N * F M ≤ ∑ r, F (X r) := jm _
  have jg : N * G M ≤ ∑ r, G (X r) := by simpa only [G, neg_smul] using jm (-(2*cD))
  have s := sum_le_sum (s := univ) fun r _ => add_le_add (up (X r)) (dn (X r))
  simp only [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at s
  unfold finiteMean
  simp only [← sum_div, sum_add_distrib]
  apply div_le_div_of_nonneg_right _ hnN.le
  apply div_le_div_of_nonneg_right _ (by norm_num)
  change _ ≤ (∑ r, F (X r)) + ∑ r, G (X r)
  unfold N R at jf jg
  linarith

end SomeBounds.PermutationSymmetrization
