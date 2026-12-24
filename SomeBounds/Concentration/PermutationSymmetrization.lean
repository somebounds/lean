import SomeBounds.Concentration.PermutationComparison

/-!
# Symmetrization for permutation sums

The comparison uses the same rank vector for all tests. After comparison, exchange
each pair of independent ranks according to a fixed sign vector. Averaging over
the signs removes the reflected term, including for a one-sided loss.
-/

open Finset
noncomputable section
namespace SomeBounds.PermutationSymmetrization

variable {n : ℕ} {T : Type*}

def signedRankSum (C : Fin n → Fin n → T → ℝ) (b : Fin n → Bool)
    (r : Fin n → Fin n) (t : T) : ℝ :=
  ∑ i, if b i then C i (r i) t else -C i (r i) t

private def exchange (b : Fin n → Bool) :
    ((Fin n → Fin n) × (Fin n → Fin n)) ≃ ((Fin n → Fin n) × (Fin n → Fin n)) where
  toFun x := (fun i => if b i then x.1 i else x.2 i, fun i => if b i then x.2 i else x.1 i)
  invFun x := (fun i => if b i then x.1 i else x.2 i, fun i => if b i then x.2 i else x.1 i)
  left_inv x := by ext i <;> by_cases h : b i <;> simp [h]
  right_inv x := by ext i <;> by_cases h : b i <;> simp [h]

private def reflect (Φ : (T → ℝ) → ℝ) (γ : ℝ) (x : T → ℝ) : ℝ :=
  (Φ (γ • x) + Φ (-(γ • x))) / 2

private theorem reflect_convex {Φ : (T → ℝ) → ℝ} (h : ConvexOn ℝ Set.univ Φ) (γ : ℝ) :
    ConvexOn ℝ Set.univ (reflect Φ γ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hp := h.2 (Set.mem_univ (γ • x)) (Set.mem_univ (γ • y)) ha hb hab
  have hm := h.2 (Set.mem_univ (-(γ • x))) (Set.mem_univ (-(γ • y))) ha hb hab
  unfold reflect
  rw [smul_add, smul_comm γ a, smul_comm γ b, neg_add]
  simp only [smul_neg] at hm
  simp only [smul_eq_mul] at *
  linarith

private theorem pair_bound {Φ : (T → ℝ) → ℝ} (h : ConvexOn ℝ Set.univ Φ)
    (even : ∀ x, Φ (-x) = Φ x) (x y : T → ℝ) :
    Φ (x - y) ≤ (Φ ((2:ℝ) • x) + Φ ((2:ℝ) • y)) / 2 := by
  have hm := h.2 (Set.mem_univ ((2:ℝ) • x)) (Set.mem_univ (-((2:ℝ) • y)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [even ((2:ℝ) • y), show (1/2:ℝ) • (2:ℝ) • x + (1/2:ℝ) • -((2:ℝ) • y) = x-y by
    rw [smul_neg, smul_smul, smul_smul]; norm_num [sub_eq_add_neg]] at hm
  simpa only [smul_eq_mul, add_div, one_div, inv_mul_eq_div] using hm

private theorem insert_signs (C : Fin n → Fin n → T → ℝ)
    (hz : ∀ i t, ∑ j, C i j t = 0)
    {Φ : (T → ℝ) → ℝ} (h : ConvexOn ℝ Set.univ Φ)
    (even : ∀ x, Φ (-x) = Φ x) (b : Fin n → Bool) :
    (∑ r : Fin n → Fin n, Φ (rankSum C r)) ≤
      ∑ r : Fin n → Fin n, Φ ((2:ℝ) • signedRankSum C b r) := by
  let : Nonempty (Fin n → Fin n) := ⟨id⟩
  let N : ℝ := Fintype.card (Fin n → Fin n)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have mean : ∑ r : Fin n → Fin n, rankSum C r = 0 := by
    funext t
    simp only [Finset.sum_apply, rankSum, Pi.zero_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => Coupling.iid_sum_zero (fun j => C i j t) (hz i t) i
  have ghost (x : T → ℝ) : N * Φ x ≤ ∑ s, Φ (x - rankSum C s) := by
    have hj := Coupling.jensen h (fun s => x - rankSum C s)
    rw [Finset.sum_sub_distrib, mean, sub_zero, Finset.sum_const, card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (show N ≠ 0 from hn.ne')] at hj
    exact (le_inv_mul_iff₀ hn).mp hj
  let G := fun p : (Fin n → Fin n) × (Fin n → Fin n) => Φ (rankSum C p.1 - rankSum C p.2)
  let H := fun r => Φ ((2:ℝ) • signedRankSum C b r)
  have pair (p : (Fin n → Fin n) × (Fin n → Fin n)) :
      G (exchange b p) ≤ (H p.1 + H p.2) / 2 := by
    have eq : rankSum C (exchange b p).1 - rankSum C (exchange b p).2 =
        signedRankSum C b p.1 - signedRankSum C b p.2 := by
      funext t
      simp only [Pi.sub_apply, rankSum, signedRankSum, ← sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hb : b i <;> simp [exchange, hb, sub_eq_add_neg, add_comm]
    unfold G
    rw [eq]
    exact pair_bound h even _ _
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ ∑ p, G p := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => ghost (rankSum C r)
    _ = ∑ p, G (exchange b p) := ((exchange b).sum_comp G).symm
    _ ≤ ∑ p : (Fin n → Fin n) × (Fin n → Fin n), (H p.1 + H p.2) / 2 :=
      Finset.sum_le_sum fun p _ => pair p
    _ = N * ∑ r, H r := by
      rw [← sum_div, sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum, N]
      ring


private def reverseSigns (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun b i := !(b i)
  invFun b i := !(b i)
  left_inv b := by funext; simp
  right_inv b := by funext; simp

/-- The common sign scale in the comparison for prefixes. -/
def cD : ℝ := 32 / (1 - Real.exp (-1))

theorem cD_ge : 32 ≤ cD := by
  have hh : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [cD, le_div_iff₀ (by linarith)]
  linarith [Real.exp_pos (-1)]

/-- A one-sided or two-sided convex functional of a centered rank process.
No symmetry of the functional is required. All indices see the same ranks and signs. -/
theorem permutation_signed (hn : 2 ≤ n) (C : Fin n → Fin n → T → ℝ)
    (hz : ∀ i t, ∑ j, C i j t = 0) {Φ : (T → ℝ) → ℝ} (h : ConvexOn ℝ Set.univ Φ) :
    finiteMean (fun σ : Equiv.Perm (Fin n) => Φ (rankSum C σ)) ≤
    finiteMean (fun b => finiteMean (fun r => Φ (cD • signedRankSum C b r))) := by
  let γ := cD / 2
  let Ψ := reflect Φ γ
  have hc := Coupling.comparison hn C hz h (show 12 ≤ γ by unfold γ; linarith [cD_ge])
  have he (x : T → ℝ) : Ψ (-x) = Ψ x := by simp [Ψ, reflect, add_comm]
  let R := fun b => finiteMean (fun r => Φ (cD • signedRankSum C b r))
  let a := finiteMean (fun r => Ψ (rankSum C r))
  have step (b : Fin n → Bool) : a ≤ (R b + R (reverseSigns n b)) / 2 := by
    have hb := insert_signs C hz (reflect_convex h γ) he b
    have flip (r : Fin n → Fin n) :
        signedRankSum C (reverseSigns n b) r = -signedRankSum C b r := by
      funext t
      simp only [signedRankSum, Pi.neg_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : b i <;> simp [reverseSigns, hi]
    have fac : γ * 2 = cD := by unfold γ; ring
    unfold a R finiteMean Ψ
    refine (div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    simp only [reflect, smul_smul, fac, flip, smul_neg, ← sum_div, sum_add_distrib]
    ring
  refine le_trans (show _ ≤ a from hc) ?_
  have total := Finset.sum_le_sum (s := Finset.univ) fun b _ => step b
  rw [Finset.sum_const, card_univ, nsmul_eq_mul, ← sum_div, sum_add_distrib,
    (reverseSigns n).sum_comp R] at total
  change a ≤ (∑ b, R b) / (Fintype.card (Fin n → Bool) : ℝ)
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  linarith


/-- Centered indicators of arbitrary rank sets, including prefixes. -/
def prefixArray (s : T → Finset (Fin n)) (g : Fin n → T → ℝ) (i j : Fin n) (t : T) : ℝ :=
  ((if j ∈ s t then (1:ℝ) else 0) - (s t).card / (n:ℝ)) * g i t

theorem prefixArray_centered (hn : 2 ≤ n) (s : T → Finset (Fin n)) (g : Fin n → T → ℝ)
    (i : Fin n) (t : T) : ∑ j, prefixArray s g i j t = 0 := by
  have hR : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [prefixArray, ← sum_mul, sum_sub_distrib]
  simp [nsmul_eq_mul, hR, mul_div_cancel₀]

/-- Prefix symmetrization with constant 32 / (1 − exp(−1)).
The index may include both a prefix length and a function. -/
theorem prefix_signed (hn : 2 ≤ n) (s : T → Finset (Fin n)) (g : Fin n → T → ℝ)
    {Φ : (T → ℝ) → ℝ} (h : ConvexOn ℝ Set.univ Φ) :
    finiteMean (fun σ : Equiv.Perm (Fin n) => Φ (rankSum (prefixArray s g) σ)) ≤
    finiteMean (fun b => finiteMean (fun r => Φ (cD • signedRankSum (prefixArray s g) b r))) :=
  permutation_signed hn _ (prefixArray_centered hn s g) h

end SomeBounds.PermutationSymmetrization
