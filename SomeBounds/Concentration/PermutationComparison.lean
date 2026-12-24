import Mathlib

/-!
# Comparison for a random permutation

The finite coupling proves the fixed-array specialization
of Dümbgen (1998), Theorem 2. The ranks in the reference sample are independent
uniform draws with replacement.
-/

open Finset
namespace SomeBounds.PermutationSymmetrization


noncomputable def finiteMean {α : Type*} [Fintype α] (f : α → ℝ) :=
  (∑ i, f i) / Fintype.card α

private theorem permutationRowSum {n : ℕ} (hn : 0 < n) (i : Fin n) (f : Fin n → ℝ)
    (zero : ∑ j, f j = 0) : ∑ σ : Equiv.Perm (Fin n), f (σ i) = 0 := by
  classical
  have same (j : Fin n) : (∑ σ : Equiv.Perm (Fin n), f (σ j)) = ∑ σ : Equiv.Perm (Fin n), f (σ i) := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
      (Group.mulRight_bijective (Equiv.swap i j)).sum_comp (fun σ : Equiv.Perm (Fin n) => f (σ i))
  have total : (n : ℝ)*(∑ σ : Equiv.Perm (Fin n), f (σ i)) = 0 := calc
    _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), f (σ j) := by simp [same, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, f (σ j) := Finset.sum_comm
    _ = 0 := by simp only [Equiv.sum_comp, zero, Finset.sum_const_zero]
  exact (mul_eq_zero.mp total).resolve_left (by exact_mod_cast hn.ne')

noncomputable def comparisonScale (n : ℕ) : ℝ :=
  2*(2*((n : ℝ)/(n/2 : ℕ) + 1)) / (1 - (1-1/(n : ℝ))^n)

def rankSum {n : ℕ} {T : Type*} (A : Fin n → Fin n → T → ℝ) (r : Fin n → Fin n) (t : T) :=
  ∑ i, A i (r i) t

noncomputable def centeredRankSum {n : ℕ} {T : Type*}
    (A : Fin n → Fin n → T → ℝ) (r : Fin n → Fin n) (t : T) :=
  rankSum A r t - finiteMean (fun σ : Equiv.Perm (Fin n) => rankSum A σ t)

noncomputable def supTest {T : Type*} (ψ : ℝ → ℝ) (v : T → ℝ) := ⨆ t, ψ (v t)

/-- The deterministic-array, common-convex-test specialization of Dümbgen (1998),
    Theorem 2. Uniform permutations and independent uniform ranks are written as
    finite averages. The coupling below proves it for finite test families. -/
def DuembgenTheorem2 (n : ℕ) (T : Type*) : Prop :=
  ∀ (A : Fin n → Fin n → T → ℝ), (∀ i j, ∃ C, ∀ t, |A i j t| ≤ C) →
    ∀ (ψ : ℝ → ℝ), ConvexOn ℝ Set.univ ψ →
      finiteMean (fun σ : Equiv.Perm (Fin n) => supTest ψ (centeredRankSum A σ)) ≤
      finiteMean (fun r : Fin n → Fin n =>
        (supTest ψ (fun t => comparisonScale n * centeredRankSum A r t) +
         supTest ψ (fun t => -(comparisonScale n * centeredRankSum A r t)))/2)

namespace Coupling

variable {n : ℕ}

theorem perm_apply_sum (hn : 0 < n) (i : Fin n) (f : Fin n → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), f (σ i) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / n * ∑ j, f j := by
  have same (j : Fin n) :
      (∑ σ : Equiv.Perm (Fin n), f (σ j)) = ∑ σ : Equiv.Perm (Fin n), f (σ i) := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
      (Group.mulRight_bijective (Equiv.swap i j)).sum_comp
        (fun σ : Equiv.Perm (Fin n) => f (σ i))
  have total : (n : ℝ) * (∑ σ : Equiv.Perm (Fin n), f (σ i)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ j, f j := calc
    _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), f (σ j) := by simp [same]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, f (σ j) := Finset.sum_comm
    _ = _ := by simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  linarith

/-- Off the diagonal, zero row sums determine the average from the diagonal one. -/
theorem perm_pair_sum (hn : 2 ≤ n) (B : Fin n → Fin n → ℝ) (zero : ∀ i, ∑ j, B i j = 0)
    (m k : Fin n) (hk : k ≠ m) :
    ∑ π : Equiv.Perm (Fin n), B (π m) (π k) =
      -(∑ π : Equiv.Perm (Fin n), B (π m) (π m)) / ((n : ℝ) - 1) := by
  have same (j : Fin n) (hj : j ≠ m) : (∑ π : Equiv.Perm (Fin n), B (π m) (π j)) =
      ∑ π : Equiv.Perm (Fin n), B (π m) (π k) := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hk.symm hj.symm] using
      (Group.mulRight_bijective (Equiv.swap k j)).sum_comp
        (fun π : Equiv.Perm (Fin n) => B (π m) (π k))
  have total : ∑ j, ∑ π : Equiv.Perm (Fin n), B (π m) (π j) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun π _ => (Equiv.sum_comp π (B (π m))).trans (zero _)
  rw [← Finset.add_sum_erase _ _ (mem_univ m),
    Finset.sum_congr rfl (fun j hj => same j (Finset.ne_of_mem_erase hj)), Finset.sum_const,
    Finset.card_erase_of_mem (mem_univ m), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega)] at total
  have : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [eq_div_iff this]
  push_cast at total
  linarith

/-- A permutation agreeing with `v` at one preimage of each value. -/
theorem exists_compatible (v : Fin n → Fin n) : ∃ χ : Equiv.Perm (Fin n),
    (univ.image v).card ≤ (univ.filter fun i => χ i = v i).card := by
  classical
  obtain ⟨s, -, inj, hs⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := v)
    Set.univ (univ.image v) (by intro y hy; simpa using hy)
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin n) (β := Fin n)
    (t := univ) (by simp) (s := s) (f := v) (subset_univ _) inj
  refine ⟨e.trans (Equiv.subtypeUnivEquiv (by simp)), ?_⟩
  rw [← hs, Finset.card_image_of_injOn inj]
  refine Finset.card_le_card fun i hi => ?_
  simpa using he i hi

noncomputable def chi (v : Fin n → Fin n) : Equiv.Perm (Fin n) := (exists_compatible v).choose

noncomputable def rep (v : Fin n → Fin n) (i : Fin n) : Fin n := (chi v).symm (v i)

theorem image_card_sum (hn : 0 < n) :
    ∑ v : Fin n → Fin n, ((univ.image v).card : ℝ) =
      n * (n : ℝ) ^ n * (1 - (1 - 1 / (n : ℝ)) ^ n) := by
  classical
  have avoid (j : Fin n) : ((univ.filter fun v : Fin n → Fin n => j ∉ univ.image v).card : ℝ) =
      ((n : ℝ) - 1) ^ n := by
    have : (univ.filter fun v : Fin n → Fin n => j ∉ univ.image v) =
        Fintype.piFinset fun _ => univ.erase j := by
      ext v; simp [Fintype.mem_piFinset]
    rw [this, Fintype.card_piFinset]
    simp [Nat.cast_sub (show 1 ≤ n from hn)]
  have point (v : Fin n → Fin n) : ((univ.image v).card : ℝ) =
      ∑ j : Fin n, (1 - if j ∉ univ.image v then (1 : ℝ) else 0) := by
    have h : ∀ j : Fin n, (1 - if j ∉ univ.image v then (1 : ℝ) else 0) =
        if j ∈ univ.image v then 1 else 0 := by intro j; by_cases h : j ∈ univ.image v <;> simp [h]
    simp only [h, Finset.sum_boole, Finset.filter_univ_mem]
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have pow : (n : ℝ) ^ n * (1 - 1 / (n : ℝ)) ^ n = ((n : ℝ) - 1) ^ n := by
    rw [← mul_pow]; congr 1; field_simp
  calc _ = ∑ j : Fin n, ((n : ℝ) ^ n - ((n : ℝ) - 1) ^ n) := by
        simp only [point]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_sub_distrib, Finset.sum_boole, avoid]
        simp
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← pow]
        ring

theorem hit_ge (hn : 2 ≤ n) : (3 / 5 : ℝ) ≤ 1 - (1 - 1 / (n : ℝ)) ^ n := by
  have h1 := Real.one_sub_div_pow_le_exp_neg (n := n) (t := 1) (by exact_mod_cast (by omega : 1 ≤ n))
  have h2 : Real.exp (-1) < 2 / 5 := by
    have := Real.exp_neg_one_lt_d9
    linarith
  linarith

theorem scale_ge (hn : 2 ≤ n) : 12 ≤ comparisonScale n := by
  have hp := hit_ge hn
  have hp1 : 1 - (1 - 1 / (n : ℝ)) ^ n ≤ 1 := by
    have : 0 ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact_mod_cast (by omega : 1 ≤ n)
    linarith [pow_nonneg this n]
  have hk : (2 : ℝ) ≤ (n : ℝ) / (n / 2 : ℕ) := by
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < n / 2))]
    exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  unfold comparisonScale
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Total number of fixed points of the representative maps. -/
noncomputable def fixTotal (n : ℕ) : ℝ :=
  ∑ v : Fin n → Fin n, ∑ m, if rep v m = m then (1 : ℝ) else 0

/-- Shrinkage of a permutation sum under the coupling. -/
noncomputable def shrink (n : ℕ) : ℝ := (fixTotal n / (n : ℝ) ^ n - 1) / ((n : ℝ) - 1)

theorem shrink_ge (hn : 2 ≤ n) : 1 / 6 ≤ shrink n := by
  classical
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have h : n * (n : ℝ) ^ n * (3 / 5) ≤ fixTotal n := calc
    _ ≤ n * (n : ℝ) ^ n * (1 - (1 - 1 / (n : ℝ)) ^ n) := by gcongr; exact hit_ge hn
    _ = _ := (image_card_sum (by omega)).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [Finset.sum_boole]
      have := (exists_compatible v).choose_spec
      have e : (univ.filter fun i => rep v i = i) =
          univ.filter fun i => (exists_compatible v).choose i = v i := by
        ext i
        simp only [rep, mem_filter, mem_univ, true_and, Equiv.symm_apply_eq]
        exact eq_comm
      rw [e]
      exact_mod_cast this
  have h' : (n : ℝ) * (3 / 5) ≤ fixTotal n / (n : ℝ) ^ n := by
    rw [le_div_iff₀ hpow]; linarith
  rw [shrink, le_div_iff₀ (by linarith)]
  linarith

/-- The coupled function `σ ∘ π ∘ rep v ∘ π⁻¹`. -/
noncomputable def couple (σ : Equiv.Perm (Fin n)) (v : Fin n → Fin n) (π : Equiv.Perm (Fin n)) :
    Fin n → Fin n := fun i => σ (π (rep v (π.symm i)))

theorem couple_mean (hn : 2 ≤ n) (C : Fin n → Fin n → ℝ) (zero : ∀ i, ∑ j, C i j = 0)
    (σ : Equiv.Perm (Fin n)) :
    ∑ v : Fin n → Fin n, ∑ π : Equiv.Perm (Fin n), ∑ i, C i (couple σ v π i) =
      (n : ℝ) ^ n * Fintype.card (Equiv.Perm (Fin n)) * (shrink n * ∑ i, C i (σ i)) := by
  classical
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hpow : (n : ℝ) ^ n ≠ 0 := by positivity
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let D : ℝ := N / n * ∑ i, C i (σ i)
  have diag (m : Fin n) : ∑ π : Equiv.Perm (Fin n), C (π m) (σ (π m)) = D :=
    perm_apply_sum (by omega) m fun j => C j (σ j)
  have cell (m k : Fin n) : ∑ π : Equiv.Perm (Fin n), C (π m) (σ (π k)) =
      -D / ((n : ℝ) - 1) + (D + D / ((n : ℝ) - 1)) * if k = m then 1 else 0 := by
    by_cases hk : k = m
    · subst hk; rw [diag, ite_eq_left rfl]; ring
    · rw [perm_pair_sum hn (fun i j => C i (σ j)) (fun i => (Equiv.sum_comp σ (C i)).trans (zero i))
        m k hk, diag, ite_eq_right hk]
      ring
  have point (v : Fin n → Fin n) :
      ∑ π : Equiv.Perm (Fin n), ∑ i, C i (couple σ v π i) =
        ∑ m, ∑ π : Equiv.Perm (Fin n), C (π m) (σ (π (rep v m))) := by
    rw [Finset.sum_comm (s := univ (α := Fin n))]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Equiv.sum_comp π]
    simp [couple]
  simp only [point, cell, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ + _ * fixTotal n = _ * N * _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, nsmul_eq_mul,
    shrink, D, Nat.cast_pow]
  field_simp
  ring

theorem couple_law (G : (Fin n → Fin n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), ∑ v : Fin n → Fin n, ∑ π : Equiv.Perm (Fin n), G (couple σ v π) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2 * ∑ v, G v := by
  have inner (v : Fin n → Fin n) (π : Equiv.Perm (Fin n)) :
      ∑ σ : Equiv.Perm (Fin n), G (couple σ v π) =
        ∑ σ : Equiv.Perm (Fin n), G fun i => σ (v (π.symm i)) := by
    rw [← (Group.mulRight_bijective (chi v * π⁻¹)).sum_comp
      (fun σ : Equiv.Perm (Fin n) => G (couple σ v π))]
    refine Finset.sum_congr rfl fun σ _ => congrArg G (funext fun i => ?_)
    simp [couple, rep]
  have outer (σ π : Equiv.Perm (Fin n)) :
      ∑ v : Fin n → Fin n, G (fun i => σ (v (π.symm i))) = ∑ v, G v :=
    Equiv.sum_comp (Equiv.arrowCongr π σ) G
  calc _ = ∑ v : Fin n → Fin n, ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        G (couple σ v π) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), ∑ v : Fin n → Fin n,
        G (fun i => σ (v (π.symm i))) := by
        simp only [inner]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun π _ => Finset.sum_comm
    _ = _ := by
        simp only [outer, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem iid_sum_zero (f : Fin n → ℝ) (zero : ∑ j, f j = 0) (i : Fin n) :
    ∑ r : Fin n → Fin n, f (r i) = 0 := by
  have hn : 0 < n := i.pos
  have shift (σ : Equiv.Perm (Fin n)) :
      ∑ r : Fin n → Fin n, f (σ (r i)) = ∑ r : Fin n → Fin n, f (r i) :=
    Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl _) σ) fun r : Fin n → Fin n => f (r i)
  have h : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ r : Fin n → Fin n, f (r i) = 0 := calc
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ r : Fin n → Fin n, f (σ (r i)) := by simp [shift]
    _ = ∑ r : Fin n → Fin n, ∑ σ : Equiv.Perm (Fin n), f (σ (r i)) := Finset.sum_comm
    _ = 0 := by simp [perm_apply_sum hn, zero]
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

theorem supTest_convex {T : Type*} [Finite T] [Nonempty T] {ψ : ℝ → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) : ConvexOn ℝ Set.univ (supTest (T := T) ψ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ciSup_le fun t => ?_⟩
  have hx := le_ciSup (Set.finite_range fun t => ψ (x t)).bddAbove t
  have hy := le_ciSup (Set.finite_range fun t => ψ (y t)).bddAbove t
  exact (hψ.2 (Set.mem_univ (x t)) (Set.mem_univ (y t)) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))

theorem jensen {ι E : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup E] [Module ℝ E] {Φ : E → ℝ}
    (hΦ : ConvexOn ℝ Set.univ Φ) (x : ι → E) :
    Φ ((Fintype.card ι : ℝ)⁻¹ • ∑ i, x i) ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, Φ (x i) := by
  have h0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have := hΦ.map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹) (p := x)
    (fun _ _ => by positivity) (by simp [h0]) (fun _ _ => Set.mem_univ _)
  simpa only [← Finset.smul_sum, smul_eq_mul, ← Finset.mul_sum] using this

theorem centered_eq (hn : 0 < n) {T : Type*} (A : Fin n → Fin n → T → ℝ) (r : Fin n → Fin n) :
    centeredRankSum A r = fun t => ∑ i, (A i (r i) t - (∑ k, A i k t) / n) := by
  funext t
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [centeredRankSum, rankSum, finiteMean, Finset.sum_sub_distrib]
  congr 1
  simp only [rankSum]
  rw [Finset.sum_comm]
  simp only [fun i => perm_apply_sum hn i fun j => A i j t]
  rw [← Finset.mul_sum, ← Finset.sum_div]
  field_simp

/-- The comparison for an array with zero row sums and any convex test on a real vector space. -/
theorem comparison (hn : 2 ≤ n) {T : Type*} (C : Fin n → Fin n → T → ℝ)
    (zero : ∀ i t, ∑ j, C i j t = 0) {Φ : (T → ℝ) → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ)
    {γ : ℝ} (hγ : 12 ≤ γ) :
    finiteMean (fun σ : Equiv.Perm (Fin n) => Φ fun t => ∑ i, C i (σ i) t) ≤
      finiteMean (fun r : Fin n → Fin n =>
        (Φ (γ • fun t => ∑ i, C i (r i) t) + Φ (-(γ • fun t => ∑ i, C i (r i) t))) / 2) := by
  classical
  let S : (Fin n → Fin n) → T → ℝ := fun r t => ∑ i, C i (r i) t
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let c : ℝ := (shrink n)⁻¹
  have hs := shrink_ge hn
  have hs0 : 0 < shrink n := by linarith
  have hc0 : 0 < c := inv_pos.mpr hs0
  have hc : c ≤ 6 := by
    have := inv_anti₀ (by norm_num) hs
    simpa [c] using this
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hP : 0 < (n : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < n)) n
  have step (σ : Equiv.Perm (Fin n)) : Φ (S σ) ≤ ((n : ℝ) ^ n * N)⁻¹ *
      ∑ v : Fin n → Fin n, ∑ π : Equiv.Perm (Fin n), Φ (c • S (couple σ v π)) := by
    have key := jensen hΦ fun x : (Fin n → Fin n) × Equiv.Perm (Fin n) => c • S (couple σ x.1 x.2)
    have hcard : (Fintype.card ((Fin n → Fin n) × Equiv.Perm (Fin n)) : ℝ) = (n : ℝ) ^ n * N := by
      simp only [Fintype.card_prod, Nat.cast_mul, N]; simp
    rw [hcard, Fintype.sum_prod_type, Fintype.sum_prod_type] at key
    convert key using 2
    funext t
    have := couple_mean hn (fun i j => C i j t) (fun i => zero i t) σ
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum, S, this, c]
    change _ = _ * (_ * ((n : ℝ) ^ n * N * _))
    field_simp
  have coupled : finiteMean (fun σ : Equiv.Perm (Fin n) => Φ (S σ)) ≤
      (∑ r, Φ (c • S r)) / (n : ℝ) ^ n := by
    have := Finset.sum_le_sum fun σ (_ : σ ∈ univ) => step σ
    rw [← Finset.mul_sum, couple_law fun r => Φ (c • S r)] at this
    change _ / N ≤ _
    rw [div_le_iff₀ hN]
    refine this.trans (le_of_eq ?_)
    change _ * (N ^ 2 * _) = _
    field_simp
  have mean_zero : ∑ r, S r = 0 := by
    funext t
    simp only [Finset.sum_apply, S, Pi.zero_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => iid_sum_zero (fun j => C i j t) (zero i t) i
  have origin (u : ℝ) : (n : ℝ) ^ n * Φ 0 ≤ ∑ r, Φ (u • S r) := by
    have key := jensen hΦ fun r => u • S r
    rw [← Finset.smul_sum, mean_zero, smul_zero, smul_zero] at key
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at key
    rwa [le_inv_mul_iff₀ hP] at key
  let θ : ℝ := c / γ
  have hγ0 : 0 < γ := by linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hθ : θ ≤ 1 / 2 := by
    change c / γ ≤ _
    rw [div_le_iff₀ hγ0]; linarith
  have line (r : Fin n → Fin n) : Φ (c • S r) ≤ θ * Φ (γ • S r) + (1 - θ) * Φ 0 := by
    have := hΦ.2 (Set.mem_univ (γ • S r)) (Set.mem_univ 0) hθ0 (by linarith : 0 ≤ 1 - θ) (by ring)
    rwa [smul_zero, add_zero, smul_smul, div_mul_cancel₀ c hγ0.ne'] at this
  have total := Finset.sum_le_sum fun r (_ : r ∈ (univ : Finset (Fin n → Fin n))) => line r
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at total
  have pos := origin γ
  have neg := origin (-γ)
  simp only [neg_smul] at neg
  refine coupled.trans ?_
  change _ ≤ (∑ r, (Φ (γ • S r) + Φ (-(γ • S r))) / 2) / _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine div_le_div_of_nonneg_right ?_ hP.le
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  nlinarith [mul_le_mul_of_nonneg_left pos (by linarith : 0 ≤ 1 / 2 - θ)]

end Coupling

open Coupling

/-- Fixed-array comparison with all test indices using the same permutation. -/
theorem duembgen {n : ℕ} (hn : 2 ≤ n) {T : Type*} [Finite T] :
    DuembgenTheorem2 n T := by
  intro A _ ψ hψ
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [supTest, finiteMean]
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have key := comparison hn (fun i j t => A i j t - (∑ k, A i k t) / n)
    (fun i t => by simp [Finset.sum_sub_distrib, mul_div_cancel₀, h0])
    (supTest_convex (T := T) hψ) (scale_ge hn)
  simp only [← centered_eq (show 0 < n by omega)] at key
  exact key

/-- A test index can denote a pair (count, function). At count k,
    take the first k ranks as its prefix. The comparison uses a single permutation
    over all indices and a single vector of independent ranks on the right. -/
theorem prefixComparison {n : ℕ} (hn : 2 ≤ n) {T : Type*} [Countable T] [Nonempty T]
    (duembgenTheorem2 : DuembgenTheorem2 n T) (ranks : T → Finset (Fin n))
    (weight : Fin n → T → ℝ) (bounded : ∀ i, ∃ C, ∀ t, |weight i t| ≤ C)
    (ψ : ℝ → ℝ) (convex : ConvexOn ℝ Set.univ ψ) :
    let q := fun t => ((ranks t).card : ℝ)/n
    let A := fun i j t => ((if j ∈ ranks t then (1 : ℝ) else 0) - q t)*weight i t
    let S := rankSum A
    (∀ t, finiteMean (fun σ : Equiv.Perm (Fin n) => S σ t) = 0) ∧
    finiteMean (fun σ : Equiv.Perm (Fin n) => supTest ψ (S σ)) ≤
      finiteMean (fun r : Fin n → Fin n =>
        (supTest ψ (fun t => comparisonScale n * S r t) +
         supTest ψ (fun t => -(comparisonScale n * S r t)))/2) ∧
    ((∀ x, ψ (-x) = ψ x) →
      finiteMean (fun σ : Equiv.Perm (Fin n) => supTest ψ (S σ)) ≤
        finiteMean (fun r : Fin n → Fin n => supTest ψ (fun t => comparisonScale n * S r t))) := by
  classical
  intro q A S
  have hn' : 0 < n := by omega
  have hR : 0 < (n : ℝ) := by exact_mod_cast hn'
  have q1 (t) : q t ≤ 1 := by
    apply (div_le_iff₀ hR).2
    have card : (ranks t).card ≤ n := by simpa using (ranks t).card_le_univ
    simpa using (show ((ranks t).card : ℝ) ≤ n by exact_mod_cast card)
  have q0 (t) : 0 ≤ q t := by dsimp [q]; positivity
  have envelope i j : ∃ C, ∀ t, |A i j t| ≤ C := by
    obtain ⟨C, hC⟩ := bounded i
    refine ⟨C, fun t => ?_⟩
    have ind : |(if j ∈ ranks t then (1 : ℝ) else 0) - q t| ≤ 1 := by
      split <;> exact abs_le.mpr (by constructor <;> linarith [q0 t, q1 t])
    exact (abs_mul ..).le.trans ((mul_le_mul_of_nonneg_right ind (abs_nonneg _)).trans (by simpa using hC t))
  have centered (t) : finiteMean (fun σ : Equiv.Perm (Fin n) => S σ t) = 0 := by
    unfold finiteMean
    suffices sums : (∑ σ : Equiv.Perm (Fin n), S σ t) = 0 by rw [sums, zero_div]
    change (∑ σ : Equiv.Perm (Fin n), ∑ i, A i (σ i) t) = 0
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    apply permutationRowSum hn' i (fun j => A i j t)
    dsimp only [A]
    rw [← Finset.sum_mul]
    suffices h : (∑ j : Fin n, ((if j ∈ ranks t then (1 : ℝ) else 0) - q t)) = 0 by rw [h, zero_mul]
    rw [Finset.sum_sub_distrib]
    simp [q, nsmul_eq_mul]
    field_simp
    norm_num
  have equal (r : Fin n → Fin n) (t) : centeredRankSum A r t = S r t := by
    change S r t - finiteMean (fun σ : Equiv.Perm (Fin n) => S σ t) = S r t
    rw [centered, sub_zero]
  have compare := duembgenTheorem2 A envelope ψ convex
  simp_rw [show ∀ r, centeredRankSum A r = S r from fun r => funext (equal r)] at compare
  refine ⟨centered, compare, ?_⟩
  intro even
  simpa [supTest, even] using compare

end SomeBounds.PermutationSymmetrization
