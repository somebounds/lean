import Mathlib

/-!
# Random transpositions on a finite set

We prove the sharp Poincaré inequality for permutations by a calculation on
each triple of sites. We sum over ordered pairs, including the diagonal.
All inner products below are unnormalized sums over the symmetric group.
-/

noncomputable section
open Finset Equiv Equiv.Perm
namespace SomeBounds.RandomTransposition
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "G" => Equiv.Perm I

def diff (f : G → ℝ) (i j : I) (σ : G) : ℝ := f σ - f (σ * swap i j)

def lap (f : G → ℝ) (σ : G) : ℝ := ∑ i, ∑ j, diff f i j σ

private lemma reindex (π : G) (F : G → ℝ) :
    ∑ σ, F (σ * π) = ∑ σ, F σ := (Group.mulRight_bijective π).sum_comp F

omit [Fintype I] in
private lemma anti (f : G → ℝ) (i j : I) (σ : G) :
    diff f i j (σ * swap i j) = -diff f i j σ := by
  simp only [diff, mul_swap_mul_self, neg_sub]

private lemma parts (f g : G → ℝ) (i j : I) :
    diff f i j ⬝ᵥ diff g i j = 2 * (diff f i j ⬝ᵥ g) := by
  have h := reindex (swap i j) fun σ => diff f i j σ * g σ
  simp only [anti, neg_mul, sum_neg_distrib] at h
  unfold dotProduct
  simp only [show ∀ σ, diff g i j σ = g σ - g (σ * swap i j) from fun _ => rfl,
    mul_sub, sum_sub_distrib]
  linarith

private lemma dot_symm (f g : G → ℝ) : f ⬝ᵥ g = g ⬝ᵥ f := by
  unfold dotProduct
  exact sum_congr rfl fun _ _ => mul_comm _ _

private lemma nonneg_dot (f : G → ℝ) : 0 ≤ f ⬝ᵥ f :=
  sum_nonneg fun _ _ => mul_self_nonneg _

private lemma edge_nonneg (f : G → ℝ) (i j : I) : 0 ≤ f ⬝ᵥ diff f i j := by
  rw [dot_symm]
  linarith [parts f f i j, nonneg_dot (diff f i j)]

private lemma edge_adjacent (f : G → ℝ) {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : ∀ σ, f (σ * swap i j) = - f σ) :
    f ⬝ᵥ f ≤ 2 * (f ⬝ᵥ diff f i k) := by
  let r := swap i k * swap i j
  have hr : r * r * r = 1 := by
    have h₁ : swap i k * swap i j * swap i k = swap j k := by
      rw [Equiv.mul_swap_eq_swap_mul (swap i k) i j, mul_assoc, swap_mul_self,
        mul_one, swap_apply_left, swap_apply_of_ne_of_ne hij.symm hjk, swap_comm k j]
    have h₂ : swap i j * swap i k * swap i j = swap j k := by
      rw [Equiv.mul_swap_eq_swap_mul (swap i j) i k, mul_assoc, swap_mul_self,
        mul_one, swap_apply_left, swap_apply_of_ne_of_ne hik.symm hjk.symm]
    unfold r
    rw [← mul_assoc (swap i k * swap i j) (swap i k) (swap i j),
      h₁, mul_assoc (swap j k), ← mul_assoc (swap i j), h₂, swap_mul_self]
  have shift (σ : G) : f (σ * r) = -f (σ * swap i k) := by
    rw [show σ * r = σ * swap i k * swap i j by exact (mul_assoc ..).symm, ha]
  have hpos : 0 ≤ ∑ σ, (f σ + f (σ*r) + f (σ*r*r)) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have e1 := reindex r fun σ => f σ ^ 2
  have e2 := reindex r fun σ => f (σ*r) ^ 2
  have e3 := reindex r fun σ => f σ * f (σ*r)
  have e4 := reindex r fun σ => f σ * f (σ*r*r)
  have h3 (σ : G) : σ * r * r * r = σ := by
    rw [mul_assoc σ r r, mul_assoc, hr, mul_one]
  simp only [h3] at e4
  have hcomm (x : G) : f (x*r) * f x = f x * f (x*r) := mul_comm _ _
  simp only [hcomm] at e4
  have expand (a b c : ℝ) : (a+b+c)^2 =
      a^2+b^2+c^2+2*(a*b)+2*(b*c)+2*(a*c) := by ring
  simp only [expand, sum_add_distrib, ← Finset.mul_sum] at hpos
  unfold dotProduct
  simp only [diff, mul_sub, sum_sub_distrib, ← sq]
  rw [show (∑ σ, f σ * f (σ * swap i k)) = - ∑ σ, f σ * f (σ * r) by
    simp only [shift, mul_neg, sum_neg_distrib, neg_neg]]
  linarith


omit [Fintype I] in
private def tag (i j k : I) : ℝ := (if k = i then 1 else 0) - (if k = j then 1 else 0)

private lemma edge_bound (f : G → ℝ) {i j : I} (hij : i ≠ j)
    (ha : ∀ σ, f (σ * swap i j) = - f σ) (k l : I) :
    (tag i j k - tag i j l)^2 * (f ⬝ᵥ f) ≤ 2 * (f ⬝ᵥ diff f k l) := by
  have hr : ∀ σ, f (σ * swap j i) = - f σ := by rw [swap_comm j i]; exact ha
  have hself : diff f i j = (2:ℝ) • f := by
    ext σ
    simp only [diff, ha, Pi.smul_apply, smul_eq_mul]
    ring
  by_cases hkl : k = l
  · rw [hkl, sub_self, sq, mul_zero, zero_mul]
    exact mul_nonneg (by norm_num) (edge_nonneg _ _ _)
  by_cases hki : k = i
  · subst k
    by_cases hlj : l = j
    · subst l
      rw [hself, dotProduct_smul, smul_eq_mul]
      norm_num [tag, hij, Ne.symm hij]
      linarith
    simpa [tag, hij, (Ne.symm hkl), hlj] using edge_adjacent f hij hkl (Ne.symm hlj) ha
  by_cases hkj : k = j
  · subst k
    by_cases hli : l = i
    · subst l
      rw [show diff f j i = diff f i j by funext σ; simp [diff, swap_comm j i],
        hself, dotProduct_smul, smul_eq_mul]
      norm_num [tag, hij, Ne.symm hij]
      linarith
    simpa [tag, hki, hli, (Ne.symm hkl)] using edge_adjacent f hij.symm hkl (Ne.symm hli) hr
  rw [show diff f k l = diff f l k by funext σ; simp [diff, swap_comm k l]]
  by_cases hli : l = i
  · subst l
    simpa [tag, hij, hki, hkj] using edge_adjacent f hij (Ne.symm hki) (Ne.symm hkj) ha
  by_cases hlj : l = j
  · subst l
    simpa [tag, hij.symm, hki, hkj] using edge_adjacent f hij.symm (Ne.symm hkj) (Ne.symm hki) hr
  simpa [tag, hki, hkj, hli, hlj] using
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (edge_nonneg f l k))

private theorem tag_sq {i j : I} (hij : i ≠ j) :
    ∑ k, ∑ l, (tag i j k - tag i j l)^2 = 4 * (Fintype.card I : ℝ) := by
  have zero : ∑ k, tag i j k = 0 := by simp [tag, sum_sub_distrib]
  have point (k : I) : tag i j k ^ 2 =
      (if k = i then (1:ℝ) else 0) + (if k = j then 1 else 0) := by
    by_cases hi : k = i
    · subst k; simp [tag, hij]
    by_cases hj : k = j <;> simp [tag, hi, hj, hij.symm]
  have two : ∑ k, tag i j k ^ 2 = 2 := by simp [point, sum_add_distrib]; norm_num
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
    zero, two, sum_const, card_univ, nsmul_eq_mul, mul_zero, sub_zero]
  ring


private lemma lap_dot (f g : G → ℝ) :
    f ⬝ᵥ lap g = ∑ i, ∑ j, f ⬝ᵥ diff g i j := by
  simp only [dotProduct, lap, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem anti_gap (f : G → ℝ) {i j : I} (hij : i ≠ j)
    (ha : ∀ σ, f (σ * swap i j) = -f σ) :
    2 * (Fintype.card I : ℝ) * (f ⬝ᵥ f) ≤ f ⬝ᵥ lap f := by
  have h := sum_le_sum (s := univ) fun k _ =>
    sum_le_sum (s := univ) fun l _ => edge_bound f hij ha k l
  simp only [← Finset.sum_mul, ← Finset.mul_sum, tag_sq hij] at h
  rw [lap_dot]
  linarith

private lemma lap_diff (f : G → ℝ) (i j : I) :
    lap (diff f i j) = diff (lap f) i j := by
  funext σ
  have eq : ∑ k, ∑ l, diff f (swap i j k) (swap i j l) (σ * swap i j) =
      lap f (σ * swap i j) := by
    calc
      _ = ∑ k, ∑ l, diff f (swap i j k) l (σ * swap i j) :=
        sum_congr rfl fun k _ => Equiv.sum_comp (swap i j) (fun l => diff f (swap i j k) l (σ * swap i j))
      _ = _ := Equiv.sum_comp (swap i j) (fun k => ∑ l, diff f k l (σ * swap i j))
  unfold diff
  rw [← eq]
  simp only [lap, diff, ← sum_sub_distrib, mul_assoc]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  have hh := Equiv.mul_swap_eq_swap_mul (swap i j) (swap i j k) (swap i j l)
  simp at hh
  rw [hh]
  ring

private lemma energy (f g : G → ℝ) :
    ∑ i, ∑ j, diff f i j ⬝ᵥ diff g i j = 2 * (g ⬝ᵥ lap f) := by
  rw [lap_dot]
  simp only [parts, ← Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => dot_symm _ _

private lemma lap_symmetric (f g : G → ℝ) : g ⬝ᵥ lap f = f ⬝ᵥ lap g := by
  have eq : ∑ i, ∑ j, diff f i j ⬝ᵥ diff g i j = ∑ i, ∑ j, diff g i j ⬝ᵥ diff f i j :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => dot_symm _ _
  rw [energy, energy] at eq
  linarith

private lemma lap_nonneg (f : G → ℝ) : 0 ≤ f ⬝ᵥ lap f := by
  rw [lap_dot]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => edge_nonneg f i j

private lemma lap_sq (f : G → ℝ) :
    2 * (Fintype.card I : ℝ) * (f ⬝ᵥ lap f) ≤ lap f ⬝ᵥ lap f := by
  have h (i j : I) : 2 * (Fintype.card I : ℝ) * (diff f i j ⬝ᵥ diff f i j) ≤
      diff f i j ⬝ᵥ diff (lap f) i j := by
    by_cases h : i = j
    · subst j
      have hz : diff f i i = 0 := by ext; simp [diff, show (Equiv.refl I : G) = 1 from rfl]
      simp [hz]
    rw [← lap_diff]
    exact anti_gap _ h (anti f i j)
  have hm := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [← Finset.mul_sum, energy] at hm
  linarith


private lemma sum_lap (f : G → ℝ) : ∑ σ, lap f σ = 0 := by
  unfold lap
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  simp only [diff, sum_sub_distrib, reindex, sub_self]

private def augmented : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun f σ := lap f σ + ∑ τ, f τ
  map_add' f g := by
    ext σ
    simp only [lap, diff, Pi.add_apply, add_sub_add_comm, sum_add_distrib]
    ring
  map_smul' a f := by
    ext σ
    simp only [lap, diff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sub,
      ← Finset.mul_sum, mul_add]

private lemma solve (f : G → ℝ) (h : ∑ σ, f σ = 0) : ∃ g, lap g = f := by
  have mean (g : G → ℝ) (hz : ∑ σ, augmented g σ = 0) : ∑ σ, g σ = 0 := by
    change ∑ σ, (lap g σ + ∑ τ, g τ) = 0 at hz
    rw [sum_add_distrib, sum_lap, zero_add, sum_const, card_univ, nsmul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have inj : Function.Injective (augmented (I := I)) := by
    refine (injective_iff_map_eq_zero _).mpr fun g hg => ?_
    have hs := mean g (by rw [hg]; simp)
    have hl : lap g = 0 := by
      funext σ
      have he := congrFun hg σ
      change lap g σ + ∑ τ, g τ = 0 at he
      rwa [hs, add_zero] at he
    have ht := energy g g
    rw [hl, dotProduct_zero, mul_zero] at ht
    have hd (i j : I) (σ : G) : diff g i j σ = 0 := by
      have h1 := (sum_eq_zero_iff_of_nonneg
        (fun a _ => sum_nonneg fun b _ => nonneg_dot (diff g a b))).mp ht i (mem_univ _)
      have h2 := (sum_eq_zero_iff_of_nonneg
        (fun b _ => nonneg_dot (diff g i b))).mp h1 j (mem_univ _)
      unfold dotProduct at h2
      have h3 := (sum_eq_zero_iff_of_nonneg
        (fun τ _ => mul_self_nonneg (diff g i j τ))).mp h2 σ (mem_univ _)
      exact mul_self_eq_zero.mp h3
    have const (σ : G) : g σ = g 1 := by
      induction σ using Equiv.Perm.swap_induction_on' with
      | one => rfl
      | mul_swap σ i j _ ih => exact (sub_eq_zero.mp (hd i j σ)).symm.trans ih
    rw [show (∑ σ, g σ) = ∑ _σ : G, g 1 from sum_congr rfl fun σ _ => const σ,
      sum_const, card_univ, nsmul_eq_mul] at hs
    funext σ
    exact (const σ).trans ((mul_eq_zero.mp hs).resolve_left
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  obtain ⟨g,hg⟩ := (LinearMap.surjective_of_injective inj) f
  have hg0 := mean g (by rw [hg]; exact h)
  refine ⟨g, ?_⟩
  ext σ
  have eq := congrFun hg σ
  change lap g σ + ∑ τ, g τ = f σ at eq
  rwa [hg0, add_zero] at eq

private lemma lap_sub (f g : G → ℝ) (a : ℝ) : lap (f - a • g) = lap f - a • lap g := by
  ext σ
  simp only [lap, diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem spectral_gap (f : G → ℝ) (h : ∑ σ, f σ = 0) :
    2 * (Fintype.card I : ℝ) * (f ⬝ᵥ f) ≤ f ⬝ᵥ lap f := by
  obtain ⟨g,rfl⟩ := solve f h
  let a := 2 * (Fintype.card I : ℝ)
  have hq := lap_nonneg (lap g - a • g)
  rw [lap_sub, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, lap_symmetric (lap g) g] at hq
  simp only [smul_eq_mul] at hq
  have hsq : a * (g ⬝ᵥ lap g) ≤ lap g ⬝ᵥ lap g := lap_sq g
  change a * _ ≤ _
  linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ a by unfold a; positivity)]


/-- Sum of squared deviations about the uniform permutation mean, bounded by
the random-transposition Dirichlet form. Averaging both sides over permutations
gives the spectral gap 2/n for n sites and a uniform ordered pair. -/
theorem poincare (f : G → ℝ) :
    4 * (Fintype.card I : ℝ) *
      (∑ σ, (f σ - (∑ τ, f τ) / Fintype.card G)^2) ≤
      ∑ σ, ∑ i, ∑ j, (f σ - f (σ * swap i j))^2 := by
  let g := fun σ => f σ - (∑ τ, f τ) / Fintype.card G
  have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hg : ∑ σ, g σ = 0 := by
    simp only [g, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc, sub_self]
  have h := spectral_gap g hg
  have eq : (∑ σ, ∑ i, ∑ j, (f σ - f (σ * swap i j))^2) = 2 * (g ⬝ᵥ lap g) := by
    rw [← energy, Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have he : diff g i j = diff f i j := by ext; simp [g, diff]
    rw [he]
    simp only [dotProduct, sq, diff]
  rw [eq]
  change 4 * _ * (∑ σ, g σ ^ 2) ≤ _
  rw [show (∑ σ, g σ ^ 2) = g ⬝ᵥ g by simp only [sq, dotProduct]]
  linarith

private lemma positive_half (f : G → ℝ) (i j : I) :
    ∑ σ, diff f i j σ ^ 2 = 2 * ∑ σ, (max (diff f i j σ) 0)^2 := by
  have he := reindex (swap i j) fun σ => (max (diff f i j σ) 0)^2
  simp only [anti] at he
  rw [two_mul]
  calc
    _ = ∑ σ, ((max (diff f i j σ) 0)^2 + (max (-(diff f i j σ)) 0)^2) := by
      refine sum_congr rfl fun σ _ => ?_
      rcases le_total 0 (diff f i j σ) with h|h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    _ = _ := by rw [sum_add_distrib, he]

/-- One-sided form used to evaluate the old maximizing test after swapping two rows. -/
theorem poincare_positive (f : G → ℝ) :
    2 * (Fintype.card I : ℝ) *
      (∑ σ, (f σ - (∑ τ, f τ) / Fintype.card G)^2) ≤
      ∑ σ, ∑ i, ∑ j, (max (f σ - f (σ * swap i j)) 0)^2 := by
  have h := poincare f
  have e : (∑ σ, ∑ i, ∑ j, (diff f i j σ)^2) =
      2 * (∑ σ, ∑ i, ∑ j, (max (diff f i j σ) 0)^2) := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun σ i => ∑ j, (max (diff f i j σ) 0)^2),
      Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (f := fun σ j => (max (diff f i j σ) 0)^2),
      Finset.mul_sum]
    exact sum_congr rfl fun j _ => positive_half f i j
  unfold diff at e
  linarith

end SomeBounds.RandomTransposition
