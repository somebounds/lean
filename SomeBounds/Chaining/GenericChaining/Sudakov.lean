import SomeBounds.Chaining.GenericChaining.Width
import SomeBounds.Vendor.SLT.SubGaussian

/-!
# Sudakov minoration

Use the vertices of a cube with coordinates 0 and 1 as the smaller
Gaussian process in Sudakov–Fernique. Its maximum is a sum of positive
parts. A single bit gives the sharp two-point bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory FoML.ToMathlib Finset Real
open scoped RealInnerProductSpace
namespace GenericChaining

variable {d m k : ℕ} {ι : Type*}

set_option maxHeartbeats 800000 in
theorem integrable_max_linear [Fintype ι] [Nonempty ι] (x : ι → Fin d → ℝ) :
    Integrable (fun g => ⨆ i, ∑ j, x i j * g j) (stdGaussianPi d) :=
  integrable_ciSup_of_fintype (μ := stdGaussianPi d)
    (Y := fun i (g : Fin d → ℝ) => ∑ j, x i j * g j)
    fun i => integrable_finsetSum _ fun j _ => (integrable_eval_stdGaussianPi j).const_mul (x i j)

/-- Sudakov–Fernique with an arbitrary finite common index type. -/
theorem compare [Fintype ι] [Nonempty ι] (x : ι → V d) (v : ι → Fin k → ℝ)
    (h : ∀ a b, ∑ j, (v a j - v b j) ^ 2 ≤ dist (x a) (x b) ^ 2) :
    (∫ g, ⨆ i, ∑ j, v i j * g j ∂stdGaussianPi k) ≤ gaussWidth (Set.range x) := by
  let e := (Fintype.equivFin ι).symm
  have : Nonempty (Fin (Fintype.card ι)) := Nonempty.map e.symm inferInstance
  rw [gaussWidth_range]
  have hc := integral_iSup_linear_le (fun a j => x (e a) j) (fun a => v (e a))
    fun a b => (h (e a) (e b)).trans_eq (sum_sq_sub _ _).symm
  have he {n : ℕ} (a : ι → Fin n → ℝ) (g : Fin n → ℝ) :
      (⨆ j, ∑ i, a (e j) i * g i) = ⨆ j, ∑ i, a j i * g i :=
    e.iSup_comp (g := fun j => ∑ i, a j i * g i)
  simp_rw [he v, he (fun i j => x i j)] at hc
  exact hc

private theorem positive_part :
    ∫ t : ℝ, max t 0 ∂gaussianReal 0 1 = (√(2 * π))⁻¹ := by
  have h : ∫ t : ℝ in Set.Ioi 0, t * exp (-(1 / 2 : ℝ) * t ^ 2) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    rw [integral_mul_cexp_neg_mul_sq (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)]
    norm_num
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he : (fun t : ℝ => gaussianPDFReal 0 1 t • max t 0) =
      (Set.Ioi (0 : ℝ)).indicator (fun t => (√(2 * π))⁻¹ * (t * exp (-(1 / 2 : ℝ) * t ^ 2))) := by
    ext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht, max_eq_left ht.le, smul_eq_mul, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [show -(t ^ 2) / 2 = -(1 / 2 : ℝ) * t ^ 2 by ring]
      ring
    · rw [Set.indicator_of_notMem ht, max_eq_right (le_of_not_gt ht), smul_zero]
  rw [he, integral_indicator measurableSet_Ioi, integral_const_mul, h, mul_one]

/-- Each bit contributes one Gaussian positive part. -/
private theorem cube_le (x : (Fin k → Bool) → V d) {ε : ℝ} (hε : 0 ≤ ε)
    (hk : 0 < k) (hsep : ∀ a b, a ≠ b → ε ≤ dist (x a) (x b)) :
    ε * √(k : ℝ) * (√(2 * π))⁻¹ ≤ gaussWidth (Set.range x) := by
  let c := ε / √(k : ℝ)
  let v (a : Fin k → Bool) (j : Fin k) : ℝ := if a j then c else 0
  have hs : 0 < √(k : ℝ) := by positivity
  have he : (k : ℝ) * c ^ 2 = ε ^ 2 := by
    unfold c
    rw [div_pow, sq_sqrt (by positivity)]
    field_simp
  have hd (a b : Fin k → Bool) : ∑ j, (v a j - v b j) ^ 2 ≤ dist (x a) (x b) ^ 2 := by
    by_cases hab : a = b
    · subst b
      simp
    calc
      _ ≤ ∑ _ : Fin k, c ^ 2 := by
        apply sum_le_sum
        intro i _
        unfold v
        split_ifs <;> simp [sq_nonneg]
      _ = ε ^ 2 := by simpa using he
      _ ≤ _ := pow_le_pow_left₀ hε (hsep a b hab) _
  have hi (j : Fin k) : Integrable (fun g : Fin k → ℝ => max (g j) 0) (stdGaussianPi k) :=
    (integrable_eval_stdGaussianPi j).sup (integrable_const 0)
  have hm (j : Fin k) : (∫ g, max (g j) 0 ∂stdGaussianPi k) = (√(2 * π))⁻¹ := by
    rw [← positive_part, ← stdGaussianPi_map_eval j,
      integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]
  refine le_trans (b := ∫ g, c * ∑ j, max (g j) 0 ∂stdGaussianPi k) ?_
    (le_trans ?_ (compare x v hd))
  · rw [integral_const_mul, integral_finsetSum _ fun j _ => hi j]
    simp only [hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold c
    apply le_of_eq
    field_simp
    rw [sq_sqrt (by positivity)]
  · apply integral_mono ((integrable_finsetSum _ fun j _ => hi j).const_mul c)
      (integrable_max_linear v)
    intro g
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) (fun i => decide (0 < g i)))
    dsimp only
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hi' : 0 < g i
    · simp [v, hi', max_eq_left hi'.le]
    · simp [v, hi', max_eq_right (le_of_not_gt hi')]

/-- The exact Gaussian width of a segment bounds the diameter. -/
theorem diam_le_width {T : Set (V d)} (hne : T.Nonempty) (hT : Bornology.IsBounded T) :
    Metric.diam T ≤ √(2 * π) * gaussWidth T := by
  apply Metric.diam_le_of_forall_dist_le_of_nonempty hne
  intro x hx y hy
  let f : (Fin 1 → Bool) → V d := fun a => if a 0 then x else y
  have hsep (a b : Fin 1 → Bool) (hab : a ≠ b) : dist x y ≤ dist (f a) (f b) := by
    have h : a 0 ≠ b 0 := fun he => hab (funext fun i => by fin_cases i; exact he)
    unfold f
    cases ha : a 0 <;> cases hb : b 0 <;> simp_all [dist_comm]
  have hsub : Set.range f ⊆ T := by
    rintro _ ⟨a, rfl⟩
    unfold f
    split <;> assumption
  have h := (cube_le f dist_nonneg (by decide) hsep).trans
    (gaussWidth_mono (Set.range_nonempty _) hsub hT)
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < √(2 * π)), div_eq_mul_inv]
  simpa using h

/-- The standard Gaussian maximum dominates a cube on the integer part of log₂ m bits. -/
theorem iid_max_lower (hm : 2 ≤ m) :
    √(log m) * (√(2 * π))⁻¹ / 2 ≤ ∫ g, ⨆ i, g i ∂stdGaussianPi m := by
  let k := Nat.log 2 m
  have hk : 0 < k := Nat.log_pos (by decide) hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k → Bool) (β := Fin m) (by
      simpa [Fintype.card_fun, k] using Nat.pow_log_le_self 2 (show m ≠ 0 by omega))
  let x (i : Fin m) : V m := PiLp.single 2 i (1 : ℝ)
  have hsep (a b : Fin k → Bool) (hab : a ≠ b) : 1 ≤ dist (x (e a)) (x (e b)) := by
    have hl := PiLp.norm_apply_le (x (e a) - x (e b)) (e a)
    rw [dist_eq_norm]
    simpa [x, PiLp.single_apply, e.injective.ne hab, (e.injective.ne hab).symm] using hl
  have hl : √(log m) ≤ 2 * √(k : ℝ) := by
    have hmp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have ht : (m : ℝ) ≤ (2 : ℝ) ^ (k+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
    have hh := log_le_log hmp ht
    rw [log_pow, Nat.cast_add, Nat.cast_one] at hh
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by positivity)]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [log_two_lt_d9]
  have hsub : Set.range (fun a => x (e a)) ⊆ Set.range x :=
    fun _ ⟨a, ha⟩ => ⟨e a, ha⟩
  have h := (cube_le (fun a => x (e a)) zero_le_one hk hsep).trans
    (gaussWidth_mono (Set.range_nonempty _) hsub (Set.finite_range x).isBounded)
  rw [gaussWidth_range x] at h
  have hx (i : Fin m) (g : Fin m → ℝ) : ∑ j, x i j * g j = g i := by
    simp [x, PiLp.single_apply]
  simp_rw [hx, one_mul] at h
  linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (√(2 * π))⁻¹)]

/-- Sudakov's minoration for a separated family. -/
theorem sudakov (x : Fin m → V d) (hm : 2 ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    (hsep : ∀ i j, i ≠ j → ε ≤ dist (x i) (x j)) :
    ε / √2 * (√(log m) * (√(2 * π))⁻¹ / 2) ≤ gaussWidth (Set.range x) := by
  have : NeZero m := ⟨by omega⟩
  have hc : 0 ≤ ε / √2 := by positivity
  rw [gaussWidth_range]
  refine (mul_le_mul_of_nonneg_left (iid_max_lower hm) hc).trans
    (mul_integral_iSup_le_integral_iSup_linear (fun i j => x i j) hc fun i j hij => ?_)
  rw [sum_sq_sub, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [pow_le_pow_left₀ hε (hsep i j hij) 2]

end GenericChaining
