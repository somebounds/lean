import SomeBounds.Decoupling.PartitionNorms
import SomeBounds.Decoupling.HigherTails

/-!
# Replacing summed powers by a uniform bound

Two powers of each section are charged to the total second moment.
All the others are bounded pointwise. Thus the number of labels and
the number of positive atoms never enter the constant.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace SomeBounds.Decoupling.BlockTests
variable {p q d R K u : ℝ}

lemma price (hp : 2 ≤ p) (hq : 0 ≤ q) (hd : q ≤ d) :
    (p^q)^2 ≤ exp (2*d) ^ p := by
  have hp₀ : 0 < p := by linarith
  rw [rpow_def_of_pos hp₀,sq,← exp_add,← exp_mul]
  apply exp_le_exp.mpr
  have h : log p ≤ p := by linarith [log_le_sub_one_of_pos hp₀]
  linarith [mul_le_mul_of_nonneg_right h hq,mul_le_mul_of_nonneg_left hd hp₀.le]

lemma split_power (ha : 0 ≤ u) (hp : 2 ≤ p) : u^p = u^(p-2) * u^2 := by
  rw [← Real.rpow_two,← rpow_add_of_nonneg ha (sub_nonneg.mpr hp) (by norm_num),sub_add_cancel]

theorem weighted_power {X : Type*} [Fintype X] {w a : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (ha : ∀ x, 0 ≤ a x)
    (hp : 2 ≤ p) (hq : 0 ≤ q) (hd : q ≤ d) (hR : 0 ≤ R)
    (hu : ∀ x, 0 < w x → p^q * a x ≤ R)
    (he : ∑ x, w x * a x ^ 2 ≤ R^2) :
    ∑ x, w x * (p^q * a x)^p ≤ (exp (2*d) * R)^p := by
  have hp₀ : 0 ≤ p := by linarith
  calc
    _ ≤ (p^q)^2 * R^(p-2) * ∑ x, w x * a x ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rcases (hw x).eq_or_lt with hx | hx
      · rw [← hx,zero_mul,zero_mul,mul_zero]
      have ht := mul_nonneg (rpow_nonneg hp₀ q) (ha x)
      rw [split_power ht hp,mul_pow]
      calc
        _ = (p^q)^2 * (p^q * a x)^(p-2) * (w x * a x ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (rpow_le_rpow ht (hu x hx) (sub_nonneg.mpr hp))
            (sq_nonneg _)) (mul_nonneg (hw _) (sq_nonneg _))
    _ ≤ exp (2*d)^p * R^(p-2) * R^2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (price hp hq hd) (rpow_nonneg hR _)) he
        (sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)) (by positivity)
    _ = _ := by
      rw [mul_assoc,← split_power hR hp, Real.mul_rpow (exp_pos _).le hR]

lemma sum_bound {T : Type*} {t : Finset T} {B : T → ℝ}
    (ht : t.Nonempty) (hp : 2 ≤ p) (hK : 0 ≤ K) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (hm : u ≤ K^p * ∑ i ∈ t, B i)
    (hb : ∀ i ∈ t, B i ≤ (exp (2*d) * R)^p) :
    u ^ p⁻¹ ≤ K * t.card * exp (2*d) * R := by
  have ht₀ : 1 ≤ (t.card : ℝ) := by exact_mod_cast card_pos.mpr ht
  have hp₀ : 0 < p := by linarith
  have ht₁ := Real.self_le_rpow_of_one_le ht₀ (show 1 ≤ p by linarith)
  rw [Real.rpow_inv_le_iff_of_pos hu (by positivity) hp₀]
  have ha := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at ha
  calc
    _ ≤ _ := hm
    _ ≤ K^p * ((t.card : ℝ)^p * (exp (2*d) * R)^p) :=
      mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_right ht₁ (by positivity)))
        (rpow_nonneg hK _)
    _ = _ := by
      rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow hK (by positivity)]
      congr 1
      ring

end SomeBounds.Decoupling.BlockTests
end

/-!
# The scale for bounded kernels

All coefficients are maxima over labels and positive-mass observations
outside the partition. One block containing all slots recovers the
total square integral, so the scale controls every section's second moment.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace SomeBounds.Decoupling.BlockTests
open BanachMoments HigherTails

variable {D L S : Type*} [Fintype D] [Fintype S] [Fintype L]
variable (P : Marginals D L S) (h : ArraySpace D L S ℝ)
variable {p : ℝ}

def A (i : Index D) := coefficient P i.2 h

lemma A_nn (i : Index D) : 0 ≤ A P h i := coeff_nn _ _ _

omit [Fintype S] [Fintype L] in
lemma exponent_upper (i : Index D) :
    exponent univ i ≤ (Fintype.card D : ℝ) := by
  have he : ((univ \ i.1).card : ℝ) + i.1.card = Fintype.card D := by
    exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ i.1)).trans card_univ
  have hn : (i.2.parts.card : ℝ) ≤ i.1.card := by exact_mod_cast i.2.card_parts_le_card
  unfold exponent
  linarith [Nat.cast_nonneg (α := ℝ) i.1.card]

def scale (p : ℝ) :=
  ∑ i ∈ terms (univ : Finset D), p ^ exponent univ i * A P h i

lemma scale_nn (hp : 2 ≤ p) : 0 ≤ scale P h p :=
  sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (by linarith) _) (A_nn P h i)

lemma term_le (hp : 2 ≤ p) (i : Index D) :
    p^exponent univ i * A P h i ≤ scale P h p :=
  single_le_sum (f := fun j => p^exponent univ j * A P h j)
    (fun j _ => mul_nonneg (Real.rpow_nonneg (by linarith) _) (A_nn P h j))
    (mem_sigma.mpr ⟨mem_powerset.mpr (subset_univ _),mem_univ _⟩)

lemma full_block (J : Finpartition (univ : Finset D)) (hJ : J.parts = {univ}) :
    total P h ≤ (coefficient P J h)^2 := by
  let : IsEmpty {d : D // d ∉ (univ : Finset D)} := ⟨fun d => d.property (mem_univ _)⟩
  let x : Outside (univ : Finset D) L S := fun d => isEmptyElim d
  have hw : outerWeight P univ x = 1 := by simp [outerWeight]
  rw [split_total P h univ,Fintype.sum_subsingleton _ x,hw,one_mul]
  have hx := slice_le P J h x (by rw [hw]; exact zero_lt_one)
  unfold sliceNorm at hx
  rw [single_norm _ _ hJ] at hx
  exact (Real.sq_sqrt (energy_nn P _)).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) hx 2)

lemma total_le_scale [Nonempty D] (hp : 2 ≤ p) :
    total P h ≤ scale P h p ^ 2 := by
  have hd : (univ : Finset D).Nonempty := univ_nonempty
  let J := Finpartition.indiscrete (show (univ : Finset D) ≠ ⊥ from hd.ne_empty)
  let i : Index D := ⟨univ,J⟩
  have hq : 0 ≤ exponent univ i := by linarith [exponent_lower hd i]
  have ha : A P h i ≤ scale P h p :=
    (le_mul_of_one_le_left (A_nn P h i)
      (Real.one_le_rpow (show 1 ≤ p by linarith) hq)).trans (term_le P h hp i)
  exact (full_block P h J rfl).trans (pow_le_pow_left₀ (A_nn P h i) ha 2)

end SomeBounds.Decoupling.BlockTests
end

/-!
# From the summed moment estimate to the scalar partition tails

The only moment input is the summed estimate (14) of Adamczak.
In the bounded case the total square integral takes care of the two
powers of each norm left over after applying the uniform bound.
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Classical
namespace SomeBounds.Decoupling.BlockTests
open BanachMoments HigherTails

variable {D L S : Type*} [Fintype D] [Fintype S] [Fintype L]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Z : Ω → ℝ} {K p t r : ℝ}
variable (P : Marginals D L S) (h : ArraySpace D L S ℝ)

def summedTerm (p : ℝ) (i : Index D) :=
  ∑ x : Outside i.1 L S, outerWeight P i.1 x *
    (p ^ exponent univ i * sliceNorm P i.2 h x) ^ p

/-- The input sums over outside labels and integrates over their observations. -/
def Summed (μ : Measure Ω) (Z : Ω → ℝ) (K : ℝ) :=
  ∀ p : ℝ, 2 ≤ p → Integrable (fun z => ‖Z z‖ ^ p) μ ∧
    (∫ z, ‖Z z‖ ^ p ∂μ) ≤ K^p * ∑ i ∈ terms (univ : Finset D), summedTerm P h p i

def multiplier (D : Type*) [Fintype D] (K : ℝ) :=
  K * (terms (univ : Finset D)).card * exp (2 * Fintype.card D)

lemma multiplier_ge (D : Type*) [Fintype D] (hK : 1 ≤ K) : 1 ≤ multiplier D K := by
  apply one_le_mul_of_one_le_of_one_le _ (one_le_exp (by positivity))
  apply one_le_mul_of_one_le_of_one_le hK
  exact_mod_cast card_pos.mpr (terms_nonempty (univ : Finset D))

variable [Nonempty D]

lemma summedTerm_le (hp : 2 ≤ p) (i : Index D) :
    summedTerm P h p i ≤ (exp (2 * Fintype.card D) * scale P h p)^p := by
  have hq : 0 ≤ exponent univ i := by linarith [exponent_lower univ_nonempty i]
  apply weighted_power (outer_nn P) (slice_nn P i.2 h) hp hq (exponent_upper i) (scale_nn P h hp)
  · intro x hx
    exact (mul_le_mul_of_nonneg_left (slice_le P i.2 h x hx)
      (Real.rpow_nonneg (by linarith : 0 ≤ p) _)).trans (term_le P h hp i)
  · exact (slice_energy P i.2 h).trans (total_le_scale P h hp)

theorem bounded_moment (hK : 0 ≤ K) (hm : Summed P h μ Z K) :
    Bound μ Z (multiplier D K) (terms (univ : Finset D)) (A P h) (exponent univ) := by
  intro p hp
  obtain ⟨hi,hs⟩ := hm p hp
  refine ⟨hi,?_⟩
  exact sum_bound (terms_nonempty (univ : Finset D)) hp hK (scale_nn P h hp)
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hs
    (fun i _ => summedTerm_le P h hp i)

variable [IsProbabilityMeasure μ]

theorem bounded_at_order (hK : 0 ≤ K) (hm : Summed P h μ Z K) (hp : 2 ≤ p) :
    μ.real {z | exp 1 * (multiplier D K * scale P h p) < ‖Z z‖} ≤ exp (-p) :=
  at_order (bounded_moment P h hK hm) hp

theorem bounded_tail (hK : 1 ≤ K) (hm : Summed P h μ Z K) (ht : 0 < t) (hr : 0 ≤ r)
    (hmin : ∀ i ∈ terms (univ : Finset D), A P h i = 0 ∨
      r ≤ (t / A P h i) ^ (2 / ((i.2.parts.card : ℝ) + 2 * (univ \ i.1).card))) :
    μ.real {z | t ≤ ‖Z z‖} ≤
      exp (2 - r / (cost (multiplier D K) (terms (univ : Finset D)))^2) :=
  partition_tail univ_nonempty (multiplier_ge D hK)
    (bounded_moment P h (by linarith) hm) (fun i _ => A_nn P h i) ht hr hmin

end SomeBounds.Decoupling.BlockTests
end
