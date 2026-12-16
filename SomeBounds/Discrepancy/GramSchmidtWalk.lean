module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subgaussian coloring by the Gram–Schmidt walk

We prove the exponential moment bound of Bansal, Dadush, Garg and Lovett for
a walk started at zero, with the constant of Harshaw, Sävje, Spielman and Zhang
(arXiv:1911.03071, Supplement §S3.5). We construct the law by induction on
the number of coordinates still in (−1, 1). The same pivot can survive
several steps, so we keep its two-point moment until it freezes.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace GramSchmidtWalk

/-! ## The moment of a sign with mean x -/

private def moment (x t : ℝ) : ℝ :=
  (1 + x) / 2 * exp t + (1 - x) / 2 * exp (-t)

private def slopeNum (x t : ℝ) : ℝ :=
  (1 + x) / 2 * exp t - (1 - x) / 2 * exp (-t)

private lemma moment_pos {x : ℝ} (hx : |x| ≤ 1) (t : ℝ) : 0 < moment x t := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  unfold moment
  rcases lt_or_eq_of_le hu with h | rfl
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) (exp_pos _).le) (mul_pos (by linarith) (exp_pos _))
  · norm_num
    exact exp_pos _

private lemma moment_zero (x : ℝ) : moment x 0 = 1 := by
  simp only [moment, neg_zero, exp_zero]
  ring

private lemma moment_boundary {x : ℝ} (hx : |x| = 1) (t : ℝ) :
    moment x t = exp (x * t) := by
  rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl <;> norm_num [moment]

private lemma moment_deriv (x t : ℝ) : HasDerivAt (moment x) (slopeNum x t) t := by
  have h := ((Real.hasDerivAt_exp t).const_mul ((1 + x) / 2)).add
    (((hasDerivAt_id' t).neg.exp).const_mul ((1 - x) / 2))
  unfold moment slopeNum
  convert h using 1
  simp only [Pi.neg_apply]
  ring

private lemma slopeNum_deriv (x t : ℝ) : HasDerivAt (slopeNum x) (moment x t) t := by
  have h := ((Real.hasDerivAt_exp t).const_mul ((1 + x) / 2)).sub
    (((hasDerivAt_id' t).neg.exp).const_mul ((1 - x) / 2))
  unfold slopeNum moment
  convert h using 1
  simp only [Pi.neg_apply]
  ring

/-- A decreasing derivative bounds the increment by the tangent at the initial point. -/
private lemma tangent {f g : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (g s) s)
    (hg : Antitone g) (s t : ℝ) : f s - f t ≤ g t * (s - t) := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun u => (hf u).continuousAt
  rcases lt_trichotomy t s with h | rfl | h
  · obtain ⟨u, hu, hder⟩ :=
      exists_hasDerivAt_eq_slope f g h hcont.continuousOn (fun z _ => hf z)
    exact (div_le_iff₀ (sub_pos.mpr h)).mp (hder ▸ hg hu.1.le)
  · simp
  · obtain ⟨u, hu, hder⟩ :=
      exists_hasDerivAt_eq_slope f g h hcont.continuousOn (fun z _ => hf z)
    have hle := (le_div_iff₀ (sub_pos.mpr h)).mp (hder ▸ hg hu.2.le : g t ≤ _)
    linarith

/-- The second derivative of the log moment lies in [0,1]. Hence its derivative
differs from x by at most |t|, and subtracting the quadratic gives a concave function. -/
private lemma log_moment_step {x : ℝ} (hx : |x| ≤ 1) (t d : ℝ) :
    log (moment x (t + d)) - log (moment x t) ≤ x * d + |t| * |d| + d ^ 2 / 2 := by
  let g (s : ℝ) := slopeNum x s / moment x s
  let h (s : ℝ) := (moment x s * moment x s - slopeNum x s * slopeNum x s) / moment x s ^ 2
  have hg (s : ℝ) : HasDerivAt g (h s) s :=
    (slopeNum_deriv x s).div (moment_deriv x s) (moment_pos hx s).ne'
  have gh : Monotone g := by
    apply monotone_of_hasDerivAt_nonneg hg
    intro s
    change 0 ≤ h s
    apply div_nonneg _ (sq_nonneg _)
    have hprod := mul_nonneg
      (mul_nonneg (show 0 ≤ (1 + x) / 2 by linarith [(abs_le.mp hx).1]) (exp_pos s).le)
      (mul_nonneg (show 0 ≤ (1 - x) / 2 by linarith [(abs_le.mp hx).2]) (exp_pos (-s)).le)
    unfold moment slopeNum
    linarith only [hprod]
  have anti : Antitone (fun s => g s - s) := by
    apply antitone_of_hasDerivAt_nonpos (f' := fun s => h s - 1)
      (fun s => (hg s).sub (hasDerivAt_id' s))
    intro s
    change h s - 1 ≤ 0
    rw [sub_nonpos]
    apply (div_le_iff₀ (pow_pos (moment_pos hx s) 2)).mpr
    nlinarith [sq_nonneg (slopeNum x s)]
  have g0 : g 0 = x := by
    simp only [g, moment_zero, slopeNum, neg_zero, exp_zero]
    ring
  have bound : |g t - x| ≤ |t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (show 0 ≤ g t - x by linarith [gh ht])]
      linarith [anti ht]
    · rw [abs_of_nonpos ht, abs_of_nonpos (show g t - x ≤ 0 by linarith [gh ht])]
      linarith [anti ht]
  have hf (s : ℝ) : HasDerivAt (fun y => log (moment x y) - y ^ 2 / 2) (g s - s) s := by
    refine ((moment_deriv x s).log (moment_pos hx s).ne').sub ?_
    convert ((hasDerivAt_id' s).pow 2).div_const 2 using 1
    ring
  have hb : (g t - x) * d ≤ |t| * |d| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)
  have ht := tangent hf anti (t + d) t
  linarith only [ht, hb]

/-! ## Projecting off the remaining coordinates

The part of the pivot already removed has squared norm at most a. The
corresponding part of the test vector has squared norm b, and their inner
product is t. Projecting again adds c, f and d to these three quantities.
-/

private lemma cross_term {a b c f t d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hf : 0 ≤ f)
    (ht : t ^ 2 ≤ a * b) (hd : d ^ 2 ≤ c * f) :
    2 * |t| * |d| ≤ a * f + c * b := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  have h := mul_le_mul ht hd (sq_nonneg _) (mul_nonneg ha hb)
  linarith only [h, sq_nonneg (a * f - c * b)]

private lemma projected_moment {x a b c f t d m n : ℝ}
    (hx : |x| ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hf : 0 ≤ f)
    (ht : t ^ 2 ≤ a * b) (hd : d ^ 2 ≤ c * f) :
    (t + d) ^ 2 ≤ (a + c) * (b + f) ∧
    exp (m - x * (t + d) + (n + (1 - (a + c)) * (b + f)) / 2) * moment x (t + d) ≤
      exp (m - x * t + (n + f + (1 - a) * b) / 2) * moment x t := by
  have hcross := cross_term ha hb hc hf ht hd
  constructor
  · have htd : t * d ≤ |t| * |d| := by rw [← abs_mul]; exact le_abs_self _
    linarith only [htd, hcross, ht, hd]
  · rw [← Real.exp_log (moment_pos hx (t + d)), ← Real.exp_log (moment_pos hx t),
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [log_moment_step hx t d, hcross, hd]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Here m is the current linear statistic. Replacing the pivot contribution
x * t by the moment of a sign of mean x makes the bound affine along a step
that changes m by t times the change in x. -/
private def potential (m x : ℝ) (w θ : E) (t b : ℝ) : ℝ :=
  exp (m - x * t + (‖θ‖ ^ 2 + ‖w‖ ^ 2 * b) / 2) * moment x t

private lemma projection_sq (K : Submodule ℝ E) (w : E) :
    ‖w‖ ^ 2 = ‖K.starProjection w‖ ^ 2 + ‖w - K.starProjection w‖ ^ 2 := by
  rw [← K.starProjection_orthogonal_val, ← K.norm_sq_eq_add_norm_sq_starProjection]

private lemma projection_inner (K : Submodule ℝ E) (w θ : E) :
    ⟪w, θ⟫ = ⟪K.starProjection w, K.starProjection θ⟫ +
      ⟪w - K.starProjection w, θ - K.starProjection θ⟫ := by
  have h₁ := Submodule.starProjection_inner_eq_zero w _ (K.starProjection_apply_mem θ)
  have h₂ := Submodule.starProjection_inner_eq_zero θ _ (K.starProjection_apply_mem w)
  rw [real_inner_comm] at h₂
  rw [inner_sub_right, h₁, sub_zero, inner_sub_left]
  rw [inner_sub_right] at h₂
  linarith only [h₂]

private lemma potential_project (K : Submodule ℝ E) {x t b : ℝ} (m : ℝ) (w θ : E)
    (hw : ‖w‖ ^ 2 ≤ 1) (hx : |x| ≤ 1) (hb : 0 ≤ b)
    (ht : t ^ 2 ≤ (1 - ‖w‖ ^ 2) * b) :
    let d := ⟪w - K.starProjection w, θ - K.starProjection θ⟫
    let b' := b + ‖θ - K.starProjection θ‖ ^ 2
    (t + d) ^ 2 ≤ (1 - ‖K.starProjection w‖ ^ 2) * b' ∧
    potential m x (K.starProjection w) (K.starProjection θ) (t + d) b' ≤
      potential m x w θ t b := by
  have hcs := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (w - K.starProjection w) (θ - K.starProjection θ)) 2
  rw [sq_abs, mul_pow] at hcs
  have h := projected_moment (m := m) (n := ‖K.starProjection θ‖ ^ 2)
    hx (sub_nonneg.mpr hw) hb (sq_nonneg _) (sq_nonneg _) ht hcs
  have he : 1 - ‖w‖ ^ 2 + ‖w - K.starProjection w‖ ^ 2 =
      1 - ‖K.starProjection w‖ ^ 2 := by linarith only [projection_sq K w]
  rw [he, sub_sub_cancel, sub_sub_cancel, ← projection_sq K θ] at h
  exact h

/-! ## A step ends when a coordinate hits the boundary -/

variable {ι : Type*}

private def live (I : Finset ι) (x : ι → ℝ) : Finset ι :=
  I.filter fun i => |x i| < 1

private def move (x u : ι → ℝ) (s : ℝ) (i : ι) : ℝ := x i + s * u i

private def limitStep (x u : ℝ) : ℝ :=
  if 0 < u then (1 - x) / u else (-1 - x) / u

private lemma limitStep_spec {x u : ℝ} (hx : |x| < 1) (hu : u ≠ 0) :
    0 < limitStep x u ∧ |x + limitStep x u * u| = 1 ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ limitStep x u → |x + s * u| ≤ 1 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hx
  rcases lt_or_gt_of_ne hu with h | h
  · rw [limitStep, ite_eq_right h.not_gt]
    refine ⟨div_pos_of_neg_of_neg (by linarith) h, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hu, show x + (-1 - x) = -1 by ring, abs_neg, abs_one]
    · intro s hs hs'
      have he := mul_le_mul_of_nonpos_right hs' h.le
      rw [div_mul_cancel₀ _ hu] at he
      exact abs_le.mpr ⟨by linarith, by linarith [mul_nonpos_of_nonneg_of_nonpos hs h.le]⟩
  · rw [limitStep, ite_eq_left h]
    refine ⟨div_pos (by linarith) h, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hu, show x + (1 - x) = 1 by ring, abs_one]
    · intro s hs hs'
      have he := mul_le_mul_of_nonneg_right hs' h.le
      rw [div_mul_cancel₀ _ hu] at he
      exact abs_le.mpr ⟨by linarith [mul_nonneg hs h.le], by linarith⟩

private lemma endpoint {I : Finset ι} {x u : ι → ℝ} (hx : ∀ i ∈ I, |x i| ≤ 1)
    (hs : ∀ i ∈ I, u i ≠ 0 → |x i| < 1) (hm : ∃ i ∈ I, u i ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ (∀ i ∈ I, |move x u s i| ≤ 1) ∧ live I (move x u s) ⊂ live I x := by
  let M := I.filter fun i => u i ≠ 0
  obtain ⟨i, hi, hui⟩ := hm
  obtain ⟨j, hj, hjmin⟩ := exists_min_image M (fun k => limitStep (x k) (u k))
    ⟨i, mem_filter.mpr ⟨hi, hui⟩⟩
  obtain ⟨hjI, huj⟩ := mem_filter.mp hj
  obtain ⟨hpos, heq, -⟩ := limitStep_spec (hs j hjI huj) huj
  let s := limitStep (x j) (u j)
  refine ⟨s, hpos, ?_, ?_, ?_⟩
  · intro k hk
    by_cases h : u k = 0
    · simpa [move, h] using hx k hk
    exact (limitStep_spec (hs k hk h) h).2.2 s hpos.le (hjmin k (mem_filter.mpr ⟨hk, h⟩))
  · intro k hk
    obtain ⟨hkI, hlt⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hkI, ?_⟩
    by_cases h : u k = 0
    · simpa [move, h] using hlt
    exact hs k hkI h
  · intro h
    have hlt := (mem_filter.mp (h (mem_filter.mpr ⟨hjI, hs j hjI huj⟩))).2
    exact (ne_of_lt hlt) heq

private lemma endpoints {I : Finset ι} {x u : ι → ℝ} (hx : ∀ i ∈ I, |x i| ≤ 1)
    (hs : ∀ i ∈ I, u i ≠ 0 → |x i| < 1) (hm : ∃ i ∈ I, u i ≠ 0) :
    ∃ r s : ℝ, 0 < r ∧ s < 0 ∧
      (∀ i ∈ I, |move x u r i| ≤ 1) ∧ live I (move x u r) ⊂ live I x ∧
      (∀ i ∈ I, |move x u s i| ≤ 1) ∧ live I (move x u s) ⊂ live I x := by
  obtain ⟨r, hr, hxr, hsr⟩ := endpoint hx hs hm
  obtain ⟨s, ht, hxt, hst⟩ := endpoint (u := -u) hx
    (fun i hi h => hs i hi (by simpa using h)) (by simpa using hm)
  have he : move x (-u) s = move x u (-s) := by funext i; simp [move]
  rw [he] at hxt hst
  exact ⟨r, -s, hr, neg_neg_of_pos ht, hxr, hsr, hxt, hst⟩

/-! ## The residual direction and the two possible next states -/

section Direction

variable [DecidableEq ι]

private def remaining (I : Finset ι) (v : ι → E) (x : ι → ℝ) (p : ι) : Submodule ℝ E :=
  Submodule.span ℝ (v '' (↑((live I x).erase p) : Set ι))

/-- A unit change at p is offset by the negative of the projected pivot.
This direction depends only on the vectors and the current state. -/
private lemma direction {I : Finset ι} {x : ι → ℝ} {p : ι}
    (v : ι → E) (w : E) (hp : p ∈ live I x) :
    ∃ u : ι → ℝ, u p = 1 ∧ (∀ i ∈ I, u i ≠ 0 → |x i| < 1) ∧
      ∀ (z : ι → ℝ) (θ : E), (∀ i ∈ (live I x).erase p, z i = ⟪v i, θ⟫) →
        ∑ i ∈ I, u i * z i = z p - ⟪(remaining I v x p).starProjection w, θ⟫ := by
  let K := remaining I v x p
  let S := (live I x).erase p
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ
    (s := S) (v := v)).mp (K.starProjection_apply_mem w)
  let u (i : ι) := if i = p then (1 : ℝ) else if i ∈ S then -c i else 0
  have hup : u p = 1 := by simp [u]
  have hz (i : ι) (hi : i ∉ live I x) : u i = 0 := by
    have hne : i ≠ p := by rintro rfl; exact hi hp
    simp [u, hne, S, hi]
  refine ⟨u, hup, fun i _ hi => (mem_filter.mp (show i ∈ live I x from
    Classical.byContradiction fun h => hi (hz i h))).2, ?_⟩
  intro z θ hθ
  have hsub : live I x ⊆ I := filter_subset _ _
  have he : ∑ i ∈ live I x, u i * z i = ∑ i ∈ I, u i * z i :=
    sum_subset hsub (fun i _ hi => by rw [hz i hi, zero_mul])
  have hsum : ∑ i ∈ S, u i * z i = -⟪K.starProjection w, θ⟫ := by
    rw [← hc, sum_inner, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [show u i = -c i by simp [u, (mem_erase.mp hi).1, hi], hθ i hi,
      real_inner_smul_left, neg_mul]
  rw [← he, ← add_sum_erase _ _ hp, hup, one_mul, hsum]
  exact (sub_eq_add_neg _ _).symm

end Direction

private lemma step_mean {I : Finset ι} {z u : ι → ℝ} {t : ℝ}
    (hu : ∑ i ∈ I, u i * z i = t) (x : ι → ℝ) (s : ℝ) :
    ∑ i ∈ I, move x u s i * z i = (∑ i ∈ I, x i * z i) + s * t := by
  simp only [move, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hu]

private lemma weights {r s : ℝ} (hr : 0 < r) (hs : s < 0) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ α * r + β * s = 0 := by
  have h : 0 < r - s := by linarith
  refine ⟨-s / (r - s), r / (r - s), div_nonneg (neg_nonneg.mpr hs.le) h.le,
    div_nonneg hr.le h.le, ?_, ?_⟩
  · rw [← add_div, show -s + r = r - s by ring, div_self h.ne']
  · field_simp
    ring

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private lemma potential_average {α β r s : ℝ} (hm : α + β = 1) (hz : α * r + β * s = 0)
    (m x : ℝ) (w θ : E) (t b : ℝ) :
    α * potential (m + r * t) (x + r) w θ t b +
    β * potential (m + s * t) (x + s) w θ t b = potential m x w θ t b := by
  have h (u : ℝ) : m + u * t - (x + u) * t = m - x * t := by ring
  unfold potential
  rw [h, h]
  have hmean : α * moment (x + r) t + β * moment (x + s) t = moment x t := by
    calc
      _ = (α + β) * moment x t + (α * r + β * s) * ((exp t - exp (-t)) / 2) := by
        unfold moment
        ring
      _ = _ := by rw [hm, hz, one_mul, zero_mul, add_zero]
  rw [mul_left_comm α, mul_left_comm β, ← mul_add, hmean]

/-! ## Backward induction

The left side always tests the final signs on the original set I. The test
coefficients on frozen indices are arbitrary. On live indices they come from
θ, except that the pivot has coefficient ⟪w, θ⟫ + t. Initially w is the pivot
vector and t = b = 0. The law must work simultaneously for all these tests.
-/

variable [Fintype ι] [DecidableEq ι]

private def mgf (I : Finset ι) (μ : (ι → Bool) → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ e, μ e * exp (∑ i ∈ I, (if e i then (1 : ℝ) else -1) * z i)

private def rounds (I : Finset ι) (v : ι → E) (x : ι → ℝ) : Prop :=
  ∃ μ : (ι → Bool) → ℝ, (∀ e, 0 ≤ μ e) ∧ (∑ e, μ e) = 1 ∧
    ∀ (z : ι → ℝ) (θ : E), (∀ i ∈ live I x, z i = ⟪v i, θ⟫) →
      mgf I μ z ≤ exp ((∑ i ∈ I, x i * z i) + ‖θ‖ ^ 2 / 2)

private def pivotLaw (I : Finset ι) (v : ι → E) (x : ι → ℝ) (p : ι) (w : E) : Prop :=
  ∃ μ : (ι → Bool) → ℝ, (∀ e, 0 ≤ μ e) ∧ (∑ e, μ e) = 1 ∧
    ∀ (z : ι → ℝ) (θ : E) (t b : ℝ), 0 ≤ b → t ^ 2 ≤ (1 - ‖w‖ ^ 2) * b →
      z p = ⟪w, θ⟫ + t → (∀ i ∈ (live I x).erase p, z i = ⟪v i, θ⟫) →
      mgf I μ z ≤ potential (∑ i ∈ I, x i * z i) (x p) w θ t b

private lemma mix_mgf (I : Finset ι) (μ ν : (ι → Bool) → ℝ) (α β : ℝ) (z : ι → ℝ) :
    mgf I (fun e => α * μ e + β * ν e) z = α * mgf I μ z + β * mgf I ν z := by
  simp only [mgf, add_mul, mul_assoc, sum_add_distrib, mul_sum]

/-- Project onto the span of the other live vectors before taking either branch.
Both children use the same projected pivot. If a different coordinate freezes,
the next step projects again onto the smaller span. -/
private lemma pivot_step {I : Finset ι} {v : ι → E} {x : ι → ℝ} {p : ι} {w : E}
    (hx : ∀ i ∈ I, |x i| ≤ 1) (hp : p ∈ live I x) (hw : ‖w‖ ^ 2 ≤ 1)
    (ih : ∀ y : ι → ℝ, (∀ i ∈ I, |y i| ≤ 1) → live I y ⊂ live I x →
      ∀ w' : E, ‖w'‖ ^ 2 ≤ 1 → pivotLaw I v y p w') : pivotLaw I v x p w := by
  have hpI := (mem_filter.mp hp).1
  let K := remaining I v x p
  let w' := K.starProjection w
  have hw' : ‖w'‖ ^ 2 ≤ 1 := by
    dsimp only [w']
    linarith only [hw, projection_sq K w, sq_nonneg ‖w - K.starProjection w‖]
  obtain ⟨u, hup, hu, hdir⟩ := direction v w hp
  obtain ⟨r, s, hr, hs, hxr, hsr, hxs, hss⟩ := endpoints hx hu
    ⟨p, hpI, by rw [hup]; exact one_ne_zero⟩
  obtain ⟨α, β, ha, hb, hmass, hmean⟩ := weights hr hs
  obtain ⟨μ, hμ, hm, h₁⟩ := ih _ hxr hsr w' hw'
  obtain ⟨ν, hν, hn, h₂⟩ := ih _ hxs hss w' hw'
  refine ⟨fun e => α * μ e + β * ν e,
    fun e => add_nonneg (mul_nonneg ha (hμ e)) (mul_nonneg hb (hν e)), ?_, ?_⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hm, hn, mul_one, mul_one, hmass]
  intro z θ t b hb₀ ht hzp hz
  let θ' := K.starProjection θ
  let t' := t + ⟪w - w', θ - θ'⟫
  let b' := b + ‖θ - θ'‖ ^ 2
  let m := ∑ i ∈ I, x i * z i
  obtain ⟨ht', hpot⟩ := potential_project K m w θ hw (hx p hpI) hb₀ ht
  have hb' : 0 ≤ b' := add_nonneg hb₀ (sq_nonneg _)
  have hzp' : z p = ⟪w', θ'⟫ + t' := by
    rw [hzp, projection_inner K w θ]
    dsimp only [t', w', θ']
    ring
  have hz' (y : ι → ℝ) (hy : live I y ⊂ live I x) :
      ∀ i ∈ (live I y).erase p, z i = ⟪v i, θ'⟫ := by
    intro i hi
    have hi' := erase_subset_erase p hy.1 hi
    have hv : v i ∈ K := Submodule.subset_span ⟨i, hi', rfl⟩
    have he := Submodule.starProjection_inner_eq_zero θ _ hv
    rw [real_inner_comm, inner_sub_right, sub_eq_zero] at he
    exact (hz i hi').trans he
  have hdir' : ∑ i ∈ I, u i * z i = t' := by
    rw [hdir z θ hz, hzp, projection_inner K w θ]
    have he := Submodule.starProjection_inner_eq_zero θ _ (K.starProjection_apply_mem w)
    rw [real_inner_comm, inner_sub_right, sub_eq_zero] at he
    change ⟪w', θ'⟫ + ⟪w - w', θ - θ'⟫ + t - ⟪w', θ⟫ = t'
    change ⟪w', θ⟫ = ⟪w', θ'⟫ at he
    rw [he]
    dsimp only [t']
    ring
  have hm₁ := h₁ z θ' t' b' hb' ht' hzp' (hz' _ hsr)
  have hm₂ := h₂ z θ' t' b' hb' ht' hzp' (hz' _ hss)
  have hap (a : ℝ) : move x u a p = x p + a := by simp [move, hup]
  rw [step_mean hdir', hap] at hm₁ hm₂
  rw [mix_mgf]
  exact (add_le_add (mul_le_mul_of_nonneg_left hm₁ ha)
    (mul_le_mul_of_nonneg_left hm₂ hb)).trans
      ((potential_average hmass hmean m (x p) w' θ' t' b').le.trans hpot)

omit [FiniteDimensional ℝ E] in
private lemma start_pivot {I : Finset ι} {v : ι → E} {x : ι → ℝ} {p : ι}
    (hp : p ∈ live I x) (h : pivotLaw I v x p (v p)) : rounds I v x := by
  obtain ⟨μ, hμ, hm, hmg⟩ := h
  refine ⟨μ, hμ, hm, fun z θ hz => ?_⟩
  simpa only [potential, moment_zero, mul_zero, sub_zero, add_zero, mul_one] using
    hmg z θ 0 0 le_rfl (by simp) (by rw [add_zero, hz p hp])
      (fun i hi => hz i (mem_of_mem_erase hi))

omit [FiniteDimensional ℝ E] in
private lemma frozen_pivot {I : Finset ι} {v : ι → E} {x : ι → ℝ} {p : ι}
    (hp : |x p| = 1) (h : rounds I v x) (w : E) : pivotLaw I v x p w := by
  obtain ⟨μ, hμ, hm, hmg⟩ := h
  refine ⟨μ, hμ, hm, ?_⟩
  intro z θ t b hb _ _ hz
  have he : p ∉ live I x := fun h => (mem_filter.mp h).2.ne hp
  rw [erase_eq_of_notMem he] at hz
  apply (hmg z θ hz).trans
  rw [potential, moment_boundary hp, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_nonneg (sq_nonneg ‖w‖) hb]

omit [FiniteDimensional ℝ E] in
private lemma terminal {I : Finset ι} {x : ι → ℝ} (v : ι → E)
    (hx : ∀ i ∈ I, |x i| ≤ 1) (h : ¬(live I x).Nonempty) : rounds I v x := by
  classical
  let e : ι → Bool := fun i => decide (x i = 1)
  have he (i : ι) (hi : i ∈ I) : (if e i then (1 : ℝ) else -1) = x i := by
    have hb := (hx i hi).eq_or_lt.resolve_right fun hlt => h ⟨i, mem_filter.mpr ⟨hi, hlt⟩⟩
    rcases eq_or_eq_neg_of_abs_eq hb with h₁ | h₁ <;> norm_num [e, h₁]
  refine ⟨fun f => if f = e then 1 else 0, fun f => by by_cases hf : f = e <;> simp [hf],
    by simp, ?_⟩
  intro z θ _
  simp only [mgf, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  apply Real.exp_le_exp.mpr
  have heq := sum_congr (s₁ := I) (s₂ := I) rfl (fun i hi => congrArg (· * z i) (he i hi))
  simp only [ite_mul, one_mul] at heq
  rw [heq]
  exact le_add_of_nonneg_right (by positivity)

private lemma walk {I : Finset ι} {v : ι → E}
    (hv : ∀ i ∈ I, ‖v i‖ ^ 2 ≤ 1) (x : ι → ℝ) (hx : ∀ i ∈ I, |x i| ≤ 1) :
    rounds I v x ∧ ∀ p ∈ I, ∀ w : E, ‖w‖ ^ 2 ≤ 1 → pivotLaw I v x p w := by
  have active (p : ι) (hp : p ∈ live I x) (w : E) (hw : ‖w‖ ^ 2 ≤ 1) :
      pivotLaw I v x p w := by
    refine pivot_step hx hp hw ?_
    intro y hy hsub
    exact (walk hv y hy).2 p (mem_filter.mp hp).1
  have h : rounds I v x := by
    by_cases ha : (live I x).Nonempty
    · obtain ⟨p, hp⟩ := ha
      exact start_pivot hp (active p hp (v p) (hv p (mem_filter.mp hp).1))
    exact terminal v hx ha
  refine ⟨h, fun p hp w hw => ?_⟩
  rcases (hx p hp).eq_or_lt with he | hl
  · exact frozen_pivot he h w
  · exact active p (mem_filter.mpr ⟨hp, hl⟩) w hw
termination_by (live I x).card
decreasing_by exact card_lt_card hsub

/-- One distribution on signs gives the variance-one subgaussian bound in
every direction, for any finite family of vectors in the closed unit ball. -/
public theorem subgaussian_coloring (I : Finset ι) (v : ι → E)
    (hv : ∀ i ∈ I, ‖v i‖ ≤ 1) :
    ∃ μ : (ι → Bool) → ℝ, (∀ e, 0 ≤ μ e) ∧ (∑ e, μ e) = 1 ∧
      ∀ θ : E, (∑ e, μ e * Real.exp
        ⟪∑ i ∈ I, (if e i then (1 : ℝ) else -1) • v i, θ⟫) ≤
          Real.exp (‖θ‖ ^ 2 / 2) := by
  have hv' (i : ι) (hi : i ∈ I) : ‖v i‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hv i hi) 2
  obtain ⟨μ, hμ, hm, hmg⟩ := (walk hv' (fun _ => 0) (by simp)).1
  refine ⟨μ, hμ, hm, fun θ => ?_⟩
  simpa only [mgf, sum_inner, real_inner_smul_left, zero_mul, sum_const_zero, zero_add] using
    hmg (fun i => ⟪v i, θ⟫) θ (fun _ _ => rfl)

/-! ## Two auxiliary coordinates and vectors of norm at most two -/

private def augment (z : ι → ℝ) (p q : ℝ) : EuclideanSpace ℝ (Option (Option ι)) :=
  WithLp.toLp 2 fun
    | none => q
    | some none => p
    | some (some i) => z i

omit [DecidableEq ι] in
private lemma augment_inner (a z : ι → ℝ) (u v p q : ℝ) :
    ⟪augment a u v, augment z p q⟫ = (∑ j, a j * z j) + u * p + v * q := by
  rw [PiLp.inner_apply, Fintype.sum_option, Fintype.sum_option]
  simp only [Real.inner_apply, augment, WithLp.ofLp_toLp]
  ring

omit [DecidableEq ι] in
private lemma augment_sq (z : ι → ℝ) (p q : ℝ) :
    ‖augment z p q‖ ^ 2 = (∑ j, (z j) ^ 2) + p ^ 2 + q ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, augment_inner]
  simp only [sq]

/-- The moment bound in the form used by BalancingAct.Discrepancy.GramSchmidt14.
Halving each vector and doubling the test direction gives the constant G = 2. -/
public theorem gramSchmidt14 (I : Finset ι) (a : ι → ι → ℝ) (u v : ι → ℝ)
    (h : ∀ i ∈ I, (∑ j, (a i j)^2) + (u i)^2 + (v i)^2 ≤ 4) :
    ∃ μ : (ι → Bool) → ℝ, (∀ e, 0 ≤ μ e) ∧ (∑ e, μ e) = 1 ∧
      ∀ (z : ι → ℝ) (p q : ℝ), (∑ e, μ e * Real.exp
        (∑ i ∈ I, (if e i then (1 : ℝ) else -1) *
          ((∑ j, a i j * z j) + u i * p + v i * q))) ≤
            Real.exp (2 * ((∑ j, (z j)^2) + p^2 + q^2)) := by
  let w (i : ι) := (1 / 2 : ℝ) • augment (a i) (u i) (v i)
  have hw (i : ι) (hi : i ∈ I) : ‖w i‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    unfold w
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, augment_sq]
    linarith only [h i hi]
  obtain ⟨μ, hμ, hm, hmg⟩ := subgaussian_coloring I w hw
  refine ⟨μ, hμ, hm, fun z p q => ?_⟩
  have he (e : ι → Bool) :
      ⟪∑ i ∈ I, (if e i then (1 : ℝ) else -1) • w i, (2 : ℝ) • augment z p q⟫ =
      ∑ i ∈ I, (if e i then (1 : ℝ) else -1) *
        ((∑ j, a i j * z j) + u i * p + v i * q) := by
    rw [sum_inner]
    apply sum_congr rfl
    intro i _
    unfold w
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      augment_inner]
    ring
  have hn : ‖(2 : ℝ) • augment z p q‖ ^ 2 / 2 =
      2 * ((∑ j, (z j)^2) + p^2 + q^2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, augment_sq]
    ring
  simpa only [he, hn] using hmg ((2 : ℝ) • augment z p q)

end GramSchmidtWalk
