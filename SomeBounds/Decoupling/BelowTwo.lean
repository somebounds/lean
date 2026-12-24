module

public import SomeBounds.Decoupling.CanonicalRows

/-!
# Sign polynomials below order two

A fixed fraction of the signs attain half the root mean square.
Consequently, even a small positive moment controls the square function.
-/
open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.LowSigns
open Rows Rows.Canonical SomeBounds.Decoupling.FiniteOrder

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {H : K → (J → I → E) → ℝ} {a : Finset K} {p r L : ℝ}

local instance (priority := high) pairEquality (A B : Type*) : DecidableEq (A × B) :=
  Classical.decEq _

def distinct (a : Finset K) (d : J → K → I) :=
  ∀ k ∈ a, ∀ l ∈ a, k ≠ l → ∃ j, d j k ≠ d j l

def loss (m : ℕ) (p : ℝ) := 2^p / (9 / (16 * (9:ℝ)^m))

lemma loss_pos (m : ℕ) (p : ℝ) : 0 < loss m p := by unfold loss; positivity

lemma sign_lower (hp : 0 < p) (V : K → ℝ) (hd : distinct a d) :
    (∑ k ∈ a, V k ^ 2)^(p/2) ≤ loss (Fintype.card J) p * 𝔼 e, |poly d a V e|^p := by
  let f := poly d a V
  have he : second f = ∑ k ∈ a, V k ^ 2 := square_poly d a V hd
  rw [← he]
  have hm : 0 ≤ 𝔼 e, |f e|^p := expect_nonneg fun _ _ => by positivity
  rcases (second_nn f).eq_or_lt with hz|hz
  · rw [← hz,Real.zero_rpow (by positivity)]
    exact mul_nonneg (loss_pos _ _).le hm
  let t := Real.sqrt (second f) / 2
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 := mul_le_mul_of_nonneg_left (bonami_lower f (degree d a V) hz)
    (Real.rpow_nonneg ht p)
  have h2 : t^p * (𝔼 e, hit t |f e|) ≤ 𝔼 e, |f e|^p := by
    rw [mul_expect]
    refine expect_le_expect fun e _ => ?_
    unfold hit
    split
    · rename_i ha
      rw [mul_one]
      exact Real.rpow_le_rpow ht ha.le hp.le
    rw [mul_zero]
    positivity
  have h3 := h1.trans h2
  have heq : (second f)^(p/2) = 2^p * t^p := by
    rw [← Real.mul_rpow (by norm_num) ht,show 2*t = Real.sqrt (second f) by unfold t;ring,
      Real.sqrt_eq_rpow,← Real.rpow_mul hz.le]
    congr 1
    ring
  rw [heq,loss,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

lemma sign_upper (hp : 0 < p) (hp2 : p ≤ 2) (V : K → ℝ) (hd : distinct a d) :
    (𝔼 e, |poly d a V e|^p) ≤ (∑ k ∈ a, V k ^ 2)^(p/2) := by
  let f := poly d a V
  have he : second f = ∑ k ∈ a, V k ^ 2 := square_poly d a V hd
  rw [← he,← inv_div]
  have hm : 0 ≤ 𝔼 e, |f e|^p := expect_nonneg fun _ _ => by positivity
  refine (Real.le_rpow_inv_iff_of_pos hm (second_nn f) (by positivity : 0 < 2/p)).mpr ?_
  have hu := convex_power ((one_le_div hp).mpr hp2) (fun e => |f e|^p)
    (fun _ => by positivity)
  have eq (e) : (|f e|^p)^(2/p) = f e ^ 2 := by
    rw [← Real.rpow_mul (abs_nonneg _),mul_div_cancel₀ _ hp.ne', Real.rpow_two,sq_abs]
  simp only [eq] at hu
  exact hu

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma squared {G : K → (J → I → E) → ℝ} (hp : 0 < p)
    (hm : ∀ k, Measurable (G k)) (hi : ∀ k, MemLp (G k) (ENNReal.ofReal p) (law ν))
    (hx : ∀ k x y, (∀ j, x j (d j k) = y j (d j k)) → G k x = G k y) :
    Rows.Array ν d (p/2) (squares G) := by
  refine ⟨fun _ _ => sq_nonneg _,fun k => (hm k).pow_const (2:ℕ),?_,
    fun k x y he => congrArg (fun z : ℝ => z^2) (hx k x y he)⟩
  intro k
  have hq : 0 < p/2 := by positivity
  refine (integrable_norm_rpow_iff ((hm k).pow_const (2:ℕ)).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp ?_
  have h := (hi k).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  simpa only [Real.norm_of_nonneg (sq_nonneg _),ENNReal.toReal_ofReal hq.le,half_power,
    ENNReal.toReal_ofReal hp.le,Real.norm_eq_abs] using h

lemma square_lower (h : Centered ν d p H) (hp : 1 ≤ p) (hd : distinct a d) :
    squareCost ν p a H ≤ loss (Fintype.card J) p *
      (((2:ℝ)^(Fintype.card J))^p * energy ν p (row a H)) := by
  have hp0 := zero_lt_one.trans_le hp
  have hs := squared hp0 h.meas h.lp h.uses
  have hS := int_power (row_nn hs.nn a) (show 0 ≤ p/2 by positivity) (hs.row_lp a)
  let V := fun e => row a (signed d e H)
  have hV (e) : Integrable (fun x => |V e x|^p) (law ν) := (h.signs e).power_int hp a
  have hle : squareCost ν p a H ≤ loss (Fintype.card J) p * 𝔼 e, energy ν p (V e) := by
    unfold energy
    rw [← expectation hV,← integral_const_mul]
    exact integral_mono hS ((expectation_int hV).const_mul _) fun x =>
      sign_lower hp0 (fun k => H k x) hd
  have he := expect_le_expect (s := univ)
    (fun (e : J × I → Bool) _ => h.change_signs hp a e)
  rw [Fintype.expect_const] at he
  exact hle.trans (mul_le_mul_of_nonneg_left he (loss_pos _ _).le)

end SomeBounds.Decoupling.LargeTerms.LowSigns
end
