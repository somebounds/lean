module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A two-sample probability bound

Suppose a point of A cannot belong to a triangle of good pairs.
Then two independent draws form a bad pair with probability at least
half the mass of A.
-/
open MeasureTheory
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.Triangle

variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
  {A : Set S} {D : Set (S × S)}

def edge (D : Set (S × S)) (x y : S) : ℝ := D.indicator 1 (x,y)

def chance (D : Set (S × S)) (x : S) := ∫ y, edge D x y ∂μ

lemma edge_int (hd : MeasurableSet D) (x : S) : Integrable (edge D x) μ := by
  let B := (fun y => (x,y)) ⁻¹' D
  have he : edge D x = B.indicator (fun _ => (1:ℝ)) := by
    funext y
    simp [edge,Set.indicator,B]
  rw [he]
  exact (integrable_const _).indicator (hd.preimage measurable_prodMk_left)

omit [IsProbabilityMeasure μ] in
lemma chance_nn (D : Set (S × S)) (x : S) : 0 ≤ chance μ D x :=
  integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma chance_int (hd : MeasurableSet D) : Integrable (chance μ D) μ :=
  ((integrable_const (1:ℝ) (μ := μ.prod μ)).indicator hd).integral_prod_left

lemma complement (hd : MeasurableSet D)
    (ht : ∀ x ∈ A, ∀ y z, (x,y) ∉ D → (x,z) ∉ D → (y,z) ∈ D)
    {x y : S} (hx : x ∈ A) (hy : (x,y) ∉ D) :
    1 - chance μ D x ≤ chance μ D y := by
  have he : (∫ _ : S, (1:ℝ) ∂μ) ≤ ∫ z, edge D x z + edge D y z ∂μ := by
    apply integral_mono (integrable_const _) ((edge_int μ hd x).add (edge_int μ hd y))
    intro z
    change 1 ≤ edge D x z + edge D y z
    by_cases h : (x,z) ∈ D
    · have hxz : edge D x z = 1 := Set.indicator_of_mem h _
      rw [hxz]
      exact le_add_of_nonneg_right (show 0 ≤ edge D y z from
        Set.indicator_nonneg (fun _ _ => (zero_le_one : (0:ℝ) ≤ 1)) _)
    simp [edge,h,ht x hx y z hy h]
  rw [integral_const,probReal_univ,one_smul,integral_add (edge_int μ hd x) (edge_int μ hd y)] at he
  exact sub_le_iff_le_add'.mpr he

lemma lower (ha : MeasurableSet A) (hd : MeasurableSet D)
    (ht : ∀ x ∈ A, ∀ y z, (x,y) ∉ D → (x,z) ∉ D → (y,z) ∈ D)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ y ∈ A, c ≤ chance μ D y) {x : S} (hx : x ∈ A) :
    c * μ.real A + (1-chance μ D x-c) * (1-chance μ D x) ≤ ∫ y, chance μ D y ∂μ := by
  let b := 1-chance μ D x-c
  have hu : (∫ y, A.indicator (fun _ => c) y + b * (1-edge D x y) ∂μ) ≤
      ∫ y, chance μ D y ∂μ := by
    refine integral_mono (((integrable_const _).indicator ha).add
      (((integrable_const _).sub (edge_int μ hd x)).const_mul b)) (chance_int μ hd) ?_
    intro y
    by_cases he : (x,y) ∈ D
    · simp only [edge,Set.indicator_of_mem he,Pi.one_apply,sub_self,mul_zero,add_zero]
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy]
        exact hc y hy
      rw [Set.indicator_of_notMem hy]
      exact chance_nn _ _ _
    have h1 := complement μ hd ht hx he
    simp only [edge,Set.indicator_of_notMem he,sub_zero,mul_one]
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      unfold b
      linarith
    rw [Set.indicator_of_notMem hy,zero_add]
    exact (sub_le_self _ hc0).trans h1
  have hbi : Integrable (fun y => b * (1-edge D x y)) μ :=
    ((integrable_const (1:ℝ)).sub (edge_int μ hd x)).const_mul b
  rw [integral_add ((integrable_const c).indicator ha) hbi,
    integral_indicator_const c ha,smul_eq_mul,mul_comm _ c,integral_const_mul,
    integral_sub (integrable_const (1:ℝ)) (edge_int μ hd x),integral_const,probReal_univ,
    one_smul] at hu
  exact hu

theorem real_bound (ha : MeasurableSet A) (hd : MeasurableSet D)
    (ht : ∀ x ∈ A, ∀ y z, (x,y) ∉ D → (x,z) ∉ D → (y,z) ∈ D) :
    μ.real A ≤ 2 * (μ.prod μ).real D := by
  have he : (μ.prod μ).real D = ∫ x, chance μ D x ∂μ := by
    rw [← integral_indicator_one hd]
    exact integral_prod _ ((integrable_const (1:ℝ)).indicator hd)
  rw [he]
  let B := chance μ D '' A
  let c := sInf B
  have hn (b) (hb : b ∈ B) : 0 ≤ b := by
    obtain ⟨y,_,rfl⟩ := hb
    exact chance_nn _ _ _
  have hc (x) (hx : x ∈ A) : c ≤ chance μ D x :=
    csInf_le (show BddBelow B from ⟨0,hn⟩) ⟨x,hx,rfl⟩
  by_cases h : ∀ x ∈ A, 1/2 ≤ chance μ D x
  · have hu : (∫ x, A.indicator (fun _ => (1:ℝ)/2) x ∂μ) ≤ ∫ x, chance μ D x ∂μ := by
      refine integral_mono ((integrable_const _).indicator ha) (chance_int μ hd) fun x => ?_
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        exact h x hx
      rw [Set.indicator_of_notMem hx]
      exact chance_nn _ _ _
    rw [integral_indicator_const _ ha,smul_eq_mul] at hu
    linarith
  push Not at h
  obtain ⟨u,hu,hu'⟩ := h
  have hB : B.Nonempty := ⟨_,u,hu,rfl⟩
  have hc0 : 0 ≤ c := le_csInf hB hn
  have hc1 : c < 1/2 := (hc u hu).trans_lt hu'
  by_contra! hbad
  let z := μ.real A - 2 * ∫ y, chance μ D y ∂μ
  have hz : 0 < z := sub_pos.mpr hbad
  have hgt : c < min (1/2) (c+z) := lt_min hc1 (lt_add_of_pos_right _ hz)
  obtain ⟨b,hb,hb'⟩ := exists_lt_of_csInf_lt hB hgt
  obtain ⟨x,hx,rfl⟩ := hb
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hb'
  have h3 := lower μ ha hd ht hc0 hc hx
  have h4 : 0 ≤ 1-chance μ D x-c := by linarith
  have h5 := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-chance μ D x by linarith) h4
  have h6 := mul_le_mul_of_nonneg_right (show μ.real A ≤ 1 from measureReal_le_one)
    (show 0 ≤ 1/2-c by linarith)
  unfold z at h2
  linarith only [h2,h3,h5,h6]

theorem bound (ha : MeasurableSet A) (hd : MeasurableSet D)
    (ht : ∀ x ∈ A, ∀ y z, (x,y) ∉ D → (x,z) ∉ D → (y,z) ∈ D) :
    μ A ≤ 2 * (μ.prod μ) D := by
  have he := real_bound μ ha hd ht
  have hf : 2 * (μ.prod μ) D ≠ ∞ := ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hf).mp
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,Measure.real] using he

end SomeBounds.Decoupling.Triangle
end
