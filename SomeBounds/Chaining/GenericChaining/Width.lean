import Mathlib
import SomeBounds.Gaussian.GaussianComparison
import SomeBounds.Gaussian.GaussianStein.Mollification

/-!
# Gaussian width

The support function of a bounded set is Lipschitz even when the set
is neither closed nor measurable. On a finite range we also give its coordinate
formula for use with the rectangular Sudakov–Fernique inequality.
-/

noncomputable section
open MeasureTheory ProbabilityTheory FoML.ToMathlib
open scoped RealInnerProductSpace

namespace GenericChaining

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {S T : Set (V d)}

def setRad (T : Set (V d)) : ℝ := sSup ((fun x ↦ ‖x‖) '' T)

def support (T : Set (V d)) (g : V d) : ℝ := sSup ((fun x ↦ ⟪g, x⟫) '' T)

def gaussWidth (T : Set (V d)) : ℝ :=
  ∫ g, support T g ∂stdGaussian (V d)

theorem norm_le_setRad (hT : Bornology.IsBounded T) {x : V d} (hx : x ∈ T) :
    ‖x‖ ≤ setRad T := by
  obtain ⟨R, hR⟩ := hT.exists_norm_le
  exact le_csSup ⟨R, by rintro _ ⟨y, hy, rfl⟩; exact hR y hy⟩ ⟨x, hx, rfl⟩

theorem inner_le_support (hT : Bornology.IsBounded T) {x : V d} (hx : x ∈ T) (g : V d) :
    ⟪g, x⟫ ≤ support T g := by
  refine le_csSup ⟨‖g‖ * setRad T, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (real_inner_le_norm g y).trans
    (mul_le_mul_of_nonneg_left (norm_le_setRad hT hy) (norm_nonneg _))

theorem support_le (hT : T.Nonempty) {g : V d} {b : ℝ}
    (h : ∀ x ∈ T, ⟪g, x⟫ ≤ b) : support T g ≤ b := by
  apply csSup_le (hT.image _)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem support_lipschitz (hne : T.Nonempty) (hT : Bornology.IsBounded T) :
    LipschitzWith (setRad T).toNNReal (support T) := by
  have hR := (norm_nonneg _).trans (norm_le_setRad hT hne.choose_spec)
  have aux (g h : V d) : support T g ≤ support T h + setRad T * dist g h := by
    apply support_le hne
    intro x hx
    rw [dist_eq_norm, mul_comm (setRad T)]
    have h₁ := (real_inner_le_norm (g - h) x).trans
      (mul_le_mul_of_nonneg_left (norm_le_setRad hT hx) (norm_nonneg _))
    rw [inner_sub_left] at h₁
    linarith [inner_le_support hT hx h]
  refine LipschitzWith.of_dist_le_mul fun g h => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ hR, abs_le]
  have := aux h g
  rw [dist_comm h g] at this
  constructor <;> linarith [aux g h]

theorem integrable_support (hne : T.Nonempty) (hT : Bornology.IsBounded T) :
    Integrable (support T) (stdGaussian (V d)) := by
  have hl := support_lipschitz hne hT
  have hi : Integrable (fun g : V d => g) (stdGaussian (V d)) := IsGaussian.integrable_id
  refine (hi.norm.const_mul (↑(setRad T).toNNReal : ℝ)).mono'
    hl.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  have h0 : support T 0 = 0 := by simp [support, hne.image_const]
  simpa only [h0, dist_zero_right] using hl.dist_le_mul g 0

theorem gaussWidth_mono (hne : S.Nonempty) (h : S ⊆ T) (hT : Bornology.IsBounded T) :
    gaussWidth S ≤ gaussWidth T :=
  integral_mono (integrable_support hne (hT.subset h))
    (integrable_support (hne.mono h) hT)
    (fun g => support_le hne fun _ hx => inner_le_support hT (h hx) g)

theorem gaussWidth_singleton (x : V d) : gaussWidth {x} = 0 := by
  simp only [gaussWidth, support, Set.image_singleton, csSup_singleton, real_inner_comm x]
  exact integral_strongDual_stdGaussian (innerSL ℝ x)

theorem gaussWidth_nonneg (hne : T.Nonempty) (hT : Bornology.IsBounded T) :
    0 ≤ gaussWidth T := by
  obtain ⟨x, hx⟩ := hne
  rw [← gaussWidth_singleton x]
  exact gaussWidth_mono (Set.singleton_nonempty _) (Set.singleton_subset_iff.mpr hx) hT

theorem gaussWidth_sub (hne : T.Nonempty) (hT : Bornology.IsBounded T) (a : V d) :
    gaussWidth ((fun x => x - a) '' T) = gaussWidth T := by
  have hb : Bornology.IsBounded ((fun x => x - a) '' T) := by
    obtain ⟨R, hR⟩ := hT.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖a‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hR x hx) le_rfl)
  have eq (g : V d) : support ((fun x => x - a) '' T) g = support T g - ⟪a, g⟫ := by
    rw [real_inner_comm g a]
    apply le_antisymm
    · apply support_le (hne.image _)
      rintro _ ⟨x, hx, rfl⟩
      rw [inner_sub_right]
      exact sub_le_sub (inner_le_support hT hx g) le_rfl
    · rw [sub_le_iff_le_add]
      apply support_le hne
      intro x hx
      have := inner_le_support hb (Set.mem_image_of_mem _ hx) g
      rw [inner_sub_right] at this
      exact sub_le_iff_le_add.mp this
  have hi : Integrable (fun g : V d => ⟪a, g⟫) (stdGaussian (V d)) :=
    (innerSL ℝ a).integrable_comp IsGaussian.integrable_id
  unfold gaussWidth
  simp_rw [eq]
  rw [integral_sub (integrable_support hne hT) hi,
    show (∫ g : V d, ⟪a, g⟫ ∂stdGaussian _) = 0 from
      integral_strongDual_stdGaussian (innerSL ℝ a), sub_zero]

/-- The row dot products have exactly the process law used in the definition of width. -/
theorem gaussWidth_range {ι : Type*} (x : ι → V d) :
    gaussWidth (Set.range x) =
      ∫ g, ⨆ i, ∑ j, x i j * g j ∂stdGaussianPi d := by
  unfold gaussWidth
  have mp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) (stdGaussianPi d)
      (stdGaussian (V d)) :=
    ⟨(MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable, GaussianStein.map_stdGaussianPi d⟩
  rw [← mp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  congr 1
  ext g
  simp [support, ← Set.range_comp, Function.comp_def, iSup, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct]

theorem sum_sq_sub (x y : V d) :
    ∑ i, (x i - y i) ^ 2 = dist x y ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  rfl

end GenericChaining
