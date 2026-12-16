import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory InnerProductSpace TopologicalSpace

namespace MeasurableFeatureMap

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Distances in the range of the feature map use only its measurable
two-point inner product. Open balls there generate its Borel sets. -/
theorem measurable_of_kernel (k : X → H)
    (hm : Measurable (fun xy : X × X => inner ℝ (k xy.1) (k xy.2))) : Measurable k := by
  let Y := Set.range k
  let F : X → Y := fun x => ⟨k x, x, rfl⟩
  let balls : Set (Set Y) := {U | ∃ y : Y, ∃ r : ℝ, U = Metric.ball y r}
  have hb : IsTopologicalBasis balls := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨y,r,rfl⟩
      exact Metric.isOpen_ball
    · intro y U hy hU
      obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU y hy
      exact ⟨_, ⟨y,r,rfl⟩, Metric.mem_ball_self hr, hsub⟩
  have hd (z : X) : Measurable (fun x => dist (k x) (k z)) := by
    have hxx : Measurable (fun x => inner ℝ (k x) (k x)) :=
      hm.comp (measurable_id.prodMk measurable_id)
    have hxz : Measurable (fun x => inner ℝ (k x) (k z)) := hm.comp measurable_prodMk_right
    have hsq : Measurable (fun x => inner ℝ (k x) (k x) - 2 * inner ℝ (k x) (k z) + ‖k z‖^2) :=
      (hxx.sub (measurable_const.mul hxz)).add measurable_const
    have he (x : X) : dist (k x) (k z) =
        Real.sqrt (inner ℝ (k x) (k x) - 2 * inner ℝ (k x) (k z) + ‖k z‖^2) := by
      rw [real_inner_self_eq_norm_sq, ← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
    simp_rw [he]
    exact Real.continuous_sqrt.measurable.comp hsq
  have hF : Measurable F := by
    rw [BorelSpace.measurable_eq (α := Y), hb.borel_eq_generateFrom]
    apply measurable_generateFrom
    rintro _ ⟨⟨v,z,rfl⟩,r,rfl⟩
    exact measurableSet_lt (hd z) measurable_const
  exact measurable_subtype_coe.comp hF

end MeasurableFeatureMap
