import Mathlib

namespace HalfspaceVC

/-- Radon's partition gives a labeling that a half-space cannot realize on an
affinely dependent family. -/
private theorem affineIndependent_of_halfspace_labels {ι : Type*} {p : ℕ}
    (v : ι → Fin p → ℝ)
    (labels : ∀ I : Set ι, ∃ u : Fin p → ℝ, ∃ t : ℝ, ∀ i, i ∈ I ↔ u ⬝ᵥ v i ≤ t) :
    AffineIndependent ℝ v := by
  by_contra h
  obtain ⟨I, x, hx, hx'⟩ := Convex.radon_partition h
  obtain ⟨u, t, hu⟩ := labels I
  let L := dotProductBilin ℝ ℝ u
  have hle : convexHull ℝ (v '' I) ⊆ {y | L y ≤ t} := by
    apply (Convex.convexHull_subset_iff (convex_halfSpace_le L.isLinear t)).2
    rintro _ ⟨i, hi, rfl⟩
    exact (hu i).1 hi
  have hgt : convexHull ℝ (v '' Iᶜ) ⊆ {y | t < L y} := by
    apply (Convex.convexHull_subset_iff (convex_halfSpace_gt L.isLinear t)).2
    rintro _ ⟨i, hi, rfl⟩
    exact lt_of_not_ge (fun hle => hi ((hu i).2 hle))
  exact (not_lt_of_ge (show L x ≤ t from hle hx)) (show t < L x from hgt hx')

/-- The traces of affine half-spaces on the sample have VC dimension at most p + 1. -/
theorem halfspaceVCAll {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) (v : ι → Fin p → ℝ) :
    ∃ F : Finset (Finset ι), F.vcDim ≤ p + 1 ∧
      ∀ u : Fin p → ℝ, ∀ t : ℝ, ∃ h ∈ F, ∀ i, i ∈ h ↔ u ⬝ᵥ v i ≤ t := by
  classical
  let trace (u : Fin p → ℝ) (t : ℝ) := Finset.univ.filter (fun i => u ⬝ᵥ v i ≤ t)
  let F := Finset.univ.filter (fun s => ∃ u t, s = trace u t)
  refine ⟨F, ?_, fun u t => ⟨trace u t, Finset.mem_filter.2
    ⟨Finset.mem_univ _, u, t, rfl⟩, by simp [trace]⟩⟩
  apply Finset.sup_le
  intro s hs
  have hsh := Finset.mem_shatterer.1 hs
  let points (i : s) := v i
  have hind : AffineIndependent ℝ points := by
    apply affineIndependent_of_halfspace_labels
    intro I
    let J := I.toFinset.image Subtype.val
    have hJs : J ⊆ s := by
      rintro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hj
      exact i.property
    obtain ⟨h, hh, hcut⟩ := hsh hJs
    obtain ⟨u, t, rfl⟩ := (Finset.mem_filter.1 hh).2
    refine ⟨u, t, fun i => ?_⟩
    have heq := Finset.ext_iff.1 hcut i.val
    simpa [J, trace, points, i.property] using heq.symm
  simpa using hind.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range points))) 1)

/-- Specialization to two observations per index with a varying dimension. -/
theorem halfspaceVC (p : ℕ → ℕ) (n : ℕ) (v : Fin (n + 1) × Bool → Fin (p n) → ℝ) :
    ∃ F : Finset (Finset (Fin (n + 1) × Bool)), F.vcDim ≤ p n + 1 ∧
      ∀ u : Fin (p n) → ℝ, ∀ t : ℝ, ∃ h ∈ F, ∀ i, i ∈ h ↔ u ⬝ᵥ v i ≤ t :=
  halfspaceVCAll (p n) v

end HalfspaceVC
