import SomeBounds.Chaining.GenericChaining.Sudakov

/-!
# Gaussian growth on separated clusters

Replace each point by its displacement from its center and give each
cluster an independent Gaussian offset. Distances within a cluster stay
fixed. The separation between clusters ensures all other distances can
only decrease. Conditioning on the offsets now yields a lower bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory FoML.ToMathlib Finset Real
namespace GenericChaining

variable {d m : ℕ}

private theorem split_integral (f : (Fin m → ℝ) × (Fin d → ℝ) → ℝ)
    (hf : Integrable f ((stdGaussianPi m).prod (stdGaussianPi d))) :
    (∫ g, f (fun i => g (Fin.castAdd d i), fun j => g (Fin.natAdd m j))
      ∂stdGaussianPi (m+d)) =
      ∫ u, ∫ v, f (u,v) ∂stdGaussianPi d ∂stdGaussianPi m := by
  have h₁ := (measurePreserving_piCongrLeft (fun _ : Fin (m+d) => gaussianReal 0 1)
    finSumFinEquiv).symm _
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin d => gaussianReal 0 1)
  have hp : MeasurePreserving (fun g : Fin (m+d) → ℝ =>
      ((fun i => g (Fin.castAdd d i)), (fun j => g (Fin.natAdd m j))))
      (stdGaussianPi (m+d)) ((stdGaussianPi m).prod (stdGaussianPi d)) := h₂.comp h₁
  rw [← integral_prod f hf]
  have hm := hf.aestronglyMeasurable
  rw [← hp.map_eq] at hm ⊢
  exact (integral_map hp.measurable.aemeasurable hm).symm

private def offset (σ : ℝ) (i : Fin m) (x : V d) : Fin (m+d) → ℝ :=
  Fin.append ((σ • (1 : Matrix (Fin m) (Fin m) ℝ)) i) x.ofLp

private theorem offset_dist {σ : ℝ} (hσ : 0 ≤ σ) (t : Fin m → V d)
    (hsep : ∀ i j, i ≠ j → 5 * σ ≤ dist (t i) (t j))
    {i j : Fin m} {x y : V d} (hx : dist x (t i) ≤ σ) (hy : dist y (t j) ≤ σ) :
    ∑ a, (offset σ i (x - t i) a - offset σ j (y - t j) a) ^ 2 ≤ dist x y ^ 2 := by
  simp only [offset, Fin.sum_univ_add, Fin.append_left, Fin.append_right, sum_sq_sub]
  by_cases hij : i = j
  · subst j
    simp
  have hd : dist (x - t i) (y - t j) ≤ 2 * σ := by
    rw [dist_eq_norm]
    rw [dist_eq_norm] at hx hy
    linarith [norm_sub_le (x - t i) (y - t j)]
  have hxy : 3 * σ ≤ dist x y := by
    have hh := dist_triangle (t i) x (t j)
    rw [dist_comm (t i) x] at hh
    linarith [hsep i j hij, dist_triangle x y (t j)]
  nlinarith [sum_sq_sub_smul_one_le σ i j, pow_le_pow_left₀ dist_nonneg hd 2,
    pow_le_pow_left₀ (by positivity : 0 ≤ 3 * σ) hxy 2, sq_nonneg σ]

private theorem offset_eval (σ : ℝ) (i : Fin m) (x : V d) (g : Fin (m+d) → ℝ) :
    ∑ a, offset σ i x a * g a =
      σ * g (Fin.castAdd d i) + ∑ j, x j * g (Fin.natAdd m j) := by
  simp [offset, Fin.sum_univ_add, Matrix.one_apply]

/- A common lower bound on the local widths can be added to the expected
maximum of the independent offsets. -/
set_option maxHeartbeats 1200000 in
private theorem offset_lower [NeZero m] (σ b : ℝ)
    (t : Fin m → V d) (A : Fin m → Finset (V d)) (hne : ∀ i, (A i).Nonempty)
    (hb : ∀ i, b ≤ gaussWidth (A i : Set (V d))) :
    b + σ * (∫ g, ⨆ i, g i ∂stdGaussianPi m) ≤
      ∫ g, ⨆ a : Σ i, ↥(A i), ∑ j, offset σ a.1 (a.2.val - t a.1) j * g j
        ∂stdGaussianPi (m+d) := by
  have : Nonempty (Σ i, ↥(A i)) :=
    ⟨⟨0, (hne 0).choose, (hne 0).choose_spec⟩⟩
  let w (a : Σ i, ↥(A i)) := a.2.val - t a.1
  let F (u : Fin m → ℝ) (v : Fin d → ℝ) (a : Σ i, ↥(A i)) :=
    σ * u a.1 + ∑ j, w a j * v j
  let f (z : (Fin m → ℝ) × (Fin d → ℝ)) := ⨆ a, F z.1 z.2 a
  have hi (a : Σ i, ↥(A i)) :
      Integrable (fun v => ∑ j, w a j * v j) (stdGaussianPi d) :=
    integrable_finsetSum _ fun j _ => (integrable_eval_stdGaussianPi j).const_mul (w a j)
  have hf : Integrable f ((stdGaussianPi m).prod (stdGaussianPi d)) := by
    apply integrable_ciSup_of_fintype (μ := (stdGaussianPi m).prod (stdGaussianPi d))
      (Y := fun a (z : (Fin m → ℝ) × (Fin d → ℝ)) => F z.1 z.2 a)
    intro a
    exact (((integrable_eval_stdGaussianPi a.1).const_mul σ).comp_fst _).add ((hi a).comp_snd _)
  have hsec (u : Fin m → ℝ) : Integrable (fun v => f (u,v)) (stdGaussianPi d) := by
    apply integrable_ciSup_of_fintype (Y := fun a v => F u v a)
    exact fun a => (integrable_const _).add (hi a)
  have hu : Integrable (fun g => ⨆ i, g i) (stdGaussianPi m) :=
    integrable_ciSup_of_fintype (Y := fun i (g : Fin m → ℝ) => g i) integrable_eval_stdGaussianPi
  simp_rw [offset_eval]
  refine le_trans (b := ∫ u, ∫ v, f (u,v) ∂stdGaussianPi d ∂stdGaussianPi m) ?_
    (split_integral f hf).symm.le
  have he : b + σ * (∫ u, ⨆ i, u i ∂stdGaussianPi m) =
      ∫ u, b + σ * (⨆ i, u i) ∂stdGaussianPi m := by
    rw [integral_add (integrable_const _) (hu.const_mul σ), integral_const_mul]
    simp
  rw [he]
  apply integral_mono ((integrable_const b).add (hu.const_mul σ)) hf.integral_prod_left
  intro u
  obtain ⟨i, _, him⟩ := univ.exists_max_image u univ_nonempty
  have heq : (⨆ j, u j) = u i :=
    le_antisymm (ciSup_le fun j => him j (mem_univ _)) (le_ciSup (Finite.bddAbove_range _) i)
  have : Nonempty ↥(A i) := (hne i).to_subtype
  let y (x : A i) := x.val - t i
  have hr : Set.range y = (fun x => x - t i) '' (A i : Set (V d)) := by
    ext z
    simp [y]
  have hw := hb i
  rw [← gaussWidth_sub (hne i).to_set (A i).finite_toSet.isBounded (t i), ← hr,
    gaussWidth_range] at hw
  change b + σ * (⨆ i, u i) ≤ ∫ v, f (u,v) ∂stdGaussianPi d
  rw [heq, add_comm b]
  refine (add_le_add le_rfl hw).trans ?_
  have hv := integrable_max_linear (fun x j => y x j)
  have hk : (σ * u i) = ∫ _ : Fin d → ℝ, σ * u i ∂stdGaussianPi d := by simp
  conv_lhs => lhs; rw [hk]
  rw [← integral_add (integrable_const _) hv]
  apply integral_mono ((integrable_const _).add hv) (hsec u)
  intro v
  change σ * u i + (⨆ x, ∑ j, y x j * v j) ≤ ⨆ a, F u v a
  obtain ⟨x, _, hmax⟩ := univ.exists_max_image (fun x => ∑ j, y x j * v j) univ_nonempty
  refine le_trans ?_ (le_ciSup (Finite.bddAbove_range (F u v)) ⟨i, x⟩)
  exact add_le_add le_rfl (ciSup_le fun z => hmax z (mem_univ _))

/-- Talagrand growth with separation factor 5. Each nonempty cluster lies
in the ball of radius σ about its center and has width at least b. -/
theorem growthCondition {T : Set (V d)} (hT : Bornology.IsBounded T)
    (hm : 2 ≤ m) {σ b : ℝ} (hσ : 0 ≤ σ) (t : Fin m → V d)
    (hsep : ∀ i j, i ≠ j → 5 * σ ≤ dist (t i) (t j))
    (A : Fin m → Finset (V d)) (hne : ∀ i, (A i).Nonempty)
    (hsub : ∀ i, (A i : Set (V d)) ⊆ T)
    (hball : ∀ i, ∀ x ∈ A i, dist x (t i) ≤ σ)
    (hb : ∀ i, b ≤ gaussWidth (A i : Set (V d))) :
    b + σ * (√(log m) * (√(2 * π))⁻¹ / 2) ≤ gaussWidth T := by
  have : NeZero m := ⟨by omega⟩
  have : Nonempty (Σ i, ↥(A i)) :=
    ⟨⟨0, (hne 0).choose, (hne 0).choose_spec⟩⟩
  let y (a : Σ i, ↥(A i)) := a.2.val
  let v (a : Σ i, ↥(A i)) := offset σ a.1 (y a - t a.1)
  have h : Set.range y ⊆ T := by
    rintro _ ⟨a, rfl⟩
    exact hsub a.1 a.2.property
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (iid_max_lower hm) hσ)).trans
    ((offset_lower σ b t A hne hb).trans
      ((compare y v ?_).trans (gaussWidth_mono (Set.range_nonempty _) h hT)))
  exact fun a c => offset_dist hσ t hsep
    (hball a.1 _ a.2.property) (hball c.1 _ c.2.property)

end GenericChaining
