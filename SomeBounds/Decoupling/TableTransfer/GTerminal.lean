import SomeBounds.Decoupling.TableTransfer.GProcess

/-!
# A finite last-scale bound from the expected length of a Gaussian vector
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {X : Type*} [AddCommGroup X] {n m : ℕ} {L q U : ℝ}
variable (A : Model X n L) {x : Fin m → X} {g : Point n → ℝ} {a d s : ℝ}

lemma anchor_integral (i : Fin m) (hg : Integrable g (stdGaussianE n)) :
    avg (fun z => g z - A.f (x i) z) = avg g := by
  unfold avg
  rw [integral_sub hg (A.int _),show (∫ z, A.f (x i) z ∂stdGaussianE n) = 0
    from A.centered _,sub_zero]

lemma maximum_exists (hm : 0 < m) (hd : 0 < d) (hr : Region A x a d) :
    ∃ g, Maximum A x g := by
  let i₀ : Fin m := ⟨0,hm⟩
  have hs : (univ : Finset (Fin m)).Nonempty := ⟨i₀,mem_univ _⟩
  choose i _hi hu using fun z : Point n => exists_max_image univ (fun i => A.f (x i) z) hs
  let H (z : Point n) := A.f (x (i z)) z
  have hi (i) (z) : A.f (x i) z ≤ H z := hu z _ (mem_univ _)
  have hl (i) := A.lip (x i) (x i₀) d hd (hr.2.2.2 _ _)
  have hc : LipschitzWith d.toNNReal (fun z => H z - A.f (x i₀) z) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z w
    exact lipschitz_sandwich (hl (i z)) (hl (i w)) z w
      (sub_le_sub (hi (i w) z) le_rfl)
      (by exact sub_le_sub (hi (i z) w) le_rfl)
  refine ⟨H,?_,fun z => ⟨i z,le_rfl⟩,hi⟩
  have h := (lipschitzE_integrable hd.le hc).add (A.int (x i₀))
  change Integrable (fun z => H z - A.f (x i₀) z + A.f (x i₀) z) (stdGaussianE n) at h
  simpa using h

lemma diam_bound (hm : 0 < m) (hd : 0 < d) (hr : Region A x a d)
    (hg : Maximum A x g) :
    avg g ≤ d * avg (fun z : Point n => ‖z‖) := by
  have hz : Integrable (fun z : Point n => ‖z‖) (stdGaussianE n) :=
    lipschitzE_integrable zero_le_one (by simpa using
      (lipschitzWith_one_norm : LipschitzWith 1 (fun z : Point n => ‖z‖)))
  let i : Fin m := ⟨0,hm⟩
  rw [← anchor_integral A (x := x) i hg.1]
  unfold avg
  rw [← integral_const_mul]
  refine integral_mono (hg.1.sub (A.int _)) (hz.const_mul _) fun z => ?_
  obtain ⟨j,hj⟩ := hg.2.1 z
  have h := lipschitzWith_iff_dist_le_mul.mp
    (A.lip _ _ d hd (hr.2.2.2 j i)) z 0
  simp only [A.vanishes,sub_zero,dist_zero_right,Real.norm_eq_abs,Real.coe_toNNReal _ hd.le] at h
  exact (sub_le_sub hj le_rfl).trans ((le_abs_self _).trans h)

theorem terminal (hq : 0 < q) (hu : 0 < U) : Terminal (Family A q U) := by
  let b := avg (fun z : Point n => ‖z‖)
  have hn : 0 ≤ b := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨U/q*b,by positivity,?_⟩
  rintro s hs hs' _ ⟨m,x,g,hm,hr,hg,rfl⟩
  refine (diam_bound A hm (by positivity) hr hg).trans ?_
  have hh := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show s^2 ≤ s by nlinarith) hu.le) hq.le) hn
  exact hh.trans_eq (by ring)

end SomeBounds.Decoupling.Contraction
end
