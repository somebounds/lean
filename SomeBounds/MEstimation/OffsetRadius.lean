module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Algebra.Order.Group.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # A fitted radius for quadratic cost

Adapted from *A Trivial Generalization of Chatterjee’s Offset Method*. -/

@[expose] public section

open Set Filter Topology

namespace SomeBounds.MEstimation

/-- On the effective domain, J is real. IsLUB encodes a finite, nonempty
positive-radius supremum; at zero the paper takes its right limit. -/
structure Modulus (F : Type*) (size J : F → ℝ) (M : ℝ → ℝ) : Prop where
  size_nonneg : ∀ f, 0 ≤ size f
  mix : ∀ f g a b, 0 ≤ a → 0 ≤ b → a+b=1 → ∃ h,
    size h ≤ a*size f+b*size g ∧ a*J f+b*J g ≤ J h
  budget : ∀ r, 0 < r → IsLUB (J '' {f | size f ≤ r}) (M r)
  zero_limit : Tendsto M (𝓝[>] 0) (𝓝 (M 0))

variable {F : Type*} {size J : F → ℝ} {M : ℝ → ℝ}

private theorem concave_pos (H : Modulus F size J M) : ConcaveOn ℝ (Ioi 0) M := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change a*M x+b*M y ≤ M (a*x+b*y)
  have hz := (convex_Ioi (0:ℝ)) hx hy ha hb hab
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨_, ⟨f,hf,rfl⟩, hf', _⟩ := (H.budget x hx).exists_between_sub_self hε
  obtain ⟨_, ⟨g,hg,rfl⟩, hg', _⟩ := (H.budget y hy).exists_between_sub_self hε
  obtain ⟨h,hs,hJ⟩ := H.mix f g a b ha hb hab
  have hf0 : size f ≤ x := hf
  have hg0 : size g ≤ y := hg
  have hM := (H.budget _ hz).1 (show J h ∈ J '' {f | size f ≤ a*x+b*y} from
    ⟨h, hs.trans (add_le_add (mul_le_mul_of_nonneg_left hf0 ha)
      (mul_le_mul_of_nonneg_left hg0 hb)), rfl⟩)
  change J h ≤ M (a*x+b*y) at hM
  nlinarith only [mul_le_mul_of_nonneg_left hf'.le ha, mul_le_mul_of_nonneg_left hg'.le hb,
    hJ,hM,show ε*(a+b)=ε from by rw [hab,mul_one]]

private theorem shift_limit (H : Modulus F size J M) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun t => M (x+t)) (𝓝[>] 0) (𝓝 (M x)) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa using H.zero_limit
  have hc := ((concave_pos H).continuousOn isOpen_Ioi).continuousAt (isOpen_Ioi.mem_nhds h)
  apply hc.tendsto.comp
  simpa using (tendsto_const_nhds (x := x)).add
    (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))

theorem modulus_concave (H : Modulus F size J M) : ConcaveOn ℝ (Ici 0) M := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  change a*M x+b*M y ≤ M (a*x+b*y)
  have hz : 0 ≤ a*x+b*y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul (shift_limit H hx)).add
    (tendsto_const_nhds.mul (shift_limit H hy))) (shift_limit H hz)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have h := (concave_pos H).2 (show 0 < x+t by linarith)
    (show 0 < y+t by linarith) ha hb hab
  change a*M (x+t)+b*M (y+t) ≤ M (a*(x+t)+b*(y+t)) at h
  rw [show a*(x+t)+b*(y+t)=a*x+b*y+t by linear_combination t*hab] at h
  exact h

theorem modulus_mono (H : Modulus F size J M) : MonotoneOn M (Ici 0) := by
  intro x hx y hy hxy
  apply le_of_tendsto_of_tendsto (shift_limit H hx) (shift_limit H hy)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  apply (H.budget _ (add_pos_of_nonneg_of_pos hx ht)).2
  rintro _ ⟨f,hf,rfl⟩
  exact (H.budget _ (add_pos_of_nonneg_of_pos hy ht)).1
    ⟨f, by change size f ≤ y+t; change size f ≤ x+t at hf; linarith, rfl⟩

theorem own_radius (H : Modulus F size J M) (f : F) : J f ≤ M (size f) := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (shift_limit H (H.size_nonneg f))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  exact (H.budget _ (add_pos_of_nonneg_of_pos (H.size_nonneg f) ht)).1
    ⟨f, by change size f ≤ size f+t; linarith, rfl⟩

theorem offset_strict (hM : ConcaveOn ℝ (Ici 0) M) :
    StrictConcaveOn ℝ (Ici 0) (fun r => M r-r^2) :=
  hM.sub_strictConvexOn (strictConvexOn_pow (by decide : 2 ≤ 2))

/-- Comparison at any maximizing radius, including zero. -/
theorem comparison_gap (hM : ConcaveOn ℝ (Ici 0) M) {r₀ r : ℝ}
    (h₀ : 0 ≤ r₀) (hr : 0 ≤ r) (hmax : ∀ z, 0 ≤ z → M z-z^2 ≤ M r₀-r₀^2) :
    (r-r₀)^2 ≤ (M r₀-r₀^2)-(M r-r^2) := by
  have hlim : Tendsto (fun t : ℝ => (1-t)*(r-r₀)^2) (𝓝[>] 0) (𝓝 ((r-r₀)^2)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))).mul
      (tendsto_const_nhds (x := (r-r₀)^2)))
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  have hc := hM.2 h₀ hr (sub_nonneg.mpr ht'.le) (le_of_lt ht) (show 1-t+t=1 by ring)
  simp only [smul_eq_mul] at hc
  have hm := hmax _ (add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) h₀) (mul_nonneg (le_of_lt ht) hr))
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [hc,hm]

/-- The fitted weights can be a limit of ordinary candidates. One sequence
reaching the loss bound with that radius identifies the maximizer. -/
theorem fitted_max (H : Modulus F size J M) {v fit : ℝ} (hfit : 0 ≤ fit)
    (upper : ∀ f, J f-(size f)^2 ≤ v) (f : ℕ → F)
    (hval : Tendsto (fun k => J (f k)-(size (f k))^2) atTop (𝓝 v))
    (hrec : Tendsto (size ∘ f) atTop (𝓝 fit)) :
    M fit-fit^2 = v ∧ ∀ r, 0 ≤ r → M r-r^2 ≤ M fit-fit^2 := by
  have hup (r : ℝ) (hr : 0 ≤ r) : M r-r^2 ≤ v := by
    have hlim : Tendsto (fun t => M (r+t)-(r+t)^2) (𝓝[>] 0) (𝓝 (M r-r^2)) := by
      have h := (tendsto_const_nhds (x := r)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
      simpa using (shift_limit H hr).sub (h.pow 2)
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply sub_le_iff_le_add.mpr
    apply (H.budget _ (add_pos_of_nonneg_of_pos hr ht)).2
    rintro _ ⟨g,hg,rfl⟩
    have hs : size g ≤ r+t := hg
    linarith [upper g, pow_le_pow_left₀ (H.size_nonneg g) hs 2]
  have hcont : ContinuousOn M (Ici 0) := by
    apply (modulus_concave H).continuousOn_Ici
    exact continuousWithinAt_Ioi_iff_Ici.mp H.zero_limit
  have hrec' : Tendsto (size ∘ f) atTop (𝓝[Ici 0] fit) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrec, Eventually.of_forall fun k => H.size_nonneg (f k)⟩
  have hlow := le_of_tendsto_of_tendsto hval (((hcont fit hfit).tendsto.comp hrec').sub (hrec.pow 2))
    (Eventually.of_forall fun k => sub_le_sub_right (own_radius H (f k)) _)
  have heq := le_antisymm (hup fit hfit) hlow
  exact ⟨heq, fun r hr => (hup r hr).trans_eq heq.symm⟩

/-- All ordinary near maximizers converge in radius, by the same quadratic gap. -/
theorem near_optimal_radii (H : Modulus F size J M) {fit : ℝ} (hf : 0 ≤ fit)
    (hmax : ∀ r, 0 ≤ r → M r-r^2 ≤ M fit-fit^2) (f : ℕ → F)
    (hseq : Tendsto (fun n => J (f n)-(size (f n))^2) atTop (𝓝 (M fit-fit^2))) :
    Tendsto (size ∘ f) atTop (𝓝 fit) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := hseq.eventually_const_lt (show (M fit-fit^2)-ε^2 < M fit-fit^2 by
    linarith [sq_pos_of_pos hε])
  filter_upwards [h] with k hk
  have hgap := comparison_gap (modulus_concave H) hf (H.size_nonneg (f k)) hmax
  have hJ := own_radius H (f k)
  rw [Real.dist_eq]
  apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  change (size (f k)-fit)^2 < ε^2
  linarith

end SomeBounds.MEstimation
