import Mathlib

/-! # Convex duality rules

Subgradient calculus and conjugacy rules from convex analysis (Peypouquet,
*Convex Optimization in Normed Spaces*, Thm. 3.30, Prop. 3.28 and 3.56–3.59),
proved from Mathlib's geometric Hahn–Banach theorems.

* `sum_rule`, `chain_rule`: Moreau–Rockafellar sum rule and the linear chain rule
  for `ℝ≥0∞`-valued costs on a real normed space, under the continuity
  qualification. Only convexity of the finite epigraphs is used; neither
  lower semicontinuity nor completeness is needed.
* `exists_subgradient`: a real convex function continuous at a point has a
  continuous subgradient there.
* `isLUB_affine_minorants`: a continuous convex function is the supremum of its
  affine minorants, written through a pairing that represents every functional.
* `hasDerivAt_of_unique_support`: a convex function on the line with a unique
  supporting slope at a point is differentiable there.
* `scalar_biconjugate`, `scalar_reciprocity`: biconjugacy and subgradient
  reciprocity for a closed convex cost on a subset of the line. -/

open Set Filter Topology
open scoped ENNReal

namespace ConvexDuality

section Separation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite part of the epigraph of an extended nonnegative cost. -/
def epigraph (F : E → ℝ≥0∞) : Set (E × ℝ) := {p | F p.1 ≠ ∞ ∧ (F p.1).toReal ≤ p.2}

/-- The subgradient inequality at a finite base point. -/
def IsSubgradient (F : E → ℝ≥0∞) (x : E) (v : E →L[ℝ] ℝ) : Prop :=
  F x ≠ ∞ ∧ ∀ y, F y ≠ ∞ → (F x).toReal + v (y - x) ≤ (F y).toReal

omit [NormedSpace ℝ E] in
/-- An interior point of a set in `E × ℝ` can be lowered inside the set. -/
theorem exists_lt_of_mem_interior {S : Set (E × ℝ)} {p : E × ℝ} (hp : p ∈ interior S) :
    ∃ b < p.2, (p.1, b) ∈ S := by
  have hp' : (p.1, p.2) ∈ interior S := hp
  have h : (fun b : ℝ => (p.1, b)) ⁻¹' interior S ∈ 𝓝 p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds hp')
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨p.2 - ε/2, by linarith, interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Every point of `E × ℝ` splits along the two coordinate directions. -/
theorem apply_eq_of_prod (f : E × ℝ →L[ℝ] ℝ) (p : E × ℝ) :
    f p = f (p.1, 0) + p.2 * f (0, 1) := by
  rw [← smul_eq_mul, ← f.map_smul, ← f.map_add]
  simp

/-- Separation by a non-vertical hyperplane. The convex set `S` has the interior
point `(z, b₀)`, and the disjoint convex set `C` contains the downward ray at `z`. -/
theorem separate {S C : Set (E × ℝ)} (hS : Convex ℝ S) (hC : Convex ℝ C)
    (hdisj : Disjoint (interior S) C) {z : E} {b₀ a₀ : ℝ} (hb : (z, b₀) ∈ interior S)
    (ha : ∀ a ≤ a₀, (z, a) ∈ C) :
    ∃ (ℓ : E →L[ℝ] ℝ) (u : ℝ), (∀ p ∈ S, ℓ p.1 - p.2 ≤ u) ∧ (∀ p ∈ C, u ≤ ℓ p.1 - p.2) := by
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_open hS.interior isOpen_interior hC hdisj
  obtain ⟨c, hcdef⟩ : ∃ c, f (0, 1) = c := ⟨_, rfl⟩
  have dec : ∀ p : E × ℝ, f p = f (p.1, 0) + p.2 * c := fun p => by
    rw [apply_eq_of_prod f p, hcdef]
  have hfb := hf _ hb
  have hfa := hu _ (ha a₀ le_rfl)
  rw [dec] at hfb hfa
  simp only at hfb hfa
  have hc : c < 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · exact h
    · rw [h] at hfb hfa
      linarith
    · exfalso
      set a := min a₀ ((u - f (z, 0) - 1) / c)
      have h1 := hu _ (ha a (min_le_left _ _))
      rw [dec] at h1
      have h2 : a * c ≤ (u - f (z, 0) - 1) / c * c :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) h.le
      rw [div_mul_cancel₀ _ h.ne'] at h2
      simp only at h1
      linarith
  set k := -c
  have hk : 0 < k := neg_pos.mpr hc
  have hck : c = -k := by simp [k]
  refine ⟨k⁻¹ • f.comp (ContinuousLinearMap.inl ℝ E ℝ), u / k, ?_, ?_⟩
  · have hint : interior S ⊆ {p : E × ℝ | k⁻¹ * f (p.1, 0) - p.2 ≤ u / k} := by
      intro p hp
      have h := hf p hp
      rw [dec p, hck] at h
      show k⁻¹ * f (p.1, 0) - p.2 ≤ u / k
      rw [le_div_iff₀ hk, sub_mul, mul_comm k⁻¹, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]
      linarith
    have hcl : IsClosed {p : E × ℝ | k⁻¹ * f (p.1, 0) - p.2 ≤ u / k} :=
      isClosed_le ((continuous_const.mul (f.continuous.comp
        (continuous_fst.prodMk continuous_const))).sub continuous_snd) continuous_const
    intro p hp
    have hp' : p ∈ closure (interior S) := by
      rw [hS.closure_interior_eq_closure_of_nonempty_interior ⟨_, hb⟩]
      exact subset_closure hp
    show k⁻¹ * f (p.1, 0) - p.2 ≤ u / k
    exact closure_minimal hint hcl hp'
  · intro p hp
    have h := hu p hp
    rw [dec p, hck] at h
    show u / k ≤ k⁻¹ * f (p.1, 0) - p.2
    rw [div_le_iff₀ hk, sub_mul, mul_comm k⁻¹, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]
    linarith

omit [NormedSpace ℝ E] in
/-- Continuity of a cost at a finite point puts a point above it in the
interior of the epigraph. -/
theorem mem_interior_epigraph {F : E → ℝ≥0∞} {z : E} (hz : F z ≠ ∞) (hc : ContinuousAt F z) :
    (z, (F z).toReal + 1) ∈ interior (epigraph F) := by
  have hr : ContinuousAt (fun y => (F y).toReal) z := (ENNReal.continuousAt_toReal hz).comp hc
  have hU : {y | F y ≠ ∞ ∧ (F y).toReal < (F z).toReal + 1/2} ∈ 𝓝 z :=
    (hc.eventually_ne hz).and (hr.eventually (Iio_mem_nhds (by linarith)))
  rw [mem_interior_iff_mem_nhds]
  refine mem_of_superset (prod_mem_nhds hU (Ioi_mem_nhds (by linarith :
    (F z).toReal + 1/2 < (F z).toReal + 1))) ?_
  rintro ⟨y, b⟩ ⟨⟨hy, hyb⟩, hb⟩
  exact ⟨hy, by simp only [mem_Ioi] at hb; linarith⟩

omit [NormedSpace ℝ E] in
/-- Interior points of the epigraph lie strictly above the cost. -/
theorem lt_of_mem_interior_epigraph {F : E → ℝ≥0∞} {p : E × ℝ} (hp : p ∈ interior (epigraph F)) :
    F p.1 ≠ ∞ ∧ (F p.1).toReal < p.2 := by
  obtain ⟨b, hb, hfin, hle⟩ := exists_lt_of_mem_interior hp
  exact ⟨hfin, hle.trans_lt hb⟩

end Separation

section Subgradients
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Moreau–Rockafellar sum rule** (Peypouquet, Thm. 3.30) at a point of the domain
of `s` where `t` is finite and continuous. -/
theorem sum_rule {s t : X → ℝ≥0∞} (hs : Convex ℝ (epigraph s)) (ht : Convex ℝ (epigraph t))
    {z : X} (hsz : s z ≠ ∞) (htz : t z ≠ ∞) (htc : ContinuousAt t z) {x : X} {v : X →L[ℝ] ℝ}
    (hv : IsSubgradient (fun y => s y + t y) x v) :
    ∃ vs vt, IsSubgradient s x vs ∧ IsSubgradient t x vt ∧ vs + vt = v := by
  obtain ⟨hsx, htx⟩ := ENNReal.add_ne_top.mp hv.1
  set K := (s x).toReal + (t x).toReal
  let C : Set (X × ℝ) := {p | s p.1 ≠ ∞ ∧ (s p.1).toReal ≤ K + v (p.1 - x) - p.2}
  have hC : Convex ℝ C := by
    intro p hp q hq a b ha hb hab
    have h := hs (x := (p.1, K + v (p.1 - x) - p.2)) hp (y := (q.1, K + v (q.1 - x) - q.2)) hq
      ha hb hab
    refine ⟨h.1, h.2.trans_eq ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, map_sub, map_add, map_smul]
    linear_combination (K - v x) * hab
  have hdisj : Disjoint (interior (epigraph t)) C := by
    refine Set.disjoint_left.mpr fun p hp hpC => ?_
    obtain ⟨hfin, hlt⟩ := lt_of_mem_interior_epigraph hp
    have h := hv.2 p.1 (ENNReal.add_ne_top.mpr ⟨hpC.1, hfin⟩)
    rw [ENNReal.toReal_add hsx htx, ENNReal.toReal_add hpC.1 hfin] at h
    have := hpC.2
    linarith
  obtain ⟨ℓ, u, h1, h2⟩ := separate ht hC hdisj (mem_interior_epigraph htz htc)
    (a₀ := K + v (z - x) - (s z).toReal) (fun a ha => ⟨hsz, by linarith⟩)
  have hux : u = ℓ x - (t x).toReal := by
    have e1 := h1 (x, (t x).toReal) ⟨htx, le_rfl⟩
    have e2 := h2 (x, (t x).toReal) ⟨hsx, by simp [K]⟩
    simp only at e1 e2
    linarith
  refine ⟨v - ℓ, ℓ, ⟨hsx, fun y hy => ?_⟩, ⟨htx, fun y hy => ?_⟩, sub_add_cancel v ℓ⟩
  · have e := h2 (y, K + v (y - x) - (s y).toReal) ⟨hy, le_of_eq (by ring)⟩
    have hsub : (v - ℓ) (y - x) = v (y - x) - ℓ (y - x) := rfl
    rw [hsub]
    simp only [map_sub] at e ⊢
    linarith
  · have e := h1 (y, (t y).toReal) ⟨hy, le_rfl⟩
    simp only [map_sub] at e ⊢
    linarith

/-- **Linear chain rule** (Peypouquet, Prop. 3.28) when `f` is finite and continuous
at a point of the range of `A`. -/
theorem chain_rule (A : X →L[ℝ] Y) {f : Y → ℝ≥0∞} (hf : Convex ℝ (epigraph f)) {z : X}
    (hfz : f (A z) ≠ ∞) (hfc : ContinuousAt f (A z)) {x : X} {v : X →L[ℝ] ℝ}
    (hv : IsSubgradient (f ∘ A) x v) :
    ∃ w, IsSubgradient f (A x) w ∧ w.comp A = v := by
  have hfx : f (A x) ≠ ∞ := hv.1
  set K := (f (A x)).toReal
  let C : Set (Y × ℝ) := {p | ∃ y, p.1 = A y ∧ p.2 ≤ K + v (y - x)}
  have hC : Convex ℝ C := by
    rintro p ⟨y₁, hp1, hp2⟩ q ⟨y₂, hq1, hq2⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, by simp [hp1, hq1], ?_⟩
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, map_sub, map_add, map_smul] at hp2 hq2 ⊢
    have : a * (p.2) + b * (q.2) ≤ a * (K + (v y₁ - v x)) + b * (K + (v y₂ - v x)) :=
      add_le_add (mul_le_mul_of_nonneg_left hp2 ha) (mul_le_mul_of_nonneg_left hq2 hb)
    linear_combination this + (K - v x) * hab
  have hdisj : Disjoint (interior (epigraph f)) C := by
    refine Set.disjoint_left.mpr fun p hp ⟨y, hy1, hy2⟩ => ?_
    obtain ⟨hfin, hlt⟩ := lt_of_mem_interior_epigraph hp
    rw [hy1] at hfin hlt
    have := hv.2 y hfin
    simp only [Function.comp_apply] at this
    linarith
  obtain ⟨ℓ, u, h1, h2⟩ := separate hf hC hdisj (mem_interior_epigraph hfz hfc)
    (a₀ := K + v (z - x)) (fun a ha => ⟨z, rfl, ha⟩)
  have hC' : ∀ y, u ≤ ℓ (A y) - (K + v (y - x)) := fun y => h2 (A y, K + v (y - x)) ⟨y, rfl, le_rfl⟩
  have hux : u = ℓ (A x) - K := by
    have e1 := h1 (A x, K) ⟨hfx, le_rfl⟩
    have e2 := hC' x
    simp only [sub_self, map_zero, add_zero] at e1 e2
    linarith
  refine ⟨ℓ, ⟨hfx, fun w hw => ?_⟩, ?_⟩
  · have e := h1 (w, (f w).toReal) ⟨hw, le_rfl⟩
    simp only [map_sub] at e ⊢
    linarith
  · ext h
    have e1 := hC' (x + h)
    have e2 := hC' (x - h)
    simp only [add_sub_cancel_left, sub_sub_cancel_left, map_add, map_sub, map_neg] at e1 e2
    show ℓ (A h) = v h
    linarith

end Subgradients

section Biconjugacy
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A real convex function continuous at `u` has a continuous subgradient at `u`. -/
theorem exists_subgradient {H : Y → ℝ} (hc : ConvexOn ℝ univ H) {u : Y} (hu : ContinuousAt H u) :
    ∃ g : Y →L[ℝ] ℝ, ∀ y, H u + g (y - u) ≤ H y := by
  let S : Set (Y × ℝ) := {p | p.1 ∈ univ ∧ H p.1 ≤ p.2}
  let C : Set (Y × ℝ) := {p | p.1 = u ∧ p.2 ≤ H u}
  have hC : Convex ℝ C := by
    rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb hab
    refine ⟨by simp [hp1, hq1, ← add_smul, hab], ?_⟩
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    have := add_le_add (mul_le_mul_of_nonneg_left hp2 ha) (mul_le_mul_of_nonneg_left hq2 hb)
    linear_combination this + H u * hab
  have hint : (u, H u + 1) ∈ interior S := by
    rw [mem_interior_iff_mem_nhds]
    refine mem_of_superset (prod_mem_nhds (hu.eventually (Iio_mem_nhds
      (by linarith : H u < H u + 1/2))) (Ioi_mem_nhds (by linarith : H u + 1/2 < H u + 1))) ?_
    rintro ⟨y, b⟩ ⟨hy, hb⟩
    change H y < H u + 1/2 at hy
    change H u + 1/2 < b at hb
    exact ⟨mem_univ _, by linarith⟩
  have hdisj : Disjoint (interior S) C := by
    refine Set.disjoint_left.mpr fun p hp ⟨hp1, hp2⟩ => ?_
    obtain ⟨b, hb, -, hHb⟩ := exists_lt_of_mem_interior hp
    rw [hp1] at hHb
    linarith
  obtain ⟨ℓ, w, h1, h2⟩ := separate hc.convex_epigraph hC hdisj hint
    (a₀ := H u) (fun a ha => ⟨rfl, ha⟩)
  have hw : w = ℓ u - H u := by
    have e1 := h1 (u, H u) ⟨mem_univ _, le_rfl⟩
    have e2 := h2 (u, H u) ⟨rfl, le_rfl⟩
    simp only at e1 e2
    linarith
  refine ⟨ℓ, fun y => ?_⟩
  have e := h1 (y, H y) ⟨mem_univ _, le_rfl⟩
  simp only [map_sub] at e ⊢
  linarith

/-- **Fenchel–Moreau** for a continuous convex function, with the affine minorants
written through a pairing `B` that represents every linear functional. -/
theorem isLUB_affine_minorants (B : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (hB : Function.Surjective B)
    {H : Y → ℝ} (hc : ConvexOn ℝ univ H) (hH : Continuous H) (u : Y) :
    IsLUB {v : ℝ | ∃ y r, (∀ z, B y z - H z ≤ r) ∧ v = B y u - r} (H u) := by
  refine IsGreatest.isLUB ⟨?_, ?_⟩
  · obtain ⟨g, hg⟩ := exists_subgradient hc hH.continuousAt (u := u)
    obtain ⟨y, hy⟩ := hB g.toLinearMap
    refine ⟨y, g u - H u, fun z => ?_, ?_⟩
    · have := hg z
      rw [hy, map_sub] at *
      simp only [ContinuousLinearMap.coe_coe]
      linarith
    · rw [hy]
      simp
  · rintro _ ⟨y, r, hr, rfl⟩
    have := hr u
    linarith

/-- A convex function on the line whose only supporting slope at `u` is `d`
has derivative `d` at `u`. -/
theorem hasDerivAt_of_unique_support {G : ℝ → ℝ} (hc : ConvexOn ℝ univ G) {u d : ℝ}
    (h : ∀ m, (∀ w, G u + m * (w - u) ≤ G w) ↔ m = d) : HasDerivAt G d u := by
  have hu : u ∈ interior (univ : Set ℝ) := by simp
  have hLR := hc.leftDeriv_le_rightDeriv_of_mem_interior hu
  have support : ∀ m, derivWithin G (Iio u) u ≤ m → m ≤ derivWithin G (Ioi u) u →
      ∀ w, G u + m * (w - u) ≤ G w := by
    intro m hL hR w
    rcases lt_trichotomy w u with hw | rfl | hw
    · have hs := hc.slope_le_leftDeriv_of_mem_interior (mem_univ w) hu hw
      rw [slope_def_field] at hs
      have hpos : 0 < u - w := by linarith
      have := (div_le_iff₀ hpos).mp (hs.trans hL)
      linarith
    · simp
    · have hs := hc.rightDeriv_le_slope_of_mem_interior hu (mem_univ w) hw
      rw [slope_def_field] at hs
      have hpos : 0 < w - u := by linarith
      have := (le_div_iff₀ hpos).mp (hR.trans hs)
      linarith
  have hL : derivWithin G (Iio u) u = d := (h _).mp (support _ le_rfl hLR)
  have hR : derivWithin G (Ioi u) u = d := (h _).mp (support _ hLR le_rfl)
  have dL := hc.hasDerivWithinAt_leftDeriv_of_mem_interior hu
  have dR := hc.hasDerivWithinAt_rightDeriv_of_mem_interior hu
  rw [hL] at dL
  rw [hR] at dR
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  exact ⟨(hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp dL,
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp dR⟩

variable {D : Set ℝ} {F G : ℝ → ℝ}

/-- **Scalar biconjugacy** (Peypouquet, Prop. 3.56): the affine minorants of the
conjugate `G` recover the closed convex cost `F` on its domain `D`. -/
theorem scalar_biconjugate (hclosed : IsClosed {p : ℝ × ℝ | p.1 ∈ D ∧ F p.1 ≤ p.2})
    (hconv : ConvexOn ℝ D F) (hG : ∀ f, IsLUB ((fun t => t * f - F t) '' D) (G f)) (y r : ℝ) :
    (∀ v, y * v - G v ≤ r) ↔ y ∈ D ∧ F y ≤ r := by
  constructor
  swap
  · rintro ⟨hy, hF⟩ v
    have := (hG v).1 ⟨y, hy, rfl⟩
    simp only at this
    linarith
  intro hyr
  by_contra hnot
  obtain ⟨t₀, ht₀⟩ : D.Nonempty := by
    by_contra hD
    rw [not_nonempty_iff_eq_empty] at hD
    have h0 := hG 0
    rw [hD, image_empty, isLUB_empty_iff] at h0
    exact not_isBot _ h0
  obtain ⟨f, u, hfy, hfE⟩ := geometric_hahn_banach_point_closed hconv.convex_epigraph hclosed
    (x := (y, r)) hnot
  have dec : ∀ p : ℝ × ℝ, f p = p.1 * f (1, 0) + p.2 * f (0, 1) := by
    intro p
    rw [apply_eq_of_prod f p]
    congr 1
    rw [show (p.1, (0:ℝ)) = p.1 • ((1:ℝ), (0:ℝ)) by simp, f.map_smul, smul_eq_mul]
  set α := f (1, 0)
  set β := f (0, 1)
  have hE : ∀ t ∈ D, u < t * α + F t * β := fun t ht => by
    simpa [dec] using hfE (t, F t) ⟨ht, le_rfl⟩
  have hy : y * α + r * β < u := by simpa [dec] using hfy
  rcases lt_trichotomy β 0 with hβ | hβ | hβ
  · -- A downward-tilted hyperplane cannot stay below the vertical ray above `t₀`.
    set δ := t₀ * α + F t₀ * β - u
    have hδ : 0 < δ := by linarith [hE t₀ ht₀]
    have h := hfE (t₀, F t₀ + δ / (-β)) ⟨ht₀, by simp only; linarith [div_pos hδ (neg_pos.mpr hβ)]⟩
    rw [dec] at h
    simp only at h
    have : (F t₀ + δ / -β) * β = F t₀ * β - δ := by
      rw [show (F t₀ + δ / -β) * β = F t₀ * β - δ / -β * -β by ring,
        div_mul_cancel₀ _ (neg_pos.mpr hβ).ne']
    linarith
  · -- A vertical hyperplane: tilt the slope along `-α` until `y` is cut off.
    rw [hβ] at hE hy
    simp only [mul_zero, add_zero] at hE hy
    have hG0 : ∀ t ∈ D, -F t ≤ G 0 := fun t ht => by simpa using (hG 0).1 ⟨t, ht, rfl⟩
    have hs : ∀ s : ℝ, 0 ≤ s → G (-s * α) ≤ G 0 - s * u := by
      intro s hs
      refine (hG _).2 ?_
      rintro _ ⟨t, ht, rfl⟩
      have := mul_le_mul_of_nonneg_left (hE t ht).le hs
      have := hG0 t ht
      simp only
      nlinarith
    set s := max 0 ((r + G 0 + 1) / (u - y * α))
    have hgap : 0 < u - y * α := by linarith
    have h1 := hyr (-s * α)
    have h2 := hs s (le_max_left _ _)
    have h3 : (r + G 0 + 1) / (u - y * α) * (u - y * α) ≤ s * (u - y * α) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hgap.le
    rw [div_mul_cancel₀ _ hgap.ne'] at h3
    nlinarith
  · -- A non-vertical hyperplane is an affine minorant of `F` with slope `-α/β`.
    have hGv : G (-α / β) ≤ -u / β := by
      refine (hG _).2 ?_
      rintro _ ⟨t, ht, rfl⟩
      have := hE t ht
      have e : t * (-α / β) - F t = -(t * α + F t * β) / β := by field_simp; ring
      simp only
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hβ.le
    have h := hyr (-α / β)
    have hr : r < (u - y * α) / β := by rw [lt_div_iff₀ hβ]; linarith
    have e1 : y * (-α / β) + u / β = (u - y * α) / β := by ring
    have e2 : -u / β = -(u / β) := by ring
    linarith

/-- **Reciprocity** (Peypouquet, Props. 3.58–3.59): the supporting slopes of the
conjugate `G` at `u` are exactly the maximizers of `t ↦ t*u - F t` on `D`. -/
theorem scalar_reciprocity (hclosed : IsClosed {p : ℝ × ℝ | p.1 ∈ D ∧ F p.1 ≤ p.2})
    (hconv : ConvexOn ℝ D F) (hG : ∀ f, IsLUB ((fun t => t * f - F t) '' D) (G f)) (u d : ℝ) :
    (∀ v, G u + d * (v - u) ≤ G v) ↔ d ∈ D ∧ ∀ y ∈ D, y * u - F y ≤ d * u - F d := by
  constructor
  · intro hs
    obtain ⟨hd, hF⟩ := (scalar_biconjugate hclosed hconv hG d (d * u - G u)).mp
      fun v => by linarith [hs v]
    refine ⟨hd, fun y hy => ?_⟩
    have := (hG u).1 ⟨y, hy, rfl⟩
    simp only at this
    linarith
  · rintro ⟨hd, hmax⟩ v
    have hu : G u ≤ d * u - F d := (hG u).2 (by rintro _ ⟨t, ht, rfl⟩; exact hmax t ht)
    have hv := (hG v).1 ⟨d, hd, rfl⟩
    simp only at hv
    linarith

end Biconjugacy

end ConvexDuality
