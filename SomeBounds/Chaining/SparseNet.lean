import SomeBounds.Gaussian.GaussianGramConc

/-!
# One net for quadratic forms on sparse vectors

Take `1 ≤ q ≤ d`. For each `q`-subset `J` of the coordinates, embed the unit
ball of `ℝ^q` isometrically onto the vectors supported on `J`, and transport a
`1/4`-net of the ball with at most `9 ^ q` points. The union over all
`q`-subsets has at most `9 ^ q * d.choose q` points, and it does not depend on
the operator.

Let `M` be self-adjoint with `|⟪v, M v⟫| ≤ a` on the net. On each `q`-subset the
compression of `M` is self-adjoint on `ℝ^q` and obeys the same bound on the
transported net, so its operator norm is at most `2 * a` by
`GaussianGramConc.opNorm_le_two_mul_net_sup`. Two vectors that vanish off a
common set of at most `q` coordinates lie in one such subset after padding. Hence
`|⟪x, M y⟫| ≤ 2 * a * ‖x‖ * ‖y‖`.

Two sparse blocks of size at most `k` vanish off their union, which has at most
`min d (2 * k)` coordinates. This is the bilinear step of SDID `lem:blocks`.
-/

noncomputable section
open Finset
open scoped RealInnerProductSpace

namespace SparseNet

/-- The coordinate embedding that puts `u k` at coordinate `σ k`. -/
def embed {q d : ℕ} (σ : Fin q → Fin d) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ k, (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (EuclideanSpace.single (σ k) (1 : ℝ))

theorem embed_apply {q d : ℕ} (σ : Fin q → Fin d) (u : EuclideanSpace ℝ (Fin q)) :
    embed σ u = ∑ k, u k • EuclideanSpace.single (σ k) (1 : ℝ) := by
  simp [embed]

/-- An injective coordinate map gives an isometric embedding. -/
theorem inner_embed {q d : ℕ} {σ : Fin q → Fin d} (hσ : Function.Injective σ)
    (u u' : EuclideanSpace ℝ (Fin q)) : ⟪embed σ u, embed σ u'⟫ = ⟪u, u'⟫ := by
  have h := ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).comp σ hσ).inner_sum
    (fun k ↦ u k) (fun k ↦ u' k) univ
  rw [embed_apply, embed_apply]
  refine h.trans ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact sum_congr rfl fun k _ ↦ mul_comm _ _

theorem norm_embed {q d : ℕ} {σ : Fin q → Fin d} (hσ : Function.Injective σ)
    (u : EuclideanSpace ℝ (Fin q)) : ‖embed σ u‖ = ‖u‖ := by
  have h := inner_embed hσ u u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- A vector vanishing off the range of `σ` is the embedding of its restriction. -/
theorem embed_restrict {q d : ℕ} {σ : Fin q → Fin d} (hσ : Function.Injective σ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ∀ j, j ∉ Set.range σ → x j = 0) :
    embed σ (WithLp.toLp 2 fun k ↦ x (σ k)) = x := by
  have himg : ∑ j ∈ univ.image σ, x j • EuclideanSpace.single j (1 : ℝ) =
      ∑ k, x (σ k) • EuclideanSpace.single (σ k) (1 : ℝ) :=
    sum_image fun a _ b _ h ↦ hσ h
  have hsub : ∑ j ∈ univ.image σ, x j • EuclideanSpace.single j (1 : ℝ) =
      ∑ j, x j • EuclideanSpace.single j (1 : ℝ) :=
    sum_subset (subset_univ _) fun j _ hj ↦ by
      rw [hx j (fun ⟨k, hk⟩ ↦ hj (mem_image.mpr ⟨k, mem_univ _, hk⟩)), zero_smul]
  have hbasis : ∑ j, x j • EuclideanSpace.single j (1 : ℝ) = x := by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using h
  rw [embed_apply]
  exact himg.symm.trans (hsub.trans hbasis)

/-- GaussianGramConc lines 681–704: a `1/4`-net of the unit ball of `ℝ^q`
with at most `9 ^ q` points. -/
theorem exists_ball_net {q : ℕ} (hq : 0 < q) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin q)), (∀ v ∈ N, ‖v‖ ≤ 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin q), ‖x‖ ≤ 1 → ∃ v ∈ N, ‖x - v‖ ≤ 1 / 4) ∧
      N.card ≤ 9 ^ q := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have htb : TotallyBounded (euclideanBall (1 : ℝ) : Set (EuclideanSpace ℝ (Fin q))) :=
    euclideanBall_totallyBounded 1
  obtain ⟨N_net, hN_pack, hN_max⟩ := exists_maximal_packing (1 / 4 : ℝ) (by norm_num) htb
  have hN_ball : ∀ v ∈ N_net, ‖v‖ ≤ 1 := fun v hv ↦ by
    have hmem : v ∈ euclideanBall (1 : ℝ) := hN_pack.1 hv
    simpa [euclideanBall, Metric.mem_closedBall, dist_zero_right] using hmem
  have hN_cover : ∀ x : EuclideanSpace ℝ (Fin q), ‖x‖ ≤ 1 → ∃ v ∈ N_net, ‖x - v‖ ≤ 1 / 4 := by
    intro x hx
    by_cases hxN : x ∈ N_net
    · exact ⟨x, hxN, by simp⟩
    · have hmem : x ∈ euclideanBall (1 : ℝ) := by
        simpa [euclideanBall, Metric.mem_closedBall, dist_zero_right] using hx
      obtain ⟨v, hvN, hdist⟩ := hN_max x hmem hxN
      exact ⟨v, hvN, by simpa [dist_eq_norm] using hdist⟩
  have hN_card : (N_net.card : ℝ) ≤ (9 : ℝ) ^ q := by
    have h1 := packing_card_bound (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 4) hN_pack
    have h9 : (1 : ℝ) + 2 * 1 / (1 / 4) = 9 := by norm_num
    rw [h9, Fintype.card_fin] at h1
    exact h1
  exact ⟨N_net, hN_ball, hN_cover, by exact_mod_cast hN_card⟩

/-- On one support: if the transported ball net controls the quadratic form,
the compression has operator norm at most `2 * a`, which bounds the bilinear
form on that support. -/
theorem bilinear_on_support {q d : ℕ} {σ : Fin q → Fin d} (hσ : Function.Injective σ)
    (N0 : Finset (EuclideanSpace ℝ (Fin q))) (hball : ∀ v ∈ N0, ‖v‖ ≤ 1)
    (hcover : ∀ x : EuclideanSpace ℝ (Fin q), ‖x‖ ≤ 1 → ∃ v ∈ N0, ‖x - v‖ ≤ 1 / 4)
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 ≤ a) (hN : ∀ v ∈ N0, |⟪embed σ v, M (embed σ v)⟫| ≤ a)
    (x y : EuclideanSpace ℝ (Fin d)) (hx : ∀ j, j ∉ Set.range σ → x j = 0)
    (hy : ∀ j, j ∉ Set.range σ → y j = 0) :
    |⟪x, M y⟫| ≤ 2 * a * ‖x‖ * ‖y‖ := by
  let C : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    ContinuousLinearMap.adjoint (embed σ) ∘L M ∘L embed σ
  have hC : ∀ u u', ⟪u, C u'⟫ = ⟪embed σ u, M (embed σ u')⟫ := fun u u' ↦ by
    simp only [C, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have hMsym : ∀ z z', ⟪M z, z'⟫ = ⟪z, M z'⟫ := fun z z' ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.isSelfAdjoint_iff'.mp hM]
  have hCsym : ∀ u u', ⟪u, C u'⟫ = ⟪C u, u'⟫ := fun u u' ↦ by
    calc ⟪u, C u'⟫ = ⟪embed σ u, M (embed σ u')⟫ := hC u u'
      _ = ⟪M (embed σ u), embed σ u'⟫ := (hMsym _ _).symm
      _ = ⟪embed σ u', M (embed σ u)⟫ := real_inner_comm _ _
      _ = ⟪u', C u⟫ := (hC u' u).symm
      _ = ⟪C u, u'⟫ := real_inner_comm _ _
  have hNC : ∀ v ∈ N0, |⟪v, C v⟫| ≤ a := fun v hv ↦ by
    rw [hC]
    exact hN v hv
  have hCnorm : ‖C‖ ≤ 2 * a :=
    GaussianGramConc.opNorm_le_two_mul_net_sup C hCsym N0 hball hcover ha hNC
  have key : ∀ u u' : EuclideanSpace ℝ (Fin q),
      |⟪embed σ u, M (embed σ u')⟫| ≤ 2 * a * ‖embed σ u‖ * ‖embed σ u'‖ := by
    intro u u'
    rw [norm_embed hσ, norm_embed hσ, ← hC]
    calc |⟪u, C u'⟫| ≤ ‖u‖ * ‖C u'‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖C‖ * ‖u'‖) := mul_le_mul_of_nonneg_left (C.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖u‖ * (2 * a * ‖u'‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCnorm (norm_nonneg _))
            (norm_nonneg _)
      _ = 2 * a * ‖u‖ * ‖u'‖ := by ring
  have h := key (WithLp.toLp 2 fun k ↦ x (σ k)) (WithLp.toLp 2 fun k ↦ y (σ k))
  rwa [embed_restrict hσ x hx, embed_restrict hσ y hy] at h

/-- **A single sparse quadratic net.** For `1 ≤ q ≤ d` there is one set `N` of
at most `9 ^ q * d.choose q` vectors of norm at most one such that, for every
self-adjoint `M` with `|⟪v, M v⟫| ≤ a` on `N`, the bilinear form obeys
`|⟪x, M y⟫| ≤ 2 * a * ‖x‖ * ‖y‖` whenever `x` and `y` vanish off a common set of
at most `q` coordinates. -/
theorem exists_sparse_net {d q : ℕ} (hq : 1 ≤ q) (hqd : q ≤ d) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)), (∀ v ∈ N, ‖v‖ ≤ 1) ∧
      N.card ≤ 9 ^ q * d.choose q ∧
      ∀ M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d), IsSelfAdjoint M →
      ∀ a : ℝ, 0 ≤ a → (∀ v ∈ N, |⟪v, M v⟫| ≤ a) →
      ∀ (I : Finset (Fin d)) (x y : EuclideanSpace ℝ (Fin d)), I.card ≤ q →
        (∀ j ∉ I, x j = 0) → (∀ j ∉ I, y j = 0) →
        |⟪x, M y⟫| ≤ 2 * a * ‖x‖ * ‖y‖ := by
  obtain ⟨N0, hball, hcover, hcard⟩ := exists_ball_net (q := q) hq
  let N : Finset (EuclideanSpace ℝ (Fin d)) :=
    (powersetCard q (univ : Finset (Fin d))).attach.biUnion fun J ↦
      N0.image (embed (J.1.orderEmbOfFin (mem_powersetCard.mp J.2).2))
  have hNcard : N.card ≤ 9 ^ q * d.choose q := by
    refine (card_biUnion_le_card_mul _ _ (9 ^ q) fun J _ ↦ card_image_le.trans hcard).trans ?_
    rw [card_attach, card_powersetCard, card_univ, Fintype.card_fin, mul_comm]
  have hNball : ∀ v ∈ N, ‖v‖ ≤ 1 := by
    intro v hv
    obtain ⟨J, -, hJ⟩ := mem_biUnion.mp hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hJ
    rw [norm_embed (J.1.orderEmbOfFin _).injective]
    exact hball u hu
  refine ⟨N, hNball, hNcard, fun M hM a ha hN I x y hI hx hy ↦ ?_⟩
  obtain ⟨J, hIJ, -, hJ⟩ := exists_subsuperset_card_eq (subset_univ I) hI
    (by rw [card_univ, Fintype.card_fin]; exact hqd)
  have hJmem : J ∈ powersetCard q (univ : Finset (Fin d)) :=
    mem_powersetCard.mpr ⟨subset_univ _, hJ⟩
  have hrange : ∀ j, j ∉ Set.range (J.orderEmbOfFin hJ) → j ∉ I := fun j hj hjI ↦ by
    apply hj
    rw [range_orderEmbOfFin]
    exact hIJ hjI
  refine bilinear_on_support (J.orderEmbOfFin hJ).injective N0 hball hcover M hM ha
    (fun v hv ↦ hN _ (mem_biUnion.mpr ⟨⟨J, hJmem⟩, mem_attach _ _, mem_image_of_mem _ hv⟩))
    x y (fun j hj ↦ hx j (hrange j hj)) (fun j hj ↦ hy j (hrange j hj))

/-- Pairs of sparse blocks: with `q = min d (2 * k)`, two vectors supported on
their own sets of at most `k` coordinates vanish off the union, which has at
most `q` coordinates. -/
theorem exists_sparse_net_pair {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)), (∀ v ∈ N, ‖v‖ ≤ 1) ∧
      N.card ≤ 9 ^ min d (2 * k) * d.choose (min d (2 * k)) ∧
      ∀ M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d), IsSelfAdjoint M →
      ∀ a : ℝ, 0 ≤ a → (∀ v ∈ N, |⟪v, M v⟫| ≤ a) →
      ∀ (I₁ I₂ : Finset (Fin d)) (x y : EuclideanSpace ℝ (Fin d)),
        I₁.card ≤ k → I₂.card ≤ k → (∀ j ∉ I₁, x j = 0) → (∀ j ∉ I₂, y j = 0) →
        |⟪x, M y⟫| ≤ 2 * a * ‖x‖ * ‖y‖ := by
  obtain ⟨N, h1, h2, h3⟩ :=
    exists_sparse_net (d := d) (q := min d (2 * k)) (le_min (hk.trans hkd) (by omega))
      (min_le_left _ _)
  refine ⟨N, h1, h2, fun M hM a ha hN I₁ I₂ x y hI₁ hI₂ hx hy ↦
    h3 M hM a ha hN (I₁ ∪ I₂) x y ?_ ?_ ?_⟩
  · exact le_min ((card_le_univ _).trans_eq (Fintype.card_fin d))
      ((card_union_le _ _).trans (by omega))
  · exact fun j hj ↦ hx j fun h ↦ hj (mem_union_left _ h)
  · exact fun j hj ↦ hy j fun h ↦ hj (mem_union_right _ h)

end SparseNet
