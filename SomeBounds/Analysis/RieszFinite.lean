module

public import SomeBounds.Analysis.RieszBounded

/-! The continuous dual of real Lᵖ for 1 ≤ p < ∞ on a probability space. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology RieszBounded
open scoped ENNReal
namespace RieszFinite

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p q : ℝ≥0∞}

section Restrict
variable [Fact (1 ≤ p)]

omit [IsProbabilityMeasure μ] in
/-- The norm formula in terms of the pth moment, for finite p. -/
theorem norm_moment (hp : p ≠ ∞) (f : Lp ℝ p μ) :
    ‖f‖ = (∫ z, ‖f z‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹ := by
  have hp0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm hp0 hp,
      ENNReal.toReal_ofReal (by positivity)]

/-- Dominated convergence on bounded tests gives convergence in every finite Lᵖ. -/
theorem bounded_to_Lp (hp : p ≠ ∞) (u : ℕ → Lp ℝ ∞ μ) (f : Lp ℝ ∞ μ) (r : ℝ)
    (hr : ∀ j, ‖u j‖ ≤ r)
    (lim : ∀ᵐ z ∂μ, Tendsto (fun j => u j z) atTop (𝓝 (f z))) :
    let I := inclusion μ (show p ≤ ∞ from le_top)
    Tendsto (fun j => I (u j)) atTop (𝓝 (I f)) := by
  intro I
  let v (j : ℕ) := I (u j) - I f
  let F (j : ℕ) (z : Ω) := ‖v j z‖ ^ p.toReal
  have ae (j : ℕ) : ∀ᵐ z ∂μ, v j z = u j z - f z := by
    exact Lp.coeFn_sub (I (u j)) (I f)
  have pp : 0 < p.toReal := ENNReal.toReal_pos
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hF : Tendsto (fun j => ∫ z, F j z ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (r + ‖f‖) ^ p.toReal)
    · exact fun j => ((Lp.aestronglyMeasurable (v j)).norm.aemeasurable.pow_const _).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards [ae j, ae_le_lpNorm_exponent_top (Lp.memLp (u j)),
      ae_le_lpNorm_exponent_top (Lp.memLp f)] with z he hu hf
      unfold F
      rw [he, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      apply Real.rpow_le_rpow (norm_nonneg _) _ pp.le
      exact (norm_sub_le _ _).trans (add_le_add (hu.trans (hr j)) hf)
    · filter_upwards [ae_all_iff.mpr ae,lim] with z he hz
      have hh := (Real.continuous_rpow_const pp.le).continuousAt.tendsto.comp
        (hz.sub tendsto_const_nhds : Tendsto (fun j => u j z - f z) atTop (𝓝 (f z - f z))).norm
      simpa only [F, he, Function.comp_def, sub_self, norm_zero, Real.zero_rpow pp.ne'] using hh
  rw [integral_zero] at hF
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_moment hp]
  have hh := (Real.continuous_rpow_const (inv_nonneg.mpr pp.le)).continuousAt.tendsto.comp hF
  simpa only [Function.comp_def, Real.zero_rpow (inv_pos.mpr pp).ne'] using hh

/-- Restricting to bounded tests first gives an integrable representative. -/
theorem on_bounded_tests (hp : p ≠ ∞) (T : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ g : Lp ℝ 1 μ, ∀ f : Lp ℝ ∞ μ,
      T (inclusion μ (show p ≤ ∞ from le_top) f) = ∫ z, g z * f z ∂μ := by
  let M : Submodule ℝ (Lp ℝ ∞ μ) := ⊤
  let I := inclusion μ (show p ≤ ∞ from le_top)
  let L := T.toLinearMap.comp (I.toLinearMap.comp M.subtype)
  have h : BoundedLimits M L := by
    intro u f r hr lim
    exact ⟨Submodule.mem_top, (T.continuous.tendsto _).comp
      (bounded_to_Lp hp (fun n => (u n).val) f r hr lim)⟩
  obtain ⟨g, hg⟩ := bounded_representation M L h
  exact ⟨g, fun f => hg ⟨f, Submodule.mem_top⟩⟩

end Restrict

section Moments

/-- The bounded tests below use the signed power of a truncated weight. -/
private def signedPower (s t : ℝ) := if 0 ≤ t then |t| ^ s else -|t| ^ s

private theorem signedPower_norm (s t : ℝ) : ‖signedPower s t‖ = |t| ^ s := by
  unfold signedPower
  split <;> simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) s)]

private theorem signedPower_mul (s t : ℝ) (hs : 0 < s - 1) :
    t * signedPower (s - 1) t = ‖t‖ ^ s := by
  have hh : |t| ^ s = |t| ^ (s-1) * |t| := by
    convert Real.rpow_add_of_nonneg (abs_nonneg t) hs.le zero_le_one using 1 <;> simp
  rw [Real.norm_eq_abs, hh]
  unfold signedPower
  split
  · rename_i ht
    rw [abs_of_nonneg ht, mul_comm]
  · rename_i ht
    rw [abs_of_neg (lt_of_not_ge ht)]
    ring

private theorem moment_bound {a b I K : ℝ} (conj : a.HolderConjugate b)
    (hI : 0 ≤ I) (hK : 0 ≤ K) (h : I ≤ K * I ^ a⁻¹) :
    I ^ b⁻¹ ≤ K := by
  rcases hI.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow conj.symm.inv_pos.ne']
    exact hK
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hpos a⁻¹)
  rw [← Real.rpow_add hpos, conj.symm.inv_add_inv_eq_one, Real.rpow_one]
  exact h

variable [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]

/-- Testing with the signed (q−1)st power on each truncation gives
a uniform bound on its Lᵠ norm. Fatou then removes the truncation. -/
theorem dual_integrability (hp : p ≠ ∞) (hq : q ≠ ∞)
    (T : Lp ℝ p μ →L[ℝ] ℝ) (g : Lp ℝ 1 μ)
    (agree : ∀ f : Lp ℝ ∞ μ, T (inclusion μ (show p ≤ ∞ from le_top) f) =
      ∫ z, g z * f z ∂μ) : MemLp (⇑g) q μ := by
  have conj := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  let u (n : ℕ) (z : Ω) := if |g z| ≤ (n:ℝ) then g z else 0
  have meas (n : ℕ) : Measurable (u n) := by
    have hm := (Lp.stronglyMeasurable g).measurable
    exact Measurable.ite (measurableSet_le hm.abs measurable_const) hm measurable_const
  have size (n : ℕ) (z : Ω) : |u n z| ≤ (n:ℝ) := by
    unfold u
    split
    · assumption
    · simp
  have trunc (n : ℕ) : eLpNorm (u n) q μ ≤ ENNReal.ofReal ‖T‖ := by
    let s := q.toReal - 1
    have hs : 0 < s := conj.symm.sub_one_pos
    let w (z : Ω) := signedPower s (u n z)
    have hw : MemLp w ∞ μ := by
      apply MemLp.of_bound _ ((n:ℝ)^s)
      · exact Eventually.of_forall fun z =>
          (signedPower_norm s _).trans_le (Real.rpow_le_rpow (abs_nonneg _) (size n z) hs.le)
      · have hm := (meas n).abs.pow_const s
        exact (Measurable.ite (measurableSet_le measurable_const (meas n)) hm
          hm.neg).aestronglyMeasurable
    let f := hw.toLp w
    let x := inclusion μ (show p ≤ ∞ from le_top) f
    let I := ∫ z, ‖u n z‖ ^ q.toReal ∂μ
    have id1 : T x = I := by
      rw [show T x = _ from agree f]
      apply integral_congr_ae
      filter_upwards [hw.coeFn_toLp] with z hz
      rw [show f z = w z from hz]
      unfold w u
      split
      · exact signedPower_mul _ _ hs
      · simp [signedPower, Real.zero_rpow hs.ne', Real.zero_rpow conj.symm.ne_zero]
    have id2 : ‖x‖ = I ^ p.toReal⁻¹ := by
      rw [norm_moment hp]
      apply congrArg (fun a : ℝ => a ^ p.toReal⁻¹)
      apply integral_congr_ae
      filter_upwards [hw.coeFn_toLp] with z hz
      rw [show x z = w z from hz, signedPower_norm, ← Real.rpow_mul (abs_nonneg _),
          show s * p.toReal = q.toReal from conj.symm.sub_one_mul_conj, Real.norm_eq_abs]
    have hu : MemLp (u n) q μ := MemLp.of_bound (meas n).aestronglyMeasurable n
      (Eventually.of_forall fun z => size n z)
    rw [hu.eLpNorm_eq_integral_rpow_norm (ENNReal.HolderConjugate.ne_zero q p) hq]
    apply ENNReal.ofReal_le_ofReal
    have hi : 0 ≤ I := integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
    refine moment_bound conj hi (norm_nonneg T) ?_
    change I ≤ ‖T‖ * I ^ p.toReal⁻¹
    rw [← id2, ← id1]
    exact (le_abs_self _).trans (T.le_opNorm x)
  have lim : ∀ᵐ z ∂μ, Tendsto (fun n => u n z) atTop (𝓝 (g z)) := by
    refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    obtain ⟨N,hN⟩ := exists_nat_gt |g z|
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (ite_eq_left (hN.le.trans (Nat.cast_le.mpr hn))).symm
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ‖T‖))
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (meas n).aestronglyMeasurable) _
    (Lp.aestronglyMeasurable g) lim).trans (liminf_le_of_frequently_le' (.of_forall trunc))

/-- Every continuous real linear functional on Lᵖ, for finite p, is
integration against a function in the conjugate space. -/
theorem finite_representation (hp : p ≠ ∞) (T : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ g : Lp ℝ q μ, ∀ f : Lp ℝ p μ, T f = ∫ z, g z * f z ∂μ := by
  by_cases hq : q = ∞
  · have hp1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one q p).mp hq
    subst q p
    obtain ⟨g, _, hg⟩ := l1Representation μ T
    exact ⟨g, hg⟩
  obtain ⟨g,hg⟩ := on_bounded_tests hp T
  have mem := dual_integrability hp hq T g hg
  let v := mem.toLp (⇑g)
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let B := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p v
  have eq (f : Lp ℝ p μ) : B f = ∫ z, v z * f z ∂μ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral v f
  have agree : ∀ f : Lp ℝ p μ, T f = B f := by
    refine Lp.induction hp (fun f => T f = B f) ?_ ?_ ?_
    · intro c s hs ht
      let u := indicatorConstLp ∞ hs ht.ne c
      have he : inclusion μ (show p ≤ ∞ from le_top) u =
          indicatorConstLp p hs ht.ne c :=
        inclusion_indicatorConstLp le_top hs ht.ne c
      rw [Lp.simpleFunc.coe_indicatorConst, ← he, hg, eq]
      apply integral_congr_ae
      filter_upwards [mem.coeFn_toLp] with z hv
      exact congrArg₂ (· * ·) hv.symm rfl
    · intro f g hf hg _ hf' hg'
      rw [map_add, map_add, hf', hg']
    · exact isClosed_eq T.continuous B.continuous
  exact ⟨v, fun f => (agree f).trans (eq f)⟩

end Moments
end RieszFinite
