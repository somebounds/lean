import SomeBounds.Concentration.BoundedVPlus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# $L_q$ Efron–Stein bounds from Boucheron–Lugosi–Massart, Theorem 15.5

The $L_q$ Efron–Stein bounds below hold for pointwise bounded measurable statistics on
product probability spaces `Measure.pi P` and all real $q \ge 2$.

1. **$\phi_p$-entropy subadditivity** (`phiEntropy_subadditive`) for $\phi_p(x) = x^p$
   with $p \in (1, 2]$ on `Measure.pi P`, proved via joint convexity of the Bregman
   divergence $D_p(u, v) = u^p + (p - 1) v^p - p v^{p-1} u$ on $[0, \infty)^2$.
2. **One-coordinate power-entropy bound** (`phiEntropy_pos_part_le_vPlus`) for
   $Z_+^{q-1}$ with $p = q / (q - 1) \in (1, 2]$, yielding
   $$\mathbb{E}[Z_+^q] - (\mathbb{E}[Z_+^{q-1}])^{q/(q-1)} \le q\,\mathbb{E}[Z_+^{q-2} V^+].$$
3. **One-sided $L_q$ Efron–Stein inequality (BLM Theorem 15.5)** (`lq_efronStein_pos`)
   for all real $q \ge 2$:
   $$(\mathbb{E}[Z_+^q])^{1/q} \le \sqrt{\kappa q}\,(\mathbb{E}[(V^+)^{q/2}])^{1/q}$$
   where $\kappa = (1 - e^{-1/2})^{-1}$ is twice the book's $\kappa$.
   `lq_efronStein_pos_kappa3` rounds this constant up to 3.
4. **Symmetric negative-tail version** (`lq_efronStein_neg`) using `vMinus P U = vPlus P (-U)`
   and **two-sided $L_q$ Efron–Stein bounds** (`lq_efronStein_abs`,
   `lq_efronStein_sym`) in terms of $V^+$, $V^-$, and the full replacement variance `vSym`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators

noncomputable section

namespace PositiveReplacement

section BregmanConvexity

/-- The Bregman divergence of $\phi_p(x) = x^p$ on $[0, \infty)^2$:
$D_p(u, v) = u^p + (p - 1) v^p - p v^{p-1} u$. -/
def bregmanPow (p u v : ℝ) : ℝ :=
  u ^ p + (p - 1) * v ^ p - p * v ^ (p - 1) * u

/-- For $p \in (1, 2]$ and $u, v > 0$, the quadratic form of the Hessian of `bregmanPow p`
is nonnegative. -/
private lemma bregmanPow_hessian_nonneg {p u v du dv : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hu : 0 < u) (hv : 0 < v) :
    0 ≤ p * (p - 1) * (u ^ (p - 2) * du ^ 2 - 2 * v ^ (p - 2) * du * dv +
      v ^ (p - 3) * ((p - 1) * v + (2 - p) * u) * dv ^ 2) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  apply mul_nonneg (mul_nonneg hp_pos.le hp1_pos.le)
  have hup : 0 < u ^ (p - 2) := rpow_pos_of_pos hu _
  have hsq : u ^ (p - 2) * du ^ 2 - 2 * v ^ (p - 2) * du * dv +
      v ^ (p - 3) * ((p - 1) * v + (2 - p) * u) * dv ^ 2 =
      u ^ (p - 2) * (du - v ^ (p - 2) / u ^ (p - 2) * dv) ^ 2 +
      (v ^ (p - 3) * ((p - 1) * v + (2 - p) * u) - (v ^ (p - 2)) ^ 2 / u ^ (p - 2)) * dv ^ 2 := by
    field_simp [hup.ne']
    ring
  rw [hsq]
  apply add_nonneg (mul_nonneg hup.le (sq_nonneg _))
  apply mul_nonneg _ (sq_nonneg _)
  have hyoung : v ^ (p - 1) ≤ (p - 1) * (u ^ (p - 2) * v) + (2 - p) * u ^ (p - 1) := by
    by_cases hpeq : p = 2
    · subst hpeq; norm_num
    · have h1 : 0 ≤ p - 1 := by linarith
      have h2 : 0 ≤ 2 - p := by linarith
      have hsum : (p - 1) + (2 - p) = 1 := by ring
      have hge := Real.geom_mean_le_arith_mean2_weighted h1 h2
        (mul_nonneg hup.le hv.le) (rpow_nonneg hu.le (p - 1)) hsum
      refine le_trans ?_ hge
      rw [mul_rpow hup.le hv.le, ← rpow_mul hu.le, ← rpow_mul hu.le]
      rw [mul_assoc, mul_comm (v ^ (p - 1)), ← mul_assoc, ← rpow_add hu]
      have hexp : (p - 2) * (p - 1) + (p - 1) * (2 - p) = 0 := by ring
      rw [hexp, rpow_zero, one_mul]
  rw [sub_nonneg, div_le_iff₀ hup]
  have h1 : (v ^ (p - 2)) ^ 2 = v ^ (p - 3) * v ^ (p - 1) := by
    rw [sq, ← rpow_add hv, ← rpow_add hv]
    congr 1; ring
  rw [h1]
  have h2 : v ^ (p - 3) * ((p - 1) * v + (2 - p) * u) * u ^ (p - 2) =
      v ^ (p - 3) * ((p - 1) * (u ^ (p - 2) * v) + (2 - p) * u ^ (p - 1)) := by
    have hu1 : u * u ^ (p - 2) = u ^ (p - 1) := by
      rw [show p - 1 = 1 + (p - 2) by ring, rpow_add hu, rpow_one]
    calc v ^ (p - 3) * ((p - 1) * v + (2 - p) * u) * u ^ (p - 2)
        = v ^ (p - 3) * ((p - 1) * (u ^ (p - 2) * v) + (2 - p) * (u * u ^ (p - 2))) := by ring
      _ = v ^ (p - 3) * ((p - 1) * (u ^ (p - 2) * v) + (2 - p) * u ^ (p - 1)) := by rw [hu1]
  rw [h2]
  exact mul_le_mul_of_nonneg_left hyoung (rpow_nonneg hv.le _)

/-- Joint convexity of `bregmanPow p` on $(0, \infty)^2$ for $p \in (1, 2]$. -/
private lemma convexOn_bregmanPow_Ioi {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (fun x : ℝ × ℝ => bregmanPow p x.1 x.2) := by
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), ?_⟩
  intro x hx y hy a b ha hb hab
  let u : ℝ → ℝ := fun t => x.1 + t * (y.1 - x.1)
  let v : ℝ → ℝ := fun t => x.2 + t * (y.2 - x.2)
  let g : ℝ → ℝ := fun t => bregmanPow p (u t) (v t)
  have hu_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < u t := by
    intro t ⟨ht0, ht1⟩
    have : u t = (1 - t) * x.1 + t * y.1 := by dsimp [u]; ring
    rw [this]
    by_cases ht : t = 0
    · subst ht; simpa using hx.1
    · have ht' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      linarith [mul_nonneg (sub_nonneg.mpr ht1) hx.1.le, mul_pos ht' hy.1]
  have hv_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < v t := by
    intro t ⟨ht0, ht1⟩
    have : v t = (1 - t) * x.2 + t * y.2 := by dsimp [v]; ring
    rw [this]
    by_cases ht : t = 0
    · subst ht; simpa using hx.2
    · have ht' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      linarith [mul_nonneg (sub_nonneg.mpr ht1) hx.2.le, mul_pos ht' hy.2]
  have hdu : ∀ t, HasDerivAt u (y.1 - x.1) t := fun t => by
    simpa [u] using (hasDerivAt_id t |>.mul_const (y.1 - x.1)).const_add x.1
  have hdv : ∀ t, HasDerivAt v (y.2 - x.2) t := fun t => by
    simpa [v] using (hasDerivAt_id t |>.mul_const (y.2 - x.2)).const_add x.2
  let g' : ℝ → ℝ := fun t =>
    p * (u t ^ (p - 1) - v t ^ (p - 1)) * (y.1 - x.1) +
    p * (p - 1) * v t ^ (p - 2) * (v t - u t) * (y.2 - x.2)
  let g'' : ℝ → ℝ := fun t =>
    p * (p - 1) * (u t ^ (p - 2) * (y.1 - x.1) ^ 2 -
      2 * v t ^ (p - 2) * (y.1 - x.1) * (y.2 - x.2) +
      v t ^ (p - 3) * ((p - 1) * v t + (2 - p) * u t) * (y.2 - x.2) ^ 2)
  have hg1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have hu0 := (hu_pos t ht).ne'
    have hv0 := (hv_pos t ht).ne'
    have h1 : HasDerivAt (fun t => u t ^ p) (p * u t ^ (p - 1) * (y.1 - x.1)) t := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hdu t).rpow_const (p := p) (Or.inl hu0)
    have h2 : HasDerivAt (fun t => (p - 1) * v t ^ p)
        ((p - 1) * (p * v t ^ (p - 1) * (y.2 - x.2))) t := by
      have hv' := (hdv t).rpow_const (p := p) (Or.inl hv0)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hv'.const_mul (p - 1)
    have h3 : HasDerivAt (fun t => p * v t ^ (p - 1) * u t)
        ((p * ((p - 1) * v t ^ (p - 1 - 1) * (y.2 - x.2))) * u t +
          (p * v t ^ (p - 1)) * (y.1 - x.1)) t := by
      have hv' : HasDerivAt (fun t => p * v t ^ (p - 1))
          (p * ((p - 1) * v t ^ (p - 1 - 1) * (y.2 - x.2))) t := by
        have := (hdv t).rpow_const (p := p - 1) (Or.inl hv0)
        simpa [mul_comm, mul_left_comm, mul_assoc] using this.const_mul p
      exact hv'.mul (hdu t)
    have hcomb := (h1.add h2).sub h3
    have hv_pow : v t ^ (p - 1) = v t ^ (p - 2) * v t := by
      have he : p - 1 = (p - 2) + 1 := by ring
      rw [he, rpow_add (hv_pos t ht), rpow_one]
    have hval : p * u t ^ (p - 1) * (y.1 - x.1) +
        (p - 1) * (p * v t ^ (p - 1) * (y.2 - x.2)) -
        (p * ((p - 1) * v t ^ (p - 1 - 1) * (y.2 - x.2)) * u t +
          p * v t ^ (p - 1) * (y.1 - x.1)) = g' t := by
      have hexp : p - 1 - 1 = p - 2 := by ring
      rw [hexp]
      dsimp [g']
      rw [hv_pow]
      ring
    rw [hval] at hcomb
    exact hcomb
  have hg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := by
    intro t ht
    have hu0 := (hu_pos t ht).ne'
    have hv0 := (hv_pos t ht).ne'
    have hA : HasDerivAt (fun t => p * (u t ^ (p - 1) - v t ^ (p - 1)) * (y.1 - x.1))
        (p * ((p - 1) * u t ^ (p - 1 - 1) * (y.1 - x.1) -
          (p - 1) * v t ^ (p - 1 - 1) * (y.2 - x.2)) * (y.1 - x.1)) t := by
      have hu' := (hdu t).rpow_const (p := p - 1) (Or.inl hu0)
      have hv' := (hdv t).rpow_const (p := p - 1) (Or.inl hv0)
      have := ((hu'.sub hv').const_mul p).mul_const (y.1 - x.1)
      convert this using 1
      ring
    have hB : HasDerivAt (fun t => p * (p - 1) * v t ^ (p - 2) * (v t - u t) * (y.2 - x.2))
        (((p * (p - 1) * ((p - 2) * v t ^ (p - 2 - 1) * (y.2 - x.2))) * (v t - u t) +
          (p * (p - 1) * v t ^ (p - 2)) * ((y.2 - x.2) - (y.1 - x.1))) * (y.2 - x.2)) t := by
      have hv' : HasDerivAt (fun t => p * (p - 1) * v t ^ (p - 2))
          (p * (p - 1) * ((p - 2) * v t ^ (p - 2 - 1) * (y.2 - x.2))) t := by
        have := (hdv t).rpow_const (p := p - 2) (Or.inl hv0)
        simpa [mul_comm, mul_left_comm, mul_assoc] using this.const_mul (p * (p - 1))
      exact (hv'.mul ((hdv t).sub (hdu t))).mul_const (y.2 - x.2)
    have hcomb := hA.add hB
    have hv_pow : v t ^ (p - 2) = v t ^ (p - 3) * v t := by
      have he : p - 2 = (p - 3) + 1 := by ring
      rw [he, rpow_add (hv_pos t ht), rpow_one]
    have hval : p * ((p - 1) * u t ^ (p - 1 - 1) * (y.1 - x.1) -
          (p - 1) * v t ^ (p - 1 - 1) * (y.2 - x.2)) * (y.1 - x.1) +
        ((p * (p - 1) * ((p - 2) * v t ^ (p - 2 - 1) * (y.2 - x.2))) * (v t - u t) +
          (p * (p - 1) * v t ^ (p - 2)) * ((y.2 - x.2) - (y.1 - x.1))) * (y.2 - x.2) =
        g'' t := by
      have he1 : p - 1 - 1 = p - 2 := by ring
      have he2 : p - 2 - 1 = p - 3 := by ring
      rw [he1, he2]
      dsimp [g'']
      rw [hv_pow]
      ring
    rw [hval] at hcomb
    exact hcomb
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    apply convexOn_of_deriv2_nonneg (convex_Icc 0 1)
    · exact fun t ht => (hg1 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg1 t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hderiv : deriv g =ᶠ[𝓝 t] g' := by
        filter_upwards [isOpen_Ioo.mem_nhds (by simpa [interior_Icc] using ht)] with s hs
        exact (hg1 s (Set.Ioo_subset_Icc_self hs)).deriv
      exact ((hg2 t (interior_subset ht)).congr_of_eventuallyEq hderiv).differentiableAt.differentiableWithinAt
    · intro t ht
      have hderiv : deriv g =ᶠ[𝓝 t] g' := by
        filter_upwards [isOpen_Ioo.mem_nhds (by simpa [interior_Icc] using ht)] with s hs
        exact (hg1 s (Set.Ioo_subset_Icc_self hs)).deriv
      have h2 : deriv (deriv g) t = g'' t :=
        ((hg2 t (interior_subset ht)).congr_of_eventuallyEq hderiv).deriv
      change 0 ≤ deriv (deriv g) t
      rw [h2]
      exact bregmanPow_hessian_nonneg hp1 hp2 (hu_pos t (interior_subset ht))
        (hv_pos t (interior_subset ht))
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hineq := hconv.2 hmem0 hmem1 ha hb hab
  have ha1 : a = 1 - b := by linarith
  have hgu : u b = a * x.1 + b * y.1 := by dsimp [u]; rw [ha1]; ring
  have hgv : v b = a * x.2 + b * y.2 := by dsimp [v]; rw [ha1]; ring
  simpa [g, u, v, hgu, hgv] using hineq

/-- Continuity of `bregmanPow p` on $\mathbb{R} \times \mathbb{R}$ for $p > 1$. -/
private lemma continuous_bregmanPow {p : ℝ} (hp1 : 1 < p) :
    Continuous (fun z : ℝ × ℝ => bregmanPow p z.1 z.2) := by
  unfold bregmanPow
  have hp0 : 0 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  exact ((continuous_fst.rpow_const (fun _ => Or.inr hp0.le)).add
    (continuous_const.mul (continuous_snd.rpow_const (fun _ => Or.inr hp0.le)))).sub
    ((continuous_const.mul (continuous_snd.rpow_const (fun _ => Or.inr hp1'.le))).mul
      continuous_fst)

/-- Joint convexity of `bregmanPow p` on $[0, \infty)^2$ for $p \in (1, 2]$. -/
theorem convexOn_bregmanPow {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ConvexOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (fun x : ℝ × ℝ => bregmanPow p x.1 x.2) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩
  intro x hx y hy a b ha hb hab
  have hcont := continuous_bregmanPow hp1
  have hlin1 : Continuous (fun ε : ℝ => (a * (x.1 + ε) + b * (y.1 + ε),
      a * (x.2 + ε) + b * (y.2 + ε))) :=
    ((continuous_const.mul (continuous_const.add continuous_id)).add
      (continuous_const.mul (continuous_const.add continuous_id))).prodMk
    ((continuous_const.mul (continuous_const.add continuous_id)).add
      (continuous_const.mul (continuous_const.add continuous_id)))
  have hlim_lhs : Tendsto (fun ε : ℝ => bregmanPow p (a * (x.1 + ε) + b * (y.1 + ε))
      (a * (x.2 + ε) + b * (y.2 + ε))) (𝓝[>] 0)
      (𝓝 (bregmanPow p (a * x.1 + b * y.1) (a * x.2 + b * y.2))) := by
    have hc : Continuous (fun ε : ℝ => bregmanPow p (a * (x.1 + ε) + b * (y.1 + ε))
        (a * (x.2 + ε) + b * (y.2 + ε))) := hcont.comp hlin1
    have h0 := (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    simpa only [add_zero] using h0
  have hshiftx : Continuous (fun ε : ℝ => (x.1 + ε, x.2 + ε)) :=
    (continuous_const.add continuous_id).prodMk (continuous_const.add continuous_id)
  have hshifty : Continuous (fun ε : ℝ => (y.1 + ε, y.2 + ε)) :=
    (continuous_const.add continuous_id).prodMk (continuous_const.add continuous_id)
  have hlim_rhs : Tendsto (fun ε : ℝ => a * bregmanPow p (x.1 + ε) (x.2 + ε) +
      b * bregmanPow p (y.1 + ε) (y.2 + ε)) (𝓝[>] 0)
      (𝓝 (a * bregmanPow p x.1 x.2 + b * bregmanPow p y.1 y.2)) := by
    have hc : Continuous (fun ε : ℝ => a * bregmanPow p (x.1 + ε) (x.2 + ε) +
        b * bregmanPow p (y.1 + ε) (y.2 + ε)) :=
      (continuous_const.mul (hcont.comp hshiftx)).add (continuous_const.mul (hcont.comp hshifty))
    simpa only [add_zero] using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  apply le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hx' : (x.1 + ε, x.2 + ε) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨add_pos_of_nonneg_of_pos hx.1 hε, add_pos_of_nonneg_of_pos hx.2 hε⟩
  have hy' : (y.1 + ε, y.2 + ε) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨add_pos_of_nonneg_of_pos hy.1 hε, add_pos_of_nonneg_of_pos hy.2 hε⟩
  simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
    (convexOn_bregmanPow_Ioi hp1 hp2).2 hx' hy' ha hb hab

/-- Pointwise nonnegativity of `bregmanPow p` on $[0, \infty)^2$ for $p > 1$. -/
theorem bregmanPow_nonneg {p u v : ℝ} (hp1 : 1 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ bregmanPow p u v := by
  unfold bregmanPow
  have hp0 : 0 < p := by linarith
  have h1 : 0 ≤ 1 / p := by positivity
  have h2 : 0 ≤ (p - 1) / p := by linarith [div_nonneg (sub_nonneg.mpr hp1.le) hp0.le]
  have hsum : 1 / p + (p - 1) / p = 1 := by field_simp; ring
  have hyoung := Real.geom_mean_le_arith_mean2_weighted h1 h2
    (rpow_nonneg hu p) (rpow_nonneg hv p) hsum
  rw [← rpow_mul hu, ← rpow_mul hv] at hyoung
  have he1 : p * (1 / p) = 1 := by field_simp
  have he2 : p * ((p - 1) / p) = p - 1 := by field_simp
  rw [he1, he2, rpow_one] at hyoung
  have hmul := mul_le_mul_of_nonneg_left hyoung hp0.le
  have hlin : p * (1 / p * u ^ p + (p - 1) / p * v ^ p) = u ^ p + (p - 1) * v ^ p := by
    field_simp
  linarith

end BregmanConvexity

section PhiEntropy

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_sum_finset μ s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- The $\phi_p$-entropy of a nonnegative function $f$ under a measure $\mu$:
$\mathrm{Ent}_p(f) = \int f^p \, d\mu - (\int f \, d\mu)^p$. -/
def phiEntropy (p : ℝ) {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  (∫ x, (f x) ^ p ∂μ) - (∫ x, f x ∂μ) ^ p

private lemma phiEntropy_abs_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {p M : ℝ} (hp0 : 0 ≤ p) {f : α → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_bdd : ∀ x, f x ≤ M) :
    |phiEntropy p ν f| ≤ 2 * (max M 0) ^ p := by
  unfold phiEntropy
  have h1 : 0 ≤ ∫ x, (f x) ^ p ∂ν := integral_nonneg fun x => rpow_nonneg (hf_nn x) p
  have h2 : (∫ x, (f x) ^ p ∂ν) ≤ (max M 0) ^ p := by
    have := integral_mono_of_nonneg (ae_of_all _ fun x => rpow_nonneg (hf_nn x) p)
      (integrable_const ((max M 0) ^ p) : Integrable _ ν)
      (ae_of_all _ fun x => rpow_le_rpow (hf_nn x) ((hf_bdd x).trans (le_max_left M 0)) hp0)
    simpa [integral_const, probReal_univ] using this
  have h3 : 0 ≤ (∫ x, f x ∂ν) ^ p := rpow_nonneg (integral_nonneg hf_nn) p
  have h4 : (∫ x, f x ∂ν) ^ p ≤ (max M 0) ^ p := by
    apply rpow_le_rpow (integral_nonneg hf_nn) _ hp0
    have := integral_mono_of_nonneg (ae_of_all _ hf_nn) (integrable_const (max M 0) : Integrable _ ν)
      (ae_of_all _ fun x => (hf_bdd x).trans (le_max_left M 0))
    simpa [integral_const, probReal_univ] using this
  rw [abs_le]; constructor <;> linarith

/-- Express `phiEntropy` of a nonnegative function as the integral of `bregmanPow`
against its mean. -/
lemma phiEntropy_eq_integral_bregmanPow {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {p : ℝ} (hp1 : 1 < p) {f : α → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hfp : Integrable (fun x => (f x) ^ p) μ) :
    phiEntropy p μ f = ∫ x, bregmanPow p (f x) (∫ y, f y ∂μ) ∂μ := by
  unfold phiEntropy bregmanPow
  set m := ∫ y, f y ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg hf_nn
  have h1 : Integrable (fun _ : α => (p - 1) * m ^ p) μ := integrable_const _
  have h2 : Integrable (fun x => p * m ^ (p - 1) * f x) μ := hf.const_mul _
  have hadd : Integrable (fun x => (f x) ^ p + (p - 1) * m ^ p) μ := hfp.add h1
  rw [integral_sub hadd h2, integral_add hfp h1, integral_const, probReal_univ, one_smul,
    integral_const_mul]
  change (∫ x, (f x) ^ p ∂μ) - m ^ p =
    (∫ x, (f x) ^ p ∂μ) + (p - 1) * m ^ p - p * m ^ (p - 1) * m
  have hm_pow : m ^ (p - 1) * m = m ^ p := by
    by_cases hm0 : m = 0
    · rw [hm0, mul_zero, zero_rpow (by linarith)]
    · have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
      conv_rhs => rw [show p = (p - 1) + 1 by ring, rpow_add hm_pos, rpow_one]
  calc (∫ x, (f x) ^ p ∂μ) - m ^ p
      = (∫ x, (f x) ^ p ∂μ) + (p - 1) * m ^ p - p * m ^ p := by ring
    _ = (∫ x, (f x) ^ p ∂μ) + (p - 1) * m ^ p - p * (m ^ (p - 1) * m) := by rw [hm_pow]
    _ = (∫ x, (f x) ^ p ∂μ) + (p - 1) * m ^ p - p * m ^ (p - 1) * m := by ring

/-- Bounded nonnegative measurable functions are integrable, as are their $p$-th powers. -/
private lemma integrable_rpow_of_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {p M : ℝ} (hp : 0 ≤ p)
    (mf : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_bdd : ∀ x, f x ≤ M) :
    Integrable (fun x => (f x) ^ p) μ := by
  refine (integrable_const ((max M 0) ^ p)).mono' (mf.pow_const p).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (rpow_nonneg (hf_nn x) p)]
  exact rpow_le_rpow (hf_nn x) ((hf_bdd x).trans (le_max_left M 0)) hp

/-- Two-factor subadditivity of $\phi_p$-entropy for $p \in (1, 2]$ on a product
of probability spaces. -/
theorem phiEntropy_subadditive_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {W : α × β → ℝ} {M : ℝ}
    (mW : Measurable W) (hW_nn : ∀ x, 0 ≤ W x) (hW_bdd : ∀ x, W x ≤ M) :
    phiEntropy p (μ.prod ν) W ≤
      (∫ a, phiEntropy p ν (fun b => W (a, b)) ∂μ) +
      (∫ b, phiEntropy p μ (fun a => W (a, b)) ∂ν) := by
  have hp0 : 0 ≤ p := by linarith
  have hM : 0 ≤ max M 0 := le_max_right M 0
  have hW_int : Integrable W (μ.prod ν) := by
    refine (integrable_const (max M 0)).mono' mW.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hW_nn x)]
    exact (hW_bdd x).trans (le_max_left M 0)
  have hWp_int : Integrable (fun x => (W x) ^ p) (μ.prod ν) :=
    integrable_rpow_of_bounded hp0 mW hW_nn hW_bdd
  -- Marginal expectations
  let g : α → ℝ := fun a => ∫ b, W (a, b) ∂ν
  let h : β → ℝ := fun b => ∫ a, W (a, b) ∂μ
  have mg : Measurable g := mW.stronglyMeasurable.integral_prod_right'.measurable
  have mh : Measurable h := mW.stronglyMeasurable.integral_prod_left'.measurable
  have hg_nn : ∀ a, 0 ≤ g a := fun a => integral_nonneg fun b => hW_nn (a, b)
  have hh_nn : ∀ b, 0 ≤ h b := fun b => integral_nonneg fun a => hW_nn (a, b)
  have hg_bdd : ∀ a, g a ≤ max M 0 := fun a => by
    have hle := integral_mono_of_nonneg (ae_of_all _ fun b => hW_nn (a, b))
      (integrable_const (max M 0) : Integrable _ ν)
      (ae_of_all _ fun b => (hW_bdd (a, b)).trans (le_max_left M 0))
    simpa [integral_const, probReal_univ] using hle
  have hh_bdd : ∀ b, h b ≤ max M 0 := fun b => by
    have hle := integral_mono_of_nonneg (ae_of_all _ fun a => hW_nn (a, b))
      (integrable_const (max M 0) : Integrable _ μ)
      (ae_of_all _ fun a => (hW_bdd (a, b)).trans (le_max_left M 0))
    simpa [integral_const, probReal_univ] using hle
  have hg_int : Integrable g μ := hW_int.integral_prod_left
  have hh_int : Integrable h ν := hW_int.integral_prod_right
  have hgp_int : Integrable (fun a => (g a) ^ p) μ :=
    integrable_rpow_of_bounded hp0 mg hg_nn hg_bdd
  have hD_bdd : ∀ (u v : ℝ), 0 ≤ u → u ≤ max M 0 → 0 ≤ v → v ≤ max M 0 →
      |bregmanPow p u v| ≤ (max M 0) ^ p + (p - 1) * (max M 0) ^ p +
        p * (max M 0) ^ (p - 1) * max M 0 := by
    intro u v hu huM hv hvM
    rw [abs_of_nonneg (bregmanPow_nonneg hp1 hu hv)]
    unfold bregmanPow
    have h1 : u ^ p ≤ (max M 0) ^ p := rpow_le_rpow hu huM hp0
    have h2 : (p - 1) * v ^ p ≤ (p - 1) * (max M 0) ^ p :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hv hvM hp0) (by linarith)
    have h3 : 0 ≤ p * v ^ (p - 1) * u :=
      mul_nonneg (mul_nonneg (by linarith) (rpow_nonneg hv _)) hu
    have h4 : 0 ≤ p * (max M 0) ^ (p - 1) * max M 0 :=
      mul_nonneg (mul_nonneg (by linarith) (rpow_nonneg hM _)) hM
    linarith
  have hD_prod_int : Integrable (fun x : α × β => bregmanPow p (W x) (h x.2)) (μ.prod ν) := by
    refine (integrable_const ((max M 0) ^ p + (p - 1) * (max M 0) ^ p +
      p * (max M 0) ^ (p - 1) * max M 0)).mono' ?_ ?_
    · exact ((continuous_bregmanPow hp1).measurable.comp (mW.prodMk (mh.comp measurable_snd))).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs]
      exact hD_bdd _ _ (hW_nn x) ((hW_bdd x).trans (le_max_left M 0)) (hh_nn x.2) (hh_bdd x.2)
  have hjensen : ∀ a, bregmanPow p (g a) (∫ b, h b ∂ν) ≤
      ∫ b, bregmanPow p (W (a, b)) (h b) ∂ν := by
    intro a
    have hWa_int : Integrable (fun b => W (a, b)) ν := by
      refine (integrable_const (max M 0)).mono'
        (mW.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun b => ?_)
      rw [Real.norm_of_nonneg (hW_nn (a, b))]
      exact (hW_bdd (a, b)).trans (le_max_left M 0)
    have hpair_int : Integrable (fun b => (W (a, b), h b)) ν := hWa_int.prodMk hh_int
    have hcomp_int : Integrable (fun b => bregmanPow p (W (a, b)) (h b)) ν := by
      refine (integrable_const ((max M 0) ^ p + (p - 1) * (max M 0) ^ p +
        p * (max M 0) ^ (p - 1) * max M 0)).mono' ?_ ?_
      · exact ((continuous_bregmanPow hp1).measurable.comp
          ((mW.comp (measurable_const.prodMk measurable_id)).prodMk mh)).aestronglyMeasurable
      · filter_upwards with b
        rw [Real.norm_eq_abs]
        exact hD_bdd _ _ (hW_nn (a, b)) ((hW_bdd (a, b)).trans (le_max_left M 0))
          (hh_nn b) (hh_bdd b)
    have hj := ConvexOn.map_integral_le (f := fun b => (W (a, b), h b))
      (convexOn_bregmanPow hp1 hp2)
      (continuous_bregmanPow hp1).continuousOn (isClosed_Ici.prod isClosed_Ici)
      (ae_of_all _ fun b => ⟨hW_nn (a, b), hh_nn b⟩) hpair_int hcomp_int
    have hint_prod : (∫ b, (W (a, b), h b) ∂ν) = (g a, ∫ b, h b ∂ν) :=
      Prod.ext (by
        have := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.fst ℝ ℝ ℝ) hpair_int
        simpa [g] using this.symm)
        (by
        have := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.snd ℝ ℝ ℝ) hpair_int
        simpa using this.symm)
    simpa [hint_prod] using hj
  -- Step 2: Integrate `hjensen` over `a` with respect to `μ`.
  have hmean_eq : (∫ b, h b ∂ν) = ∫ a, g a ∂μ := by
    calc (∫ b, h b ∂ν) = ∫ x, W x ∂(μ.prod ν) := (integral_prod_symm W hW_int).symm
      _ = ∫ a, g a ∂μ := integral_prod W hW_int
  have hD_lhs_int : Integrable (fun a => bregmanPow p (g a) (∫ b, h b ∂ν)) μ := by
    refine (integrable_const ((max M 0) ^ p + (p - 1) * (max M 0) ^ p +
      p * (max M 0) ^ (p - 1) * max M 0)).mono' ?_ ?_
    · exact ((continuous_bregmanPow hp1).measurable.comp (mg.prodMk measurable_const)).aestronglyMeasurable
    · filter_upwards with a
      rw [Real.norm_eq_abs]
      have hm_nn : 0 ≤ ∫ b, h b ∂ν := integral_nonneg hh_nn
      have hm_bdd : (∫ b, h b ∂ν) ≤ max M 0 := by
        have hle := integral_mono_of_nonneg (ae_of_all _ hh_nn) (integrable_const (max M 0) : Integrable _ ν)
          (ae_of_all _ hh_bdd)
        simpa [integral_const, probReal_univ] using hle
      exact hD_bdd _ _ (hg_nn a) (hg_bdd a) hm_nn hm_bdd
  have hmain : phiEntropy p μ g ≤ ∫ b, phiEntropy p μ (fun a => W (a, b)) ∂ν := by
    rw [phiEntropy_eq_integral_bregmanPow μ hp1 hg_nn hg_int hgp_int]
    calc (∫ a, bregmanPow p (g a) (∫ a', g a' ∂μ) ∂μ)
        = ∫ a, bregmanPow p (g a) (∫ b, h b ∂ν) ∂μ := by simp_rw [hmean_eq]
      _ ≤ ∫ a, (∫ b, bregmanPow p (W (a, b)) (h b) ∂ν) ∂μ :=
          integral_mono hD_lhs_int hD_prod_int.integral_prod_left hjensen
      _ = ∫ b, (∫ a, bregmanPow p (W (a, b)) (h b) ∂μ) ∂ν := by
          rw [← integral_prod _ hD_prod_int, integral_prod_symm _ hD_prod_int]
      _ = ∫ b, phiEntropy p μ (fun a => W (a, b)) ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun b => ?_)
          have hWb_int : Integrable (fun a => W (a, b)) μ := by
            refine (integrable_const (max M 0)).mono'
              (mW.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
              (ae_of_all _ fun a => ?_)
            rw [Real.norm_of_nonneg (hW_nn (a, b))]
            exact (hW_bdd (a, b)).trans (le_max_left M 0)
          have hWbp_int : Integrable (fun a => (W (a, b)) ^ p) μ :=
            integrable_rpow_of_bounded hp0 (mW.comp (measurable_id.prodMk measurable_const))
              (fun a => hW_nn (a, b)) (fun a => hW_bdd (a, b))
          exact (phiEntropy_eq_integral_bregmanPow μ hp1 (fun a => hW_nn (a, b)) hWb_int hWbp_int).symm
  -- Step 3: Add `∫ a, phiEntropy p ν (W (a, ·)) dμ` to both sides and simplify.
  have htot : phiEntropy p (μ.prod ν) W =
      (∫ a, phiEntropy p ν (fun b => W (a, b)) ∂μ) + phiEntropy p μ g := by
    unfold phiEntropy
    rw [integral_prod _ hWp_int, integral_prod _ hW_int]
    have hsub : (∫ a, ((∫ b, (W (a, b)) ^ p ∂ν) - (g a) ^ p) ∂μ) =
        (∫ a, ∫ b, (W (a, b)) ^ p ∂ν ∂μ) - ∫ a, (g a) ^ p ∂μ :=
      integral_sub hWp_int.integral_prod_left hgp_int
    change (∫ a, ∫ b, (W (a, b)) ^ p ∂ν ∂μ) - (∫ a, g a ∂μ) ^ p =
      (∫ a, ((∫ b, (W (a, b)) ^ p ∂ν) - (g a) ^ p) ∂μ) + ((∫ a, (g a) ^ p ∂μ) - (∫ a, g a ∂μ) ^ p)
    rw [hsub]
    ring
  linarith

/-- $n$-factor subadditivity of $\phi_p$-entropy for $p \in (1, 2]$ on `Measure.pi P`:
$$\mathrm{Ent}_p^{\mathrm{Measure.pi}\, P}(W) \le \sum_{i : \mathrm{Fin}\, n}
\int \mathrm{Ent}_p^{P_i}(y \mapsto W(\mathrm{update}\, x\, i\, y)) \, d(\mathrm{Measure.pi}\, P)(x).$$ -/
theorem phiEntropy_subadditive {X : Type*} [MeasurableSpace X] :
    ∀ {n : ℕ} (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
      {p : ℝ} (_hp1 : 1 < p) (_hp2 : p ≤ 2) {W : (Fin n → X) → ℝ} {M : ℝ}
      (_mW : Measurable W) (_hW_nn : ∀ x, 0 ≤ W x) (_hW_bdd : ∀ x, W x ≤ M),
      phiEntropy p (Measure.pi P) W ≤
        ∑ i : Fin n, ∫ x, phiEntropy p (P i) (fun y => W (Function.update x i y)) ∂Measure.pi P
  | 0, P, _, p, _, _, W, _, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      unfold phiEntropy
      have hconst : ∀ x : Fin 0 → X, W x = W Fin.elim0 := fun x => congrArg W (Subsingleton.elim x Fin.elim0)
      simp_rw [hconst]
      simp [integral_const, probReal_univ]
  | n + 1, P, hP, p, hp1, hp2, W, M, mW, hW_nn, hW_bdd => by
      let i0 : Fin (n + 1) := 0
      let Q : Fin n → Measure X := fun j => P j.succ
      have : ∀ j, IsProbabilityMeasure (Q j) := fun j => hP j.succ
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i0).symm
      have he_mp : MeasurePreserving e ((P i0).prod (Measure.pi Q)) (Measure.pi P) :=
        (measurePreserving_piFinSuccAbove P i0).symm
      let W' : X × (Fin n → X) → ℝ := fun q => W (e q)
      have mW' : Measurable W' := mW.comp e.measurable
      have hW'_nn : ∀ q, 0 ≤ W' q := fun q => hW_nn (e q)
      have hW'_bdd : ∀ q, W' q ≤ M := fun q => hW_bdd (e q)
      have hlhs : phiEntropy p (Measure.pi P) W = phiEntropy p ((P i0).prod (Measure.pi Q)) W' := by
        unfold phiEntropy
        rw [← he_mp.integral_comp' (g := fun x => (W x) ^ p), ← he_mp.integral_comp' (g := W)]
      rw [hlhs]
      have h2 := phiEntropy_subadditive_prod (P i0) (Measure.pi Q) hp1 hp2 mW' hW'_nn hW'_bdd
      have hih : ∀ a : X, phiEntropy p (Measure.pi Q) (fun r => W' (a, r)) ≤
          ∑ j : Fin n, ∫ r, phiEntropy p (Q j) (fun y => W' (a, Function.update r j y)) ∂Measure.pi Q := by
        intro a
        exact phiEntropy_subadditive Q hp1 hp2
          (mW'.comp (measurable_const.prodMk measurable_id))
          (fun r => hW'_nn (a, r)) (fun r => hW'_bdd (a, r))
      have hterm1 : (∫ a, phiEntropy p (Measure.pi Q) (fun r => W' (a, r)) ∂P i0) ≤
          ∑ j : Fin n, ∫ x, phiEntropy p (P j.succ) (fun y => W (Function.update x j.succ y)) ∂Measure.pi P := by
        have hmeas_ent : ∀ (j : Fin n), Measurable (fun q : X × (Fin n → X) =>
            phiEntropy p (Q j) (fun y => W' (q.1, Function.update q.2 j y))) := by
          intro j
          unfold phiEntropy
          have hm1 : Measurable (fun p' : (X × (Fin n → X)) × X =>
              (W' (p'.1.1, Function.update p'.1.2 j p'.2)) ^ p) :=
            ((mW'.comp (measurable_fst.fst.prodMk
              (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd)))).pow_const p)
          have hm2 : Measurable (fun p' : (X × (Fin n → X)) × X =>
              W' (p'.1.1, Function.update p'.1.2 j p'.2)) :=
            mW'.comp (measurable_fst.fst.prodMk
              (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd)))
          exact hm1.stronglyMeasurable.integral_prod_right'.measurable.sub
            (hm2.stronglyMeasurable.integral_prod_right'.measurable.pow_const p)
        have hp0 : 0 ≤ p := by linarith
        have hint_lhs : Integrable (fun a => phiEntropy p (Measure.pi Q) (fun r => W' (a, r))) (P i0) := by
          refine (integrable_const (2 * (max M 0) ^ p) : Integrable _ (P i0)).mono' ?_ (ae_of_all _ fun a => by
            rw [Real.norm_eq_abs]
            exact phiEntropy_abs_le (Measure.pi Q) hp0 (fun r => hW'_nn (a, r)) (fun r => hW'_bdd (a, r)))
          unfold phiEntropy
          have hm1 : Measurable (fun q : X × (Fin n → X) => (W' q) ^ p) := mW'.pow_const p
          exact (hm1.stronglyMeasurable.integral_prod_right'.measurable.sub
            (mW'.stronglyMeasurable.integral_prod_right'.measurable.pow_const p)).aestronglyMeasurable
        have hint_term : ∀ j : Fin n, Integrable (fun q : X × (Fin n → X) =>
            phiEntropy p (Q j) (fun y => W' (q.1, Function.update q.2 j y))) ((P i0).prod (Measure.pi Q)) := by
          intro j
          exact (integrable_const (2 * (max M 0) ^ p)).mono' (hmeas_ent j).aestronglyMeasurable
            (ae_of_all _ fun q => by
              rw [Real.norm_eq_abs]
              exact phiEntropy_abs_le (Q j) hp0
                (fun y => hW'_nn (q.1, Function.update q.2 j y))
                (fun y => hW'_bdd (q.1, Function.update q.2 j y)))
        have hint_sum : Integrable (fun a => ∑ j : Fin n,
            ∫ r, phiEntropy p (Q j) (fun y => W' (a, Function.update r j y)) ∂Measure.pi Q) (P i0) :=
          integrable_sum_finset (P i0) Finset.univ _ fun j _ => (hint_term j).integral_prod_left
        have hstep1 : (∫ a, phiEntropy p (Measure.pi Q) (fun r => W' (a, r)) ∂P i0) ≤
            ∫ a, (∑ j : Fin n, ∫ r, phiEntropy p (Q j) (fun y => W' (a, Function.update r j y)) ∂Measure.pi Q) ∂P i0 :=
          integral_mono hint_lhs hint_sum hih
        rw [integral_sum_finset (P i0) Finset.univ _ (fun j _ => (hint_term j).integral_prod_left)] at hstep1
        refine hstep1.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
        rw [← integral_prod _ (hint_term j)]
        rw [← he_mp.integral_comp' (g := fun x => phiEntropy p (P j.succ) (fun y => W (Function.update x j.succ y)))]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        have hupd : ∀ y : X, e (q.1, Function.update q.2 j y) = Function.update (e q) j.succ y := by
          intro y
          ext k
          refine Fin.cases ?_ ?_ k
          · change (0 : Fin (n + 1)).insertNth (α := fun _ => X) q.1 (Function.update q.2 j y) 0 =
              Function.update ((0 : Fin (n + 1)).insertNth (α := fun _ => X) q.1 q.2) j.succ y 0
            rw [Fin.insertNth_apply_same, Function.update_of_ne (Fin.succ_ne_zero j).symm,
              Fin.insertNth_apply_same]
          · intro m
            change (0 : Fin (n + 1)).insertNth (α := fun _ => X) q.1 (Function.update q.2 j y) ((0 : Fin (n + 1)).succAbove m) =
              Function.update ((0 : Fin (n + 1)).insertNth (α := fun _ => X) q.1 q.2) j.succ y ((0 : Fin (n + 1)).succAbove m)
            rw [Fin.insertNth_apply_succAbove]
            by_cases hm : m = j
            · subst hm
              simp [Function.update]
            · rw [Function.update_of_ne hm, Function.update_of_ne (by simpa [Fin.succAbove_zero] using hm),
                Fin.insertNth_apply_succAbove]
        simp only [W', hupd, Q]
      have hterm2 : (∫ r, phiEntropy p (P i0) (fun a => W' (a, r)) ∂Measure.pi Q) =
          ∫ x, phiEntropy p (P i0) (fun y => W (Function.update x i0 y)) ∂Measure.pi P := by
        rw [← he_mp.integral_comp' (g := fun x => phiEntropy p (P i0) (fun y => W (Function.update x i0 y)))]
        have hdrop : (∫ q : X × (Fin n → X), phiEntropy p (P i0) (fun y => W' (y, q.2)) ∂((P i0).prod (Measure.pi Q))) =
            ∫ r, phiEntropy p (P i0) (fun a => W' (a, r)) ∂Measure.pi Q := by
          simpa [probReal_univ] using
            integral_fun_snd (μ := P i0) (ν := Measure.pi Q)
              (f := fun r => phiEntropy p (P i0) (fun a => W' (a, r)))
        rw [← hdrop]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        have hupd0 : ∀ y : X, e (y, q.2) = Function.update (e q) i0 y := by
          intro y
          ext k
          refine Fin.cases ?_ ?_ k
          · change (0 : Fin (n + 1)).insertNth (α := fun _ => X) y q.2 0 =
              Function.update ((0 : Fin (n + 1)).insertNth (α := fun _ => X) q.1 q.2) 0 y 0
            rw [Fin.insertNth_apply_same, Function.update_self]
          · intro m
            change (0 : Fin (n + 1)).insertNth (α := fun _ => X) y q.2 ((0 : Fin (n + 1)).succAbove m) =
              Function.update ((0 : Fin (n + 1)).insertNth (α := fun _ => X) q.1 q.2) 0 y ((0 : Fin (n + 1)).succAbove m)
            rw [Fin.insertNth_apply_succAbove, Function.update_of_ne (Fin.succAbove_ne 0 m),
              Fin.insertNth_apply_succAbove]
        exact congrArg (phiEntropy p (P i0)) (funext fun y => congrArg W (hupd0 y))
      rw [Fin.sum_univ_succ]
      linarith

end PhiEntropy

section OneCoordAndMoment

/-- Elementary convexity bound for $t \mapsto t^p$ ($p > 1$):
$u^p - v^p \le p u^{p-1} (u - v)$ for all $u, v \ge 0$. -/
private lemma rpow_sub_le_mul_rpow {p u v : ℝ} (hp1 : 1 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ p - v ^ p ≤ p * u ^ (p - 1) * (u - v) := by
  have h := bregmanPow_nonneg hp1 hv hu
  unfold bregmanPow at h
  have hu_pow : u ^ (p - 1) * u = u ^ p := by
    by_cases hu0 : u = 0
    · subst hu0; rw [mul_zero, zero_rpow (by linarith)]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      conv_rhs => rw [show p = (p - 1) + 1 by ring, rpow_add hu_pos, rpow_one]
  calc u ^ p - v ^ p
      ≤ p * u ^ p - p * u ^ (p - 1) * v := by linarith
    _ = p * (u ^ (p - 1) * u) - p * u ^ (p - 1) * v := by rw [hu_pow]
    _ = p * u ^ (p - 1) * (u - v) := by ring

/-- Elementary pointwise bound for $a \ge b \ge 0$ and $r \ge 1$:
$a^r - b^r \le r a^{r-1} (a - b)$. -/
private lemma rpow_sub_le_deriv {r a b : ℝ} (hr : 1 ≤ r) (hb : 0 ≤ b) (hab : b ≤ a) :
    a ^ r - b ^ r ≤ r * a ^ (r - 1) * (a - b) := by
  by_cases hr1 : r = 1
  · subst hr1; simp
  · exact rpow_sub_le_mul_rpow (lt_of_le_of_ne hr (Ne.symm hr1)) (hb.trans hab) hb

/-- One-coordinate $\phi_p$-entropy bound for $w(x) = (\max(f(x), 0))^{q-1}$ with
$p = q / (q - 1)$ ($q \ge 2$). -/
private lemma phiEntropy_one_coord_pos_part {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {q M : ℝ} (hq : 2 ≤ q)
    {f : X → ℝ} (mf : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M) :
    phiEntropy (q / (q - 1)) ν (fun x => (max (f x) 0) ^ (q - 1)) ≤
      q * ∫ x, (max (f x) 0) ^ (q - 2) * (∫ y, (max (f x - f y) 0) ^ 2 ∂ν) ∂ν := by
  have hq1_pos : 0 < q - 1 := by linarith
  have hq2_nn : 0 ≤ q - 2 := by linarith
  set p := q / (q - 1)
  have hp1 : 1 < p := by
    dsimp [p]; rw [one_lt_div hq1_pos]; linarith
  have hp_sub : p - 1 = 1 / (q - 1) := by
    dsimp [p]; field_simp [hq1_pos.ne']; ring
  have hp_mul : p * (q - 1) = q := by
    dsimp [p]; field_simp [hq1_pos.ne']
  let a : X → ℝ := fun x => max (f x) 0
  let w : X → ℝ := fun x => (a x) ^ (q - 1)
  have ma : Measurable a := mf.max measurable_const
  have mw : Measurable w := ma.pow_const (q - 1)
  have ha_nn : ∀ x, 0 ≤ a x := fun x => le_max_right _ 0
  have ha_bdd : ∀ x, a x ≤ max M 0 := fun x =>
    max_le ((le_abs_self (f x)).trans ((hf_bdd x).trans (le_max_left M 0))) (le_max_right M 0)
  have hw_nn : ∀ x, 0 ≤ w x := fun x => rpow_nonneg (ha_nn x) _
  have hw_bdd : ∀ x, w x ≤ (max M 0) ^ (q - 1) := fun x =>
    rpow_le_rpow (ha_nn x) (ha_bdd x) hq1_pos.le
  have hwp_eq : ∀ x, (w x) ^ (p - 1) = a x := fun x => by
    dsimp [w]
    rw [← rpow_mul (ha_nn x), hp_sub, mul_one_div_cancel hq1_pos.ne', rpow_one]
  have hw_int : Integrable w ν :=
    integrable_rpow_of_bounded hq1_pos.le ma ha_nn ha_bdd
  have hwp_int : Integrable (fun x => (w x) ^ p) ν :=
    integrable_rpow_of_bounded (by linarith) mw hw_nn hw_bdd
  have ha_int : Integrable a ν := by
    refine (integrable_const (max M 0)).mono' ma.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (ha_nn x)]; exact ha_bdd x
  have haw_int : Integrable (fun x => a x * w x) ν :=
    hw_int.bdd_mul ha_int.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (ha_nn x)]; exact ha_bdd x)
  -- Step 1: `phiEntropy p ν w ≤ p * ∫ x, a x * (w x - ∫ y, w y ∂ν) ∂ν`
  have hcov : phiEntropy p ν w ≤ p * ∫ x, a x * (w x - ∫ y, w y ∂ν) ∂ν := by
    unfold phiEntropy
    set m := ∫ y, w y ∂ν
    have hm_nn : 0 ≤ m := integral_nonneg hw_nn
    have hpt : ∀ x, (w x) ^ p - m ^ p ≤ p * (a x * (w x - m)) := fun x => by
      have h := rpow_sub_le_mul_rpow hp1 (hw_nn x) hm_nn
      rw [hwp_eq x] at h
      linarith
    have hrhs_int : Integrable (fun x => a x * (w x - m)) ν := by
      have : (fun x => a x * (w x - m)) = fun x => a x * w x - m * a x := by ext x; ring
      rw [this]
      exact haw_int.sub (ha_int.const_mul m)
    calc (∫ x, (w x) ^ p ∂ν) - m ^ p
        = ∫ x, ((w x) ^ p - m ^ p) ∂ν := by
            rw [integral_sub hwp_int (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, p * (a x * (w x - m)) ∂ν :=
            integral_mono (hwp_int.sub (integrable_const _)) (hrhs_int.const_mul p) hpt
      _ = p * ∫ x, a x * (w x - m) ∂ν := integral_const_mul _ _
  -- Step 2: Symmetrize `∫ x, a x * (w x - ∫ y, w y ∂ν) ∂ν` over `ν.prod ν`
  let D : X × X → ℝ := fun z => a z.1 * (w z.1 - w z.2)
  have hD_int : Integrable D (ν.prod ν) := by
    have h1 : Integrable (fun z : X × X => a z.1 * w z.1) (ν.prod ν) := haw_int.comp_fst ν
    have h2 : Integrable (fun z : X × X => a z.1 * w z.2) (ν.prod ν) :=
      (hw_int.comp_snd ν).bdd_mul (ha_int.comp_fst ν).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (ha_nn z.1)]; exact ha_bdd z.1)
    have hEq : D = fun z => a z.1 * w z.1 - a z.1 * w z.2 := by ext z; dsimp [D]; ring
    rw [hEq]
    exact h1.sub h2
  have hcov_prod : (∫ x, a x * (w x - ∫ y, w y ∂ν) ∂ν) =
      (1 / 2 : ℝ) * ∫ z : X × X, (a z.1 - a z.2) * (w z.1 - w z.2) ∂(ν.prod ν) := by
    have h1 : (∫ x, a x * (w x - ∫ y, w y ∂ν) ∂ν) = ∫ z, D z ∂(ν.prod ν) := by
      rw [integral_prod _ hD_int]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [D, mul_sub]
      rw [integral_sub (integrable_const _) (hw_int.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    have h2 : (∫ z, D z ∂(ν.prod ν)) = ∫ z, (D ∘ Prod.swap) z ∂(ν.prod ν) :=
      (integral_prod_swap D).symm
    have hadd := integral_add hD_int hD_int.swap
    have hsum : (∫ z, (D z + (D ∘ Prod.swap) z) ∂(ν.prod ν)) =
        ∫ z : X × X, (a z.1 - a z.2) * (w z.1 - w z.2) ∂(ν.prod ν) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp [D]; ring
    linarith
  -- Step 3: Pointwise bound `(a x - a y) * (w x - w y) ≤ (q - 1) * (K (x, y) + K (y, x))`
  let K : X × X → ℝ := fun z => (a z.1) ^ (q - 2) * (max (f z.1 - f z.2) 0) ^ 2
  have hK_int : Integrable K (ν.prod ν) := by
    have mK : Measurable K :=
      ((ma.comp measurable_fst).pow_const (q - 2)).mul
        ((((mf.comp measurable_fst).sub (mf.comp measurable_snd)).max measurable_const).pow_const 2)
    refine (integrable_const ((max M 0) ^ (q - 2) * (2 * max M 0) ^ 2)).mono'
      mK.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (ha_nn z.1) _) (sq_nonneg _))]
    apply mul_le_mul (rpow_le_rpow (ha_nn z.1) (ha_bdd z.1) hq2_nn) _ (sq_nonneg _)
      (rpow_nonneg (le_max_right M 0) _)
    apply sq_le_sq'
    · linarith [le_max_right (f z.1 - f z.2) 0, le_max_right M 0]
    · apply max_le _ (by linarith [le_max_right M 0])
      have h1 : f z.1 ≤ max M 0 := (le_abs_self _).trans ((hf_bdd z.1).trans (le_max_left M 0))
      have h2 : -f z.2 ≤ max M 0 := (neg_le_abs _).trans ((hf_bdd z.2).trans (le_max_left M 0))
      linarith
  have hpt_pair : ∀ x y : X, (a x - a y) * (w x - w y) ≤ (q - 1) * (K (x, y) + K (y, x)) := by
    intro x y
    have hordered : ∀ u v : X, f v ≤ f u → (a u - a v) * (w u - w v) ≤ (q - 1) * K (u, v) := by
      intro u v hvu
      have hav : a v ≤ a u := max_le_max_right 0 hvu
      have hdiff : a u - a v ≤ max (f u - f v) 0 := by
        rw [max_eq_left (sub_nonneg.mpr hvu)]
        dsimp [a]
        by_cases hu0 : 0 ≤ f u
        · rw [max_eq_left hu0]
          linarith [le_max_left (f v) 0]
        · rw [max_eq_right (le_of_not_ge hu0), max_eq_right (by linarith)]
          linarith
      have hw_le : w u - w v ≤ (q - 1) * (a u) ^ (q - 2) * (a u - a v) := by
        have h := rpow_sub_le_deriv (by linarith : (1 : ℝ) ≤ q - 1) (ha_nn v) hav
        simpa [w, show q - 1 - 1 = q - 2 by ring] using h
      have h1 : (a u - a v) * (w u - w v) ≤ (q - 1) * (a u) ^ (q - 2) * (a u - a v) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hw_le (sub_nonneg.mpr hav)
        linarith [show (a u - a v) * ((q - 1) * a u ^ (q - 2) * (a u - a v)) =
          (q - 1) * a u ^ (q - 2) * (a u - a v) ^ 2 by ring]
      have h2 : (a u - a v) ^ 2 ≤ (max (f u - f v) 0) ^ 2 :=
        sq_le_sq' (by linarith [sub_nonneg.mpr hav, le_max_right (f u - f v) 0]) hdiff
      calc (a u - a v) * (w u - w v)
          ≤ (q - 1) * (a u) ^ (q - 2) * (a u - a v) ^ 2 := h1
        _ ≤ (q - 1) * (a u) ^ (q - 2) * (max (f u - f v) 0) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hq1_pos.le (rpow_nonneg (ha_nn u) _))
        _ = (q - 1) * K (u, v) := by dsimp [K]; ring
    rcases le_total (f x) (f y) with h | h
    · have h1 := hordered y x h
      have h2 : 0 ≤ (q - 1) * K (x, y) :=
        mul_nonneg hq1_pos.le (mul_nonneg (rpow_nonneg (ha_nn x) _) (sq_nonneg _))
      have hsym : (a x - a y) * (w x - w y) = (a y - a x) * (w y - w x) := by ring
      linarith
    · have h1 := hordered x y h
      have h2 : 0 ≤ (q - 1) * K (y, x) :=
        mul_nonneg hq1_pos.le (mul_nonneg (rpow_nonneg (ha_nn y) _) (sq_nonneg _))
      linarith
  have hint_sym : Integrable (fun z : X × X => (a z.1 - a z.2) * (w z.1 - w z.2)) (ν.prod ν) := by
    have hsum : (fun z : X × X => (a z.1 - a z.2) * (w z.1 - w z.2)) = fun z => D z + (D ∘ Prod.swap) z := by
      ext z; dsimp [D]; ring
    rw [hsum]
    exact hD_int.add hD_int.swap
  have hstep3 : (∫ z : X × X, (a z.1 - a z.2) * (w z.1 - w z.2) ∂(ν.prod ν)) ≤
      2 * (q - 1) * ∫ z, K z ∂(ν.prod ν) := by
    calc (∫ z : X × X, (a z.1 - a z.2) * (w z.1 - w z.2) ∂(ν.prod ν))
        ≤ ∫ z : X × X, (q - 1) * (K z + (K ∘ Prod.swap) z) ∂(ν.prod ν) :=
            integral_mono hint_sym ((hK_int.add hK_int.swap).const_mul (q - 1)) (fun z => hpt_pair z.1 z.2)
      _ = (q - 1) * ((∫ z, K z ∂(ν.prod ν)) + ∫ z, (K ∘ Prod.swap) z ∂(ν.prod ν)) := by
            rw [integral_const_mul, integral_add hK_int hK_int.swap]
      _ = 2 * (q - 1) * ∫ z, K z ∂(ν.prod ν) := by
            have hsw : (∫ z, (K ∘ Prod.swap) z ∂(ν.prod ν)) = ∫ z, K z ∂(ν.prod ν) :=
              integral_prod_swap K
            rw [hsw]; ring
  have hK_fubini : (∫ z, K z ∂(ν.prod ν)) =
      ∫ x, (a x) ^ (q - 2) * (∫ y, (max (f x - f y) 0) ^ 2 ∂ν) ∂ν := by
    rw [integral_prod _ hK_int]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [K, integral_const_mul]
  calc phiEntropy p ν w
      ≤ p * ((1 / 2 : ℝ) * ∫ z : X × X, (a z.1 - a z.2) * (w z.1 - w z.2) ∂(ν.prod ν)) := by
          rw [← hcov_prod]; exact hcov
    _ ≤ p * ((1 / 2 : ℝ) * (2 * (q - 1) * ∫ z, K z ∂(ν.prod ν))) := by
          gcongr
    _ = q * ∫ z, K z ∂(ν.prod ν) := by
          rw [show p * ((1 / 2 : ℝ) * (2 * (q - 1) * ∫ z, K z ∂(ν.prod ν))) =
            (p * (q - 1)) * ∫ z, K z ∂(ν.prod ν) by ring, hp_mul]
    _ = q * ∫ x, (a x) ^ (q - 2) * (∫ y, (max (f x - f y) 0) ^ 2 ∂ν) ∂ν := by
          rw [hK_fubini]

/-- **BLM $\phi$-entropy moment inequality**: for bounded measurable $U$ on `Measure.pi P`,
$Z = U - \mathbb{E}[U]$, $Z_+ = \max(Z, 0)$, and $q \ge 2$,
$$\mathbb{E}[Z_+^q] - (\mathbb{E}[Z_+^{q-1}])^{q/(q-1)} \le q\,\mathbb{E}[Z_+^{q-2}\,V^+].$$ -/
theorem phiEntropy_pos_part_le_vPlus {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {U : (Fin n → X) → ℝ} {M q : ℝ} (hq : 2 ≤ q)
    (mU : Measurable U) (hU_bdd : ∀ x, |U x| ≤ M) :
    let μ := Measure.pi P
    let Z := fun x => U x - ∫ y, U y ∂μ
    let Zp := fun x => max (Z x) 0
    (∫ x, (Zp x) ^ q ∂μ) - (∫ x, (Zp x) ^ (q - 1) ∂μ) ^ (q / (q - 1)) ≤
      q * ∫ x, (Zp x) ^ (q - 2) * vPlus P U x ∂μ := by
  intro μ Z Zp
  have hq1_pos : 0 < q - 1 := by linarith
  have hq2_nn : 0 ≤ q - 2 := by linarith
  set p := q / (q - 1)
  have hp1 : 1 < p := by dsimp [p]; rw [one_lt_div hq1_pos]; linarith
  have hp2 : p ≤ 2 := by dsimp [p]; rw [div_le_iff₀ hq1_pos]; linarith
  have hM : 0 ≤ max M 0 := le_max_right M 0
  have mZ : Measurable Z := mU.sub measurable_const
  have hZ_bdd : ∀ x, |Z x| ≤ 2 * max M 0 := fun x => by
    have hU_int : Integrable U μ :=
      (integrable_const (max M 0)).mono' mU.aestronglyMeasurable
        (ae_of_all _ fun y => (hU_bdd y).trans (le_max_left M 0))
    have hmean : |∫ y, U y ∂μ| ≤ max M 0 := by
      calc |∫ y, U y ∂μ| ≤ ∫ y, |U y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _, max M 0 ∂μ :=
            integral_mono hU_int.abs (integrable_const _) (fun y => (hU_bdd y).trans (le_max_left M 0))
        _ = max M 0 := by simp [integral_const, probReal_univ]
    calc |U x - ∫ y, U y ∂μ| ≤ |U x| + |∫ y, U y ∂μ| := abs_sub _ _
      _ ≤ max M 0 + max M 0 := add_le_add ((hU_bdd x).trans (le_max_left M 0)) hmean
      _ = 2 * max M 0 := by ring
  let W : (Fin n → X) → ℝ := fun x => (Zp x) ^ (q - 1)
  have mZp : Measurable Zp := mZ.max measurable_const
  have mW : Measurable W := mZp.pow_const (q - 1)
  have hZp_nn : ∀ x, 0 ≤ Zp x := fun x => le_max_right _ 0
  have hZp_bdd : ∀ x, Zp x ≤ 2 * max M 0 := fun x =>
    max_le ((le_abs_self _).trans (hZ_bdd x)) (by linarith)
  have hW_nn : ∀ x, 0 ≤ W x := fun x => rpow_nonneg (hZp_nn x) _
  have hW_bdd : ∀ x, W x ≤ (2 * max M 0) ^ (q - 1) := fun x =>
    rpow_le_rpow (hZp_nn x) (hZp_bdd x) hq1_pos.le
  have hWp_eq : ∀ x, (W x) ^ p = (Zp x) ^ q := fun x => by
    dsimp [W, p]
    rw [← rpow_mul (hZp_nn x), mul_div_cancel₀ _ hq1_pos.ne']
  have hlhs : (∫ x, (Zp x) ^ q ∂μ) - (∫ x, (Zp x) ^ (q - 1) ∂μ) ^ p = phiEntropy p μ W := by
    unfold phiEntropy
    simp_rw [hWp_eq]
    rfl
  rw [hlhs]
  have hsub := phiEntropy_subadditive P hp1 hp2 mW hW_nn hW_bdd
  -- Bound each coordinate term using `phiEntropy_one_coord_pos_part`
  have hcoord : ∀ i : Fin n,
      (∫ x, phiEntropy p (P i) (fun y => W (Function.update x i y)) ∂μ) ≤
        q * ∫ x, (Zp x) ^ (q - 2) *
          (∫ y, (max (U x - U (Function.update x i y)) 0) ^ 2 ∂P i) ∂μ := by
    intro i
    -- For each `x`, apply `phiEntropy_one_coord_pos_part` to `y ↦ Z (Function.update x i y)`
    have hpt : ∀ x, phiEntropy p (P i) (fun y => W (Function.update x i y)) ≤
        q * ∫ y, (Zp (Function.update x i y)) ^ (q - 2) *
          (∫ y', (max (U (Function.update x i y) - U (Function.update x i y')) 0) ^ 2 ∂P i) ∂P i := by
      intro x
      have h1 := phiEntropy_one_coord_pos_part (P i) hq (M := 2 * max M 0)
        (mZ.comp (measurable_update'.comp (measurable_const.prodMk measurable_id)))
        (fun y => hZ_bdd (Function.update x i y))
      refine h1.trans_eq ?_
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [Zp]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y' => ?_)
      change (max (Z (Function.update x i y) - Z (Function.update x i y')) 0) ^ 2 =
        (max (U (Function.update x i y) - U (Function.update x i y')) 0) ^ 2
      have hsub : Z (Function.update x i y) - Z (Function.update x i y') =
          U (Function.update x i y) - U (Function.update x i y') := by
        dsimp only [Z]; ring
      rw [hsub]
    let G : (Fin n → X) → ℝ := fun z =>
      (Zp z) ^ (q - 2) * (∫ y', (max (U z - U (Function.update z i y')) 0) ^ 2 ∂P i)
    have mG : Measurable G := by
      refine (mZp.pow_const (q - 2)).mul ?_
      have hm : Measurable (fun p' : (Fin n → X) × X =>
          (max (U p'.1 - U (Function.update p'.1 i p'.2)) 0) ^ 2) :=
        (((mU.comp measurable_fst).sub (mU.comp measurable_update')).max measurable_const).pow_const 2
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have hdiff_max_sq : ∀ (z : Fin n → X) (y' : X),
        (max (U z - U (Function.update z i y')) 0) ^ 2 ≤ (2 * max M 0) ^ 2 := fun z y' => by
      have h1 : U z ≤ max M 0 := (le_abs_self _).trans ((hU_bdd z).trans (le_max_left M 0))
      have h2 : -U (Function.update z i y') ≤ max M 0 :=
        (neg_le_abs _).trans ((hU_bdd (Function.update z i y')).trans (le_max_left M 0))
      exact sq_le_sq' (by linarith [le_max_right (U z - U (Function.update z i y')) 0])
        (max_le (by linarith) (by linarith))
    have hG_bdd : ∀ z, |G z| ≤ (2 * max M 0) ^ (q - 2) * (2 * max M 0) ^ 2 := by
      intro z
      have hG_nn : 0 ≤ G z := mul_nonneg (rpow_nonneg (hZp_nn z) _) (integral_nonneg fun _ => sq_nonneg _)
      rw [abs_of_nonneg hG_nn]
      apply mul_le_mul (rpow_le_rpow (hZp_nn z) (hZp_bdd z) hq2_nn) _
        (integral_nonneg fun _ => sq_nonneg _) (rpow_nonneg (by linarith) _)
      have hle := integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (integrable_const ((2 * max M 0) ^ 2) : Integrable _ (P i))
        (ae_of_all _ fun y' => hdiff_max_sq z y')
      simpa [integral_const, probReal_univ] using hle
    have hG_int : Integrable G μ :=
      (integrable_const _).mono' mG.aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hG_bdd z)
    have hG_comp_int : Integrable (fun p' : (Fin n → X) × X => G (Function.update p'.1 i p'.2))
        (μ.prod (P i)) :=
      ((memLp_one_iff_integrable.mpr hG_int).comp_measurePreserving
        (replacement_preserves_rows P i)).integrable le_rfl
    have hstep : (∫ x, phiEntropy p (P i) (fun y => W (Function.update x i y)) ∂μ) ≤
        ∫ x, q * (∫ y, G (Function.update x i y) ∂P i) ∂μ := by
      refine integral_mono ?_ (hG_comp_int.integral_prod_left.const_mul q) ?_
      · have mE : Measurable (fun x => phiEntropy p (P i) (fun y => W (Function.update x i y))) := by
          unfold phiEntropy
          have hm1 : Measurable (fun p' : (Fin n → X) × X => (W (Function.update p'.1 i p'.2)) ^ p) :=
            (mW.comp measurable_update').pow_const p
          have hm2 : Measurable (fun p' : (Fin n → X) × X => W (Function.update p'.1 i p'.2)) :=
            mW.comp measurable_update'
          exact hm1.stronglyMeasurable.integral_prod_right'.measurable.sub
            (hm2.stronglyMeasurable.integral_prod_right'.measurable.pow_const p)
        refine (integrable_const (2 * (max ((2 * max M 0) ^ (q - 1)) 0) ^ p)).mono'
          mE.aestronglyMeasurable (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs]
        exact phiEntropy_abs_le (P i) (by linarith)
          (fun y => hW_nn (Function.update x i y)) (fun y => hW_bdd (Function.update x i y))
      · intro x
        refine (hpt x).trans_eq ?_
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp [G]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y' => ?_)
        simp [Function.update_idem]
    rw [integral_const_mul, ← integral_prod _ hG_comp_int] at hstep
    have hmp := replacement_preserves_rows P i
    have hcomp_eq : (∫ z : (Fin n → X) × X, G (Function.update z.1 i z.2) ∂(μ.prod (P i))) =
        ∫ z, G z ∂μ := by
      have hm : AEStronglyMeasurable G (Measure.pi P) := hG_int.aestronglyMeasurable
      rw [← hmp.map_eq] at hm
      exact (integral_map hmp.measurable.aemeasurable hm).symm.trans (by rw [hmp.map_eq])
    rw [hcomp_eq] at hstep
    exact hstep
  -- Sum over `i : Fin n`
  calc phiEntropy p μ W
      ≤ ∑ i : Fin n, ∫ x, phiEntropy p (P i) (fun y => W (Function.update x i y)) ∂μ := hsub
    _ ≤ ∑ i : Fin n, q * ∫ x, (Zp x) ^ (q - 2) *
          (∫ y, (max (U x - U (Function.update x i y)) 0) ^ 2 ∂P i) ∂μ :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = q * ∑ i : Fin n, ∫ x, (Zp x) ^ (q - 2) *
          (∫ y, (max (U x - U (Function.update x i y)) 0) ^ 2 ∂P i) ∂μ := by
        rw [← Finset.mul_sum]
    _ = q * ∫ x, (Zp x) ^ (q - 2) * vPlus P U x ∂μ := by
        congr 1
        rw [← integral_sum_finset μ Finset.univ
          (fun i x => (Zp x) ^ (q - 2) * (∫ y, (max (U x - U (Function.update x i y)) 0) ^ 2 ∂P i))]
        · refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [vPlus, Finset.mul_sum]
        · intro i _
          have hm : Measurable (fun x => (Zp x) ^ (q - 2) *
              (∫ y, (max (U x - U (Function.update x i y)) 0) ^ 2 ∂P i)) := by
            refine (mZp.pow_const (q - 2)).mul ?_
            have h1 : Measurable (fun p' : (Fin n → X) × X =>
                (max (U p'.1 - U (Function.update p'.1 i p'.2)) 0) ^ 2) :=
              (((mU.comp measurable_fst).sub (mU.comp measurable_update')).max measurable_const).pow_const 2
            exact h1.stronglyMeasurable.integral_prod_right'.measurable
          refine (integrable_const ((2 * max M 0) ^ (q - 2) * (2 * max M 0) ^ 2)).mono'
            hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (hZp_nn x) _)
            (integral_nonneg fun _ => sq_nonneg _))]
          apply mul_le_mul (rpow_le_rpow (hZp_nn x) (hZp_bdd x) hq2_nn) _
            (integral_nonneg fun _ => sq_nonneg _) (rpow_nonneg (by linarith) _)
          have hle := integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
            (integrable_const ((2 * max M 0) ^ 2) : Integrable _ (P i))
            (ae_of_all _ fun y' => by
              have h1 : U x ≤ max M 0 := (le_abs_self _).trans ((hU_bdd x).trans (le_max_left M 0))
              have h2 : -U (Function.update x i y') ≤ max M 0 :=
                (neg_le_abs _).trans ((hU_bdd (Function.update x i y')).trans (le_max_left M 0))
              have h3 : max (U x - U (Function.update x i y')) 0 ≤ 2 * max M 0 :=
                max_le (by linarith) (by linarith)
              exact pow_le_pow_left₀ (le_max_right _ 0) h3 2)
          simpa [integral_const, probReal_univ] using hle

end OneCoordAndMoment

section LqEfronStein

/-- The universal constant $\kappa = (1 - e^{-1/2})^{-1} \approx 2.5415$ in our
$L_q$ Efron–Stein inequality. -/
def lqKappa : ℝ := (1 - exp (-(1 / 2 : ℝ)))⁻¹

lemma lqKappa_pos : 0 < lqKappa := by
  unfold lqKappa
  have h : exp (-(1 / 2 : ℝ)) < 1 := by
    rw [exp_lt_one_iff]; norm_num
  exact inv_pos.mpr (sub_pos.mpr h)

lemma lqKappa_le_three : lqKappa ≤ 3 := by
  unfold lqKappa
  have hexp : exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    have h1 : (3 / 2 : ℝ) ≤ exp (1 / 2 : ℝ) := by
      have := add_one_le_exp (1 / 2 : ℝ)
      linarith
    rw [exp_neg]
    exact (inv_le_comm₀ (exp_pos _) (by norm_num)).mpr (by linarith)
  have hsub : (3 : ℝ)⁻¹ ≤ 1 - exp (-(1 / 2 : ℝ)) := by
    have : (3 : ℝ)⁻¹ = 1 / 3 := by norm_num
    linarith
  exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr hsub

/-- Monotonicity of $L_r$ norms for bounded nonnegative measurable functions on a
probability space: $(\int f^r)^{1/r} \le (\int f^s)^{1/s}$ for $0 < r \le s$. -/
private lemma lp_norm_mono {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} {M r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (mf : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_bdd : ∀ x, f x ≤ M) :
    (∫ x, (f x) ^ r ∂μ) ^ (1 / r) ≤ (∫ x, (f x) ^ s ∂μ) ^ (1 / s) := by
  have hs : 0 < s := hr.trans_le hrs
  have hp : 1 ≤ s / r := (one_le_div hr).mpr hrs
  have hfr_int : Integrable (fun x => (f x) ^ r) μ :=
    integrable_rpow_of_bounded hr.le mf hf_nn hf_bdd
  have hfs_int : Integrable (fun x => (f x) ^ s) μ :=
    integrable_rpow_of_bounded hs.le mf hf_nn hf_bdd
  have hj := ConvexOn.map_integral_le (f := fun x => (f x) ^ r) (convexOn_rpow hp)
    (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))) isClosed_Ici
    (ae_of_all _ fun x => rpow_nonneg (hf_nn x) r) hfr_int
    (by
      change Integrable (fun x => ((f x) ^ r) ^ (s / r)) μ
      have hEq : (fun x => ((f x) ^ r) ^ (s / r)) = fun x => (f x) ^ s := by
        ext x; rw [← rpow_mul (hf_nn x), mul_div_cancel₀ _ hr.ne']
      rw [hEq]; exact hfs_int)
  have hj' : (∫ x, (f x) ^ r ∂μ) ^ (s / r) ≤ ∫ x, (f x) ^ s ∂μ := by
    refine hj.trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
    dsimp only
    rw [← rpow_mul (hf_nn x), mul_div_cancel₀ _ hr.ne']
  have hpow := rpow_le_rpow (rpow_nonneg (integral_nonneg fun x => rpow_nonneg (hf_nn x) r) _)
    hj' (by positivity : (0 : ℝ) ≤ 1 / s)
  rw [← rpow_mul (integral_nonneg fun x => rpow_nonneg (hf_nn x) r)] at hpow
  have hexp : s / r * (1 / s) = 1 / r := by field_simp [hr.ne', hs.ne']
  rw [hexp] at hpow
  exact hpow

/-- Base case $q = 2$: $(\int Z_+^2 \, d\mu) \le \int V^+ \, d\mu$, from `PositiveReplacement.variance_le`. -/
private lemma sq_pos_part_le_vPlus {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {U : (Fin n → X) → ℝ} {M : ℝ} (mU : Measurable U) (hU_bdd : ∀ x, |U x| ≤ M) :
    let μ := Measure.pi P
    let Zp := fun x => max (U x - ∫ y, U y ∂μ) 0
    (∫ x, (Zp x) ^ 2 ∂μ) ≤ ∫ x, vPlus P U x ∂μ := by
  intro μ Zp
  have hM : 0 ≤ max M 0 := le_max_right M 0
  have hU_mem : MemLp U 2 μ :=
    (memLp_top_of_bound mU.aestronglyMeasurable (max M 0)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact (hU_bdd x).trans (le_max_left M 0))).mono_exponent le_top
  have hvar := variance_le P U hU_mem
  rw [variance_eq_integral hU_mem.aemeasurable] at hvar
  have hZp_le : (∫ x, (Zp x) ^ 2 ∂μ) ≤ ∫ x, (U x - ∫ y, U y ∂μ) ^ 2 ∂μ := by
    refine integral_mono ?_ ?_ (fun x => ?_)
    · have mZp : Measurable Zp := (mU.sub measurable_const).max measurable_const
      exact ((memLp_top_of_bound mZp.aestronglyMeasurable (2 * max M 0)
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (le_max_right _ 0)]
          have hmean : |∫ y, U y ∂μ| ≤ max M 0 := by
            calc |∫ y, U y ∂μ| ≤ ∫ y, |U y| ∂μ := abs_integral_le_integral_abs
              _ ≤ ∫ _, max M 0 ∂μ := integral_mono (hU_mem.integrable one_le_two).abs
                  (integrable_const _) (fun y => (hU_bdd y).trans (le_max_left M 0))
              _ = max M 0 := by simp [integral_const, probReal_univ]
          exact max_le (by
            have h1 : U x ≤ max M 0 := (le_abs_self _).trans ((hU_bdd x).trans (le_max_left M 0))
            have h2 : -(∫ y, U y ∂μ) ≤ max M 0 := (neg_le_abs _).trans hmean
            linarith) (by linarith))).mono_exponent le_top).integrable_sq
    · exact (hU_mem.sub (memLp_const _)).integrable_sq
    · by_cases h : 0 ≤ U x - ∫ y, U y ∂μ
      · simp [Zp, max_eq_left h]
      · simp [Zp, max_eq_right (le_of_not_ge h), sq_nonneg]
  refine hZp_le.trans (hvar.trans_eq ?_)
  unfold vPlus
  rw [integral_sum_finset μ Finset.univ]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hK : Integrable (fun p : (Fin n → X) × X =>
        (max (U p.1 - U (Function.update p.1 i p.2)) 0) ^ 2) (μ.prod (P i)) :=
      (((hU_mem.comp_fst (P i)).sub (hU_mem.comp_measurePreserving
        (replacement_preserves_rows P i))).sup (memLp_const (0 : ℝ))).integrable_sq
    exact integral_prod _ hK
  · intro i _
    have hK : Integrable (fun p : (Fin n → X) × X =>
        (max (U p.1 - U (Function.update p.1 i p.2)) 0) ^ 2) (μ.prod (P i)) :=
      (((hU_mem.comp_fst (P i)).sub (hU_mem.comp_measurePreserving
        (replacement_preserves_rows P i))).sup (memLp_const (0 : ℝ))).integrable_sq
    exact hK.integral_prod_left

/-- **One-sided $L_q$ Efron–Stein inequality (BLM Theorem 15.5)** for all real $q \ge 2$:
$$(\mathbb{E}[Z_+^q])^{1/q} \le \sqrt{\kappa q}\,(\mathbb{E}[(V^+)^{q/2}])^{1/q}$$
where $\kappa = (1 - e^{-1/2})^{-1}$. -/
theorem lq_efronStein_pos {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {U : (Fin n → X) → ℝ} {M : ℝ} (mU : Measurable U) (hU_bdd : ∀ x, |U x| ≤ M)
    {q : ℝ} (hq : 2 ≤ q) :
    let μ := Measure.pi P
    let Zp := fun x => max (U x - ∫ y, U y ∂μ) 0
    (∫ x, (Zp x) ^ q ∂μ) ^ (1 / q) ≤
      Real.sqrt (lqKappa * q) * (∫ x, (vPlus P U x) ^ (q / 2) ∂μ) ^ (1 / q) := by
  intro μ Zp
  -- Equivalent squared form: `X_q^2 ≤ lqKappa * q * V_q`, where
  -- `X_r = (∫ Zp^r)^(1/r)` and `V_r = (∫ (vPlus)^(r/2))^(2/r)`.
  have hM : 0 ≤ max M 0 := le_max_right M 0
  have mZp : Measurable Zp := (mU.sub measurable_const).max measurable_const
  have hZp_nn : ∀ x, 0 ≤ Zp x := fun x => le_max_right _ 0
  have hZp_bdd : ∀ x, Zp x ≤ 2 * max M 0 := fun x => by
    have hU_int : Integrable U μ :=
      (integrable_const (max M 0)).mono' mU.aestronglyMeasurable
        (ae_of_all _ fun y => (hU_bdd y).trans (le_max_left M 0))
    have hmean : |∫ y, U y ∂μ| ≤ max M 0 := by
      calc |∫ y, U y ∂μ| ≤ ∫ y, |U y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _, max M 0 ∂μ := integral_mono hU_int.abs (integrable_const _)
            (fun y => (hU_bdd y).trans (le_max_left M 0))
        _ = max M 0 := by simp [integral_const, probReal_univ]
    exact max_le (by
      have h1 : U x ≤ max M 0 := (le_abs_self _).trans ((hU_bdd x).trans (le_max_left M 0))
      have h2 : -(∫ y, U y ∂μ) ≤ max M 0 := (neg_le_abs _).trans hmean
      linarith) (by linarith)
  have mvP : Measurable (vPlus P U) := measurable_vPlus P mU
  have hvP_nn : ∀ x, 0 ≤ vPlus P U x := fun x =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hvP_bdd : ∀ x, vPlus P U x ≤ n * (2 * max M 0) ^ 2 := fun x => by
    unfold vPlus
    calc ∑ i : Fin n, ∫ y, (max (U x - U (Function.update x i y)) 0) ^ 2 ∂P i
        ≤ ∑ _i : Fin n, (2 * max M 0) ^ 2 := Finset.sum_le_sum fun i _ => by
          have hle := integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
            (integrable_const ((2 * max M 0) ^ 2) : Integrable _ (P i))
            (ae_of_all _ fun y => by
              have h1 : U x ≤ max M 0 := (le_abs_self _).trans ((hU_bdd x).trans (le_max_left M 0))
              have h2 : -U (Function.update x i y) ≤ max M 0 :=
                (neg_le_abs _).trans ((hU_bdd (Function.update x i y)).trans (le_max_left M 0))
              have h3 : max (U x - U (Function.update x i y)) 0 ≤ 2 * max M 0 :=
                max_le (by linarith) (by linarith)
              exact pow_le_pow_left₀ (le_max_right _ 0) h3 2)
          simpa [integral_const, probReal_univ] using hle
      _ = n * (2 * max M 0) ^ 2 := by simp
  -- Core induction on `m : ℕ` proving for all `r ∈ [2, m + 2)`:
  -- `((∫ Zp^r)^(1/r))^2 ≤ lqKappa * r * (∫ (vPlus)^(r/2))^(2/r)`.
  have hind : ∀ m : ℕ, ∀ r : ℝ, 2 ≤ r → r < (m : ℝ) + 2 →
      ((∫ x, (Zp x) ^ r ∂μ) ^ (1 / r)) ^ 2 ≤
        lqKappa * r * (∫ x, (vPlus P U x) ^ (r / 2) ∂μ) ^ (2 / r) := by
    intro m
    induction m with
    | zero =>
      intro r hr hrlt
      push_cast at hrlt
      linarith
    | succ m ih =>
      intro r hr hrlt
      have hr_pos : 0 < r := by linarith
      set Xr := (∫ x, (Zp x) ^ r ∂μ) ^ (1 / r)
      set Xr1 := (∫ x, (Zp x) ^ (r - 1) ∂μ) ^ (1 / (r - 1))
      set Vr := (∫ x, (vPlus P U x) ^ (r / 2) ∂μ) ^ (2 / r)
      have hXr_nn : 0 ≤ Xr := rpow_nonneg (integral_nonneg fun x => rpow_nonneg (hZp_nn x) r) _
      have hVr_nn : 0 ≤ Vr := rpow_nonneg (integral_nonneg fun x => rpow_nonneg (hvP_nn x) _) _
      by_cases hXr0 : Xr = 0
      · rw [hXr0, sq, zero_mul]
        exact mul_nonneg (mul_nonneg lqKappa_pos.le hr_pos.le) hVr_nn
      have hXr_pos : 0 < Xr := lt_of_le_of_ne hXr_nn (Ne.symm hXr0)
      -- Step A: `Xr^r - Xr1^r ≤ r * Xr^(r - 2) * Vr` (from `phiEntropy_pos_part_le_vPlus` + Hölder)
      have hphi := phiEntropy_pos_part_le_vPlus P hr mU hU_bdd
      have hXr_pow : Xr ^ r = ∫ x, (Zp x) ^ r ∂μ := by
        dsimp [Xr]
        rw [← rpow_mul (integral_nonneg fun x => rpow_nonneg (hZp_nn x) r),
          one_div_mul_cancel hr_pos.ne', rpow_one]
      have hXr1_pow : Xr1 ^ r = (∫ x, (Zp x) ^ (r - 1) ∂μ) ^ (r / (r - 1)) := by
        dsimp [Xr1]
        rw [← rpow_mul (integral_nonneg fun x => rpow_nonneg (hZp_nn x) (r - 1)),
          one_div_mul_eq_div]
      have hholder : (∫ x, (Zp x) ^ (r - 2) * vPlus P U x ∂μ) ≤ Xr ^ (r - 2) * Vr := by
        by_cases hr2 : r = 2
        · subst hr2
          simp only [sub_self, rpow_zero, one_mul, div_self (two_ne_zero : (2 : ℝ) ≠ 0), rpow_one, Vr]
          exact le_rfl
        · have hr2_gt : 2 < r := lt_of_le_of_ne hr (Ne.symm hr2)
          have hconj : Real.HolderConjugate (r / (r - 2)) (r / 2) := by
            rw [Real.holderConjugate_iff]
            refine ⟨(one_lt_div (by linarith)).mpr (by linarith), ?_⟩
            field_simp [hr_pos.ne', (show r - 2 ≠ 0 by linarith)]
            ring
          have hf_mem : MemLp (fun x => (Zp x) ^ (r - 2)) (ENNReal.ofReal (r / (r - 2))) μ := by
            refine (memLp_top_of_bound (mZp.pow_const (r - 2)).aestronglyMeasurable
              ((2 * max M 0) ^ (r - 2)) (ae_of_all _ fun x => ?_)).mono_exponent le_top
            rw [Real.norm_of_nonneg (rpow_nonneg (hZp_nn x) _)]
            exact rpow_le_rpow (hZp_nn x) (hZp_bdd x) (by linarith)
          have hg_mem : MemLp (vPlus P U) (ENNReal.ofReal (r / 2)) μ := by
            refine (memLp_top_of_bound mvP.aestronglyMeasurable
              (n * (2 * max M 0) ^ 2) (ae_of_all _ fun x => ?_)).mono_exponent le_top
            rw [Real.norm_of_nonneg (hvP_nn x)]
            exact hvP_bdd x
          have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
            (ae_of_all _ fun x => rpow_nonneg (hZp_nn x) (r - 2))
            (ae_of_all _ fun x => hvP_nn x) hf_mem hg_mem
          refine hh.trans_eq ?_
          congr 1
          · have heq : (fun x => ((Zp x) ^ (r - 2)) ^ (r / (r - 2))) = fun x => (Zp x) ^ r := by
              ext x; rw [← rpow_mul (hZp_nn x), mul_div_cancel₀ _ (by linarith)]
            rw [heq]
            dsimp [Xr]
            rw [← rpow_mul (integral_nonneg fun x => rpow_nonneg (hZp_nn x) r)]
            congr 1; field_simp [hr_pos.ne']
          · dsimp [Vr]; congr 1; field_simp
      have hdiff : Xr ^ r - Xr1 ^ r ≤ r * Xr ^ (r - 2) * Vr := by
        rw [hXr_pow, hXr1_pow]
        exact hphi.trans (by
          have := mul_le_mul_of_nonneg_left hholder hr_pos.le
          linarith)
      -- Divide by `Xr^(r - 2) > 0` to get `Xr^2 * (1 - (Xr1/Xr)^r) ≤ r * Vr`
      have hXrp2_pos : 0 < Xr ^ (r - 2) := rpow_pos_of_pos hXr_pos _
      have hdiv : Xr ^ 2 * (1 - (Xr1 / Xr) ^ r) ≤ r * Vr := by
        have hmul : Xr ^ (r - 2) * (Xr ^ 2 * (1 - (Xr1 / Xr) ^ r)) = Xr ^ r - Xr1 ^ r := by
          have h1 : Xr ^ (r - 2) * Xr ^ (2 : ℕ) = Xr ^ r := by
            rw [← rpow_natCast, ← rpow_add hXr_pos]
            congr 1; norm_num
          have h2 : Xr ^ r * (Xr1 / Xr) ^ r = Xr1 ^ r := by
            rw [div_rpow (rpow_nonneg (integral_nonneg fun x => rpow_nonneg (hZp_nn x) _) _) hXr_pos.le,
              mul_div_cancel₀ _ (rpow_pos_of_pos hXr_pos r).ne']
          calc Xr ^ (r - 2) * (Xr ^ 2 * (1 - (Xr1 / Xr) ^ r))
              = (Xr ^ (r - 2) * Xr ^ (2 : ℕ)) * (1 - (Xr1 / Xr) ^ r) := by ring
            _ = Xr ^ r * (1 - (Xr1 / Xr) ^ r) := by rw [h1]
            _ = Xr ^ r - Xr ^ r * (Xr1 / Xr) ^ r := by ring
            _ = Xr ^ r - Xr1 ^ r := by rw [h2]
        have hle : Xr ^ (r - 2) * (Xr ^ 2 * (1 - (Xr1 / Xr) ^ r)) ≤ Xr ^ (r - 2) * (r * Vr) := by
          rw [hmul]; linarith
        exact le_of_mul_le_mul_left hle hXrp2_pos
      -- Step B: Bound `Xr1^2` using either base case (`r < 3`) or IH (`3 ≤ r`)
      have hXr1_bound : Xr1 ^ 2 ≤ lqKappa * (r - 1) * Vr := by
        by_cases hr3 : r < 3
        · -- `r - 1 ∈ [1, 2)`, so `Xr1 ≤ X_2 ≤ V_2^{1/2} ≤ Vr^{1/2}`
          have h1 : Xr1 ≤ (∫ x, (Zp x) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
            lp_norm_mono μ (by linarith) (by linarith) mZp hZp_nn hZp_bdd
          have h2 : (∫ x, (Zp x) ^ (2 : ℝ) ∂μ) ≤ ∫ x, vPlus P U x ∂μ := by
            simpa only [rpow_two] using sq_pos_part_le_vPlus P mU hU_bdd
          have h3 : (∫ x, vPlus P U x ∂μ) ≤ Vr := by
            have hmono := lp_norm_mono μ zero_lt_one (by linarith : (1 : ℝ) ≤ r / 2) mvP hvP_nn hvP_bdd
            simpa only [rpow_one, div_one, one_div_div] using hmono
          have hXr1_sq : Xr1 ^ 2 ≤ Vr := by
            have hle : Xr1 ≤ Vr ^ (1 / (2 : ℝ)) :=
              h1.trans ((rpow_le_rpow (integral_nonneg fun x => rpow_nonneg (hZp_nn x) 2)
                (h2.trans h3) (by positivity)))
            have hsq := pow_le_pow_left₀ (rpow_nonneg (integral_nonneg fun x => rpow_nonneg (hZp_nn x) _) _) hle 2
            refine hsq.trans_eq ?_
            rw [← rpow_natCast, ← rpow_mul hVr_nn]
            norm_num
          have hcoeff : 1 ≤ lqKappa * (r - 1) := by
            have hk : 1 ≤ lqKappa := by
              unfold lqKappa
              have hlt : 1 - exp (-(1 / 2 : ℝ)) < 1 := by linarith [exp_pos (-(1 / 2 : ℝ))]
              have hpos : 0 < 1 - exp (-(1 / 2 : ℝ)) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
              exact (one_le_inv₀ hpos).mpr hlt.le
            nlinarith
          calc Xr1 ^ 2 ≤ 1 * Vr := by linarith
            _ ≤ lqKappa * (r - 1) * Vr := mul_le_mul_of_nonneg_right hcoeff hVr_nn
        · push Not at hr3
          have hih_r1 := ih (r - 1) (by linarith) (by push_cast at hrlt; linarith)
          have hV_mono : (∫ x, (vPlus P U x) ^ ((r - 1) / 2) ∂μ) ^ (2 / (r - 1)) ≤ Vr := by
            have hmono := lp_norm_mono μ (by linarith : (0 : ℝ) < (r - 1) / 2)
              (by linarith : (r - 1) / 2 ≤ r / 2) mvP hvP_nn hvP_bdd
            simpa only [one_div_div] using hmono
          exact hih_r1.trans (mul_le_mul_of_nonneg_left hV_mono
            (mul_nonneg lqKappa_pos.le (by linarith)))
      -- Step C: Contradiction if `Xr^2 > lqKappa * r * Vr`
      by_contra hgt
      push Not at hgt
      have hratio_sq : (Xr1 / Xr) ^ 2 < 1 - 1 / r := by
        rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hXr_pos)]
        have h1 : (1 - 1 / r) * (lqKappa * r * Vr) = lqKappa * (r - 1) * Vr := by
          field_simp [hr_pos.ne']
        have h2 : (1 - 1 / r) * (lqKappa * r * Vr) < (1 - 1 / r) * Xr ^ 2 :=
          mul_lt_mul_of_pos_left hgt (sub_pos.mpr ((div_lt_one hr_pos).mpr (by linarith)))
        linarith
      have hratio_pow : (Xr1 / Xr) ^ r < exp (-(1 / 2 : ℝ)) := by
        have hnn : 0 ≤ Xr1 / Xr := div_nonneg (rpow_nonneg (integral_nonneg fun x => rpow_nonneg (hZp_nn x) _) _) hXr_pos.le
        have h1 : (Xr1 / Xr) ^ r = ((Xr1 / Xr) ^ 2) ^ (r / 2) := by
          rw [← rpow_natCast, ← rpow_mul hnn]; congr 1; ring
        rw [h1]
        have h2 : ((Xr1 / Xr) ^ 2) ^ (r / 2) < (1 - 1 / r) ^ (r / 2) :=
          rpow_lt_rpow (sq_nonneg _) hratio_sq (by linarith)
        have h3 : (1 - 1 / r) ^ (r / 2) ≤ exp (-(1 / 2 : ℝ)) := by
          have hexp1 : 1 - 1 / r ≤ exp (-(1 / r)) := by
            have := add_one_le_exp (-(1 / r))
            linarith
          have h4 := rpow_le_rpow (sub_nonneg.mpr ((div_le_one hr_pos).mpr (by linarith)))
            hexp1 (by linarith : (0 : ℝ) ≤ r / 2)
          rw [← exp_mul] at h4
          have h5 : -(1 / r) * (r / 2) = -(1 / 2 : ℝ) := by field_simp [hr_pos.ne']
          rw [h5] at h4
          exact h4
        exact h2.trans_le h3
      have hlow : Xr ^ 2 * (1 - exp (-(1 / 2 : ℝ))) < r * Vr := by
        have h1 : Xr ^ 2 * (1 - exp (-(1 / 2 : ℝ))) < Xr ^ 2 * (1 - (Xr1 / Xr) ^ r) :=
          mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hXr_pos)
        exact h1.trans_le hdiv
      have hsub_pos : 0 < 1 - exp (-(1 / 2 : ℝ)) :=
        sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
      have hcontra : Xr ^ 2 < lqKappa * r * Vr := by
        unfold lqKappa
        rw [inv_mul_eq_div, div_mul_eq_mul_div, lt_div_iff₀ hsub_pos]
        linarith
      linarith
  -- Apply `hind` with `m = ⌊q⌋₊`
  have hsq := hind ⌊q⌋₊ q hq (by
    have hlt : q < (⌊q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one q
    linarith)
  have hq_pos : 0 < q := by linarith
  have hV_nn : 0 ≤ (∫ x, (vPlus P U x) ^ (q / 2) ∂μ) ^ (1 / q) :=
    rpow_nonneg (integral_nonneg fun x => rpow_nonneg (hvP_nn x) _) _
  have hV_sq : ((∫ x, (vPlus P U x) ^ (q / 2) ∂μ) ^ (1 / q)) ^ 2 =
      (∫ x, (vPlus P U x) ^ (q / 2) ∂μ) ^ (2 / q) := by
    rw [← rpow_natCast, ← rpow_mul (integral_nonneg fun x => rpow_nonneg (hvP_nn x) _)]
    congr 1; ring
  have hle_sq : ((∫ x, (Zp x) ^ q ∂μ) ^ (1 / q)) ^ 2 ≤
      (Real.sqrt (lqKappa * q) * (∫ x, (vPlus P U x) ^ (q / 2) ∂μ) ^ (1 / q)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg lqKappa_pos.le hq_pos.le), hV_sq]
    exact hsq
  exact le_of_sq_le_sq hle_sq (mul_nonneg (Real.sqrt_nonneg _) hV_nn)

/-- Clean universal-constant form of BLM Theorem 15.5 with $\kappa = 3$:
$(\mathbb{E}[Z_+^q])^{1/q} \le \sqrt{3 q}\,(\mathbb{E}[(V^+)^{q/2}])^{1/q}$. -/
theorem lq_efronStein_pos_kappa3 {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {U : (Fin n → X) → ℝ} {M : ℝ} (mU : Measurable U) (hU_bdd : ∀ x, |U x| ≤ M)
    {q : ℝ} (hq : 2 ≤ q) :
    let μ := Measure.pi P
    let Zp := fun x => max (U x - ∫ y, U y ∂μ) 0
    (∫ x, (Zp x) ^ q ∂μ) ^ (1 / q) ≤
      Real.sqrt (3 * q) * (∫ x, (vPlus P U x) ^ (q / 2) ∂μ) ^ (1 / q) := by
  intro μ Zp
  refine (lq_efronStein_pos P mU hU_bdd hq).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right lqKappa_le_three (by linarith)))
    (rpow_nonneg (integral_nonneg fun _ =>
      rpow_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) _) _)

/-- Negative replacement variance proxy $V^-(z) = V^+(-U)(z) = \sum_i \mathbb{E}_i[(U^{(i)} - U)_+^2]$. -/
def vMinus {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : Fin n → Measure X) (U : (Fin n → X) → ℝ) (z : Fin n → X) : ℝ :=
  vPlus P (fun x => -U x) z

/-- **Symmetric negative-tail $L_q$ Efron–Stein inequality (BLM Theorem 15.5)**:
for $Z_- = \max(-(U - \mathbb{E}[U]), 0)$ and $q \ge 2$,
$$(\mathbb{E}[Z_-^q])^{1/q} \le \sqrt{\kappa q}\,(\mathbb{E}[(V^-)^{q/2}])^{1/q}.$$ -/
theorem lq_efronStein_neg {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {U : (Fin n → X) → ℝ} {M : ℝ} (mU : Measurable U) (hU_bdd : ∀ x, |U x| ≤ M)
    {q : ℝ} (hq : 2 ≤ q) :
    let μ := Measure.pi P
    let Zm := fun x => max (-(U x - ∫ y, U y ∂μ)) 0
    (∫ x, (Zm x) ^ q ∂μ) ^ (1 / q) ≤
      Real.sqrt (lqKappa * q) * (∫ x, (vMinus P U x) ^ (q / 2) ∂μ) ^ (1 / q) := by
  intro μ Zm
  have hneg := lq_efronStein_pos P mU.neg (fun x => by simpa using hU_bdd x) hq
  refine Eq.trans_le ?_ hneg
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hint : (∫ y, -U y ∂μ) = -(∫ y, U y ∂μ) := integral_neg U
  change max (-(U x - ∫ y, U y ∂μ)) 0 ^ q = max (-U x - ∫ y, -U y ∂μ) 0 ^ q
  rw [hint]
  congr 2; ring

/-- Combining the two one-sided bounds from BLM Theorem 15.5 gives, for all real $q \ge 2$,
$$(\mathbb{E}[|U - \mathbb{E} U|^q])^{1/q} \le \sqrt{\kappa q}\,
  \Big((\mathbb{E}[(V^+)^{q/2}])^{1/q} + (\mathbb{E}[(V^-)^{q/2}])^{1/q}\Big).$$ -/
theorem lq_efronStein_abs {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {U : (Fin n → X) → ℝ} {M : ℝ} (mU : Measurable U) (hU_bdd : ∀ x, |U x| ≤ M)
    {q : ℝ} (hq : 2 ≤ q) :
    let μ := Measure.pi P
    (∫ x, |U x - ∫ y, U y ∂μ| ^ q ∂μ) ^ (1 / q) ≤
      Real.sqrt (lqKappa * q) *
        ((∫ x, (vPlus P U x) ^ (q / 2) ∂μ) ^ (1 / q) +
         (∫ x, (vMinus P U x) ^ (q / 2) ∂μ) ^ (1 / q)) := by
  intro μ
  set Z := fun x => U x - ∫ y, U y ∂μ
  set Zp := fun x => max (Z x) 0
  set Zm := fun x => max (-Z x) 0
  have hq_pos : 0 < q := by linarith
  have hsplit : ∀ x, |Z x| ^ q = (Zp x) ^ q + (Zm x) ^ q := fun x => by
    by_cases hx : 0 ≤ Z x
    · rw [abs_of_nonneg hx, show Zp x = Z x from max_eq_left hx,
        show Zm x = 0 from max_eq_right (by linarith), zero_rpow hq_pos.ne', add_zero]
    · have hx' : Z x ≤ 0 := le_of_not_ge hx
      rw [abs_of_nonpos hx', show Zp x = 0 from max_eq_right hx',
        show Zm x = -Z x from max_eq_left (by linarith), zero_rpow hq_pos.ne', zero_add]
  have hM : 0 ≤ max M 0 := le_max_right M 0
  have hZ_bdd : ∀ x, |Z x| ≤ 2 * max M 0 := fun x => by
    have hU_int : Integrable U μ :=
      (integrable_const (max M 0)).mono' mU.aestronglyMeasurable
        (ae_of_all _ fun y => (hU_bdd y).trans (le_max_left M 0))
    have hmean : |∫ y, U y ∂μ| ≤ max M 0 := by
      calc |∫ y, U y ∂μ| ≤ ∫ y, |U y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _, max M 0 ∂μ := integral_mono hU_int.abs (integrable_const _)
            (fun y => (hU_bdd y).trans (le_max_left M 0))
        _ = max M 0 := by simp [integral_const, probReal_univ]
    calc |U x - ∫ y, U y ∂μ| ≤ |U x| + |∫ y, U y ∂μ| := abs_sub _ _
      _ ≤ max M 0 + max M 0 := add_le_add ((hU_bdd x).trans (le_max_left M 0)) hmean
      _ = 2 * max M 0 := by ring
  have hZp_int : Integrable (fun x => (Zp x) ^ q) μ :=
    integrable_rpow_of_bounded hq_pos.le ((mU.sub measurable_const).max measurable_const)
      (fun x => le_max_right _ 0) (fun x => max_le ((le_abs_self _).trans (hZ_bdd x)) (by linarith))
  have hZm_int : Integrable (fun x => (Zm x) ^ q) μ :=
    integrable_rpow_of_bounded hq_pos.le (((mU.sub measurable_const).neg).max measurable_const)
      (fun x => le_max_right _ 0) (fun x => max_le ((neg_le_abs _).trans (hZ_bdd x)) (by linarith))
  have hadd : (∫ x, |Z x| ^ q ∂μ) = (∫ x, (Zp x) ^ q ∂μ) + (∫ x, (Zm x) ^ q ∂μ) := by
    simp_rw [hsplit]
    exact integral_add hZp_int hZm_int
  have hsubadd : ((∫ x, (Zp x) ^ q ∂μ) + (∫ x, (Zm x) ^ q ∂μ)) ^ (1 / q) ≤
      (∫ x, (Zp x) ^ q ∂μ) ^ (1 / q) + (∫ x, (Zm x) ^ q ∂μ) ^ (1 / q) :=
    Real.rpow_add_le_add_rpow (integral_nonneg fun x => rpow_nonneg (le_max_right _ 0) q)
      (integral_nonneg fun x => rpow_nonneg (le_max_right _ 0) q)
      (by positivity) (by rw [div_le_one hq_pos]; linarith)
  rw [hadd]
  calc ((∫ x, (Zp x) ^ q ∂μ) + (∫ x, (Zm x) ^ q ∂μ)) ^ (1 / q)
      ≤ (∫ x, (Zp x) ^ q ∂μ) ^ (1 / q) + (∫ x, (Zm x) ^ q ∂μ) ^ (1 / q) := hsubadd
    _ ≤ Real.sqrt (lqKappa * q) * (∫ x, (vPlus P U x) ^ (q / 2) ∂μ) ^ (1 / q) +
        Real.sqrt (lqKappa * q) * (∫ x, (vMinus P U x) ^ (q / 2) ∂μ) ^ (1 / q) :=
        add_le_add (lq_efronStein_pos P mU hU_bdd hq) (lq_efronStein_neg P mU hU_bdd hq)
    _ = Real.sqrt (lqKappa * q) *
        ((∫ x, (vPlus P U x) ^ (q / 2) ∂μ) ^ (1 / q) +
         (∫ x, (vMinus P U x) ^ (q / 2) ∂μ) ^ (1 / q)) := by ring

/-- Full symmetric replacement variance proxy:
$V_{\mathrm{sym}}(z) = \sum_i \int (U(z) - U(\mathrm{update}\, z\, i\, x))^2 \, dP_i(x)$. -/
def vSym {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : Fin n → Measure X) (U : (Fin n → X) → ℝ) (z : Fin n → X) : ℝ :=
  ∑ i, ∫ x, (U z - U (Function.update z i x)) ^ 2 ∂P i

/-- **Replacement-difference two-sided $L_q$ Efron–Stein corollary**:
$$(\mathbb{E}[|U - \mathbb{E} U|^q])^{1/q} \le 2\sqrt{\kappa q}\,(\mathbb{E}[V_{\mathrm{sym}}^{q/2}])^{1/q}.$$ -/
theorem lq_efronStein_sym {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {U : (Fin n → X) → ℝ} {M : ℝ} (mU : Measurable U) (hU_bdd : ∀ x, |U x| ≤ M)
    {q : ℝ} (hq : 2 ≤ q) :
    let μ := Measure.pi P
    (∫ x, |U x - ∫ y, U y ∂μ| ^ q ∂μ) ^ (1 / q) ≤
      2 * Real.sqrt (lqKappa * q) * (∫ x, (vSym P U x) ^ (q / 2) ∂μ) ^ (1 / q) := by
  intro μ
  have hM : 0 ≤ max M 0 := le_max_right M 0
  have hq_pos : 0 < q := by linarith
  have hdiff_sq_le : ∀ (x : Fin n → X) (i : Fin n) (y : X),
      (U x - U (Function.update x i y)) ^ 2 ≤ (2 * max M 0) ^ 2 := by
    intro x i y
    have h1 : |U x| ≤ max M 0 := (hU_bdd x).trans (le_max_left M 0)
    have h2 : |U (Function.update x i y)| ≤ max M 0 :=
      (hU_bdd (Function.update x i y)).trans (le_max_left M 0)
    have h3 : |U x - U (Function.update x i y)| ≤ 2 * max M 0 := by
      calc |U x - U (Function.update x i y)|
          ≤ |U x| + |U (Function.update x i y)| := abs_sub _ _
        _ ≤ max M 0 + max M 0 := add_le_add h1 h2
        _ = 2 * max M 0 := by ring
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * max M 0)]; exact h3)
  have hvS_meas : Measurable (vSym P U) := by
    unfold vSym
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    have hm : Measurable (fun p : (Fin n → X) × X => (U p.1 - U (Function.update p.1 i p.2)) ^ 2) :=
      ((mU.comp measurable_fst).sub (mU.comp measurable_update')).pow_const 2
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hvS_nn : ∀ x, 0 ≤ vSym P U x := fun x =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hvS_bdd : ∀ x, vSym P U x ≤ n * (2 * max M 0) ^ 2 := fun x => by
    unfold vSym
    calc ∑ i : Fin n, ∫ y, (U x - U (Function.update x i y)) ^ 2 ∂P i
        ≤ ∑ _i : Fin n, (2 * max M 0) ^ 2 := Finset.sum_le_sum fun i _ => by
          have hle := integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
            (integrable_const ((2 * max M 0) ^ 2) : Integrable _ (P i)) (ae_of_all _ fun y => hdiff_sq_le x i y)
          simpa [integral_const, probReal_univ] using hle
      _ = n * (2 * max M 0) ^ 2 := by simp
  have hvS_int : Integrable (fun x => (vSym P U x) ^ (q / 2)) μ :=
    integrable_rpow_of_bounded (by linarith) hvS_meas hvS_nn hvS_bdd
  have hslice_int : ∀ (x : Fin n → X) (i : Fin n),
      Integrable (fun y => (U x - U (Function.update x i y)) ^ 2) (P i) := fun x i => by
    have hm : Measurable (fun y => (U x - U (Function.update x i y)) ^ 2) :=
      ((mU.comp (measurable_update'.comp (measurable_const.prodMk measurable_id))).const_sub (U x)).pow_const 2
    refine (integrable_const ((2 * max M 0) ^ 2)).mono' hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdiff_sq_le x i y
  have hvp_le : ∀ x, vPlus P U x ≤ vSym P U x := fun x => by
    unfold vPlus vSym
    refine Finset.sum_le_sum fun i _ =>
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hslice_int x i) (ae_of_all _ fun y => ?_)
    dsimp only
    by_cases h : 0 ≤ U x - U (Function.update x i y)
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h), zero_pow two_ne_zero]; exact sq_nonneg _
  have hvm_le : ∀ x, vMinus P U x ≤ vSym P U x := fun x => by
    unfold vMinus vPlus vSym
    refine Finset.sum_le_sum fun i _ =>
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hslice_int x i) (ae_of_all _ fun y => ?_)
    dsimp only
    have hsq : (-U x - -U (Function.update x i y)) ^ 2 = (U x - U (Function.update x i y)) ^ 2 := by ring
    rw [← hsq]
    by_cases h : 0 ≤ -U x - -U (Function.update x i y)
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h), zero_pow two_ne_zero]; exact sq_nonneg _
  have hvp_nn : ∀ x, 0 ≤ vPlus P U x := fun x =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hvm_nn : ∀ x, 0 ≤ vMinus P U x := fun x => by
    unfold vMinus vPlus
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hvp_int : (∫ x, (vPlus P U x) ^ (q / 2) ∂μ) ^ (1 / q) ≤ (∫ x, (vSym P U x) ^ (q / 2) ∂μ) ^ (1 / q) := by
    apply rpow_le_rpow (integral_nonneg fun x => rpow_nonneg (hvp_nn x) _) _ (by positivity)
    exact integral_mono_of_nonneg (ae_of_all _ fun x => rpow_nonneg (hvp_nn x) _)
      hvS_int (ae_of_all _ fun x => rpow_le_rpow (hvp_nn x) (hvp_le x) (by linarith))
  have hvm_int : (∫ x, (vMinus P U x) ^ (q / 2) ∂μ) ^ (1 / q) ≤ (∫ x, (vSym P U x) ^ (q / 2) ∂μ) ^ (1 / q) := by
    apply rpow_le_rpow (integral_nonneg fun x => rpow_nonneg (hvm_nn x) _) _ (by positivity)
    exact integral_mono_of_nonneg (ae_of_all _ fun x => rpow_nonneg (hvm_nn x) _)
      hvS_int (ae_of_all _ fun x => rpow_le_rpow (hvm_nn x) (hvm_le x) (by linarith))
  calc (∫ x, |U x - ∫ y, U y ∂μ| ^ q ∂μ) ^ (1 / q)
      ≤ Real.sqrt (lqKappa * q) *
          ((∫ x, (vPlus P U x) ^ (q / 2) ∂μ) ^ (1 / q) +
           (∫ x, (vMinus P U x) ^ (q / 2) ∂μ) ^ (1 / q)) := lq_efronStein_abs P mU hU_bdd hq
    _ ≤ Real.sqrt (lqKappa * q) *
          ((∫ x, (vSym P U x) ^ (q / 2) ∂μ) ^ (1 / q) +
           (∫ x, (vSym P U x) ^ (q / 2) ∂μ) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left (add_le_add hvp_int hvm_int) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (lqKappa * q) * (∫ x, (vSym P U x) ^ (q / 2) ∂μ) ^ (1 / q) := by ring

end LqEfronStein

end PositiveReplacement
