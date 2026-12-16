import SomeBounds.Concentration.PositiveReplacement
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Efron–Stein for a supremum with deterministic offsets

For each candidate j, subtract the sample average of u j from d j. Both the
law and the function being averaged may depend on the observation index.
The offset disappears when we compare the same candidate on two samples. -/

open Set MeasureTheory ProbabilityTheory Filter Topology

namespace MaximalEfronStein

variable {Z ι : Type*} [MeasurableSpace Z] {n : ℕ}

omit [MeasurableSpace Z] in
private theorem score_diff (u : Fin n → Z → ℝ) (s : Fin n → Z) (i : Fin n) (z : Z) (d : ℝ) :
    (d - (∑ k, u k (s k)) / n) - (d - (∑ k, u k (Function.update s i z k)) / n) =
      (u i z - u i (s i)) / n := by
  have hv : (fun k => u k (Function.update s i z k)) =
      Function.update (fun k => u k (s k)) i (u i z) := by
    funext k
    by_cases hk : k = i <;> simp [hk]
  rw [show (∑ k, u k (Function.update s i z k)) =
      u i z + ∑ k ∈ (Finset.univ \ {i}), u k (s k) by
    exact (congrArg (fun v : Fin n → ℝ => ∑ k, v k) hv).trans
      (Finset.sum_update_of_mem (Finset.mem_univ i) _ _)]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun k => u k (s k))]
  ring

private theorem pos_increment_sq {x a b m : ℝ} (hm : 0 < m) (hx : x ≤ (a - b) / m) :
    (max x 0)^2 ≤ (2 / m^2) * (a^2 + b^2) := by
  have h : max x 0 ≤ |a - b| / m := max_le
    (hx.trans (div_le_div_of_nonneg_right (le_abs_self _) hm.le)) (by positivity)
  calc
    _ ≤ (|a - b| / m)^2 := pow_le_pow_left₀ (le_max_right _ _) h 2
    _ ≤ _ := by
      rw [div_pow, sq_abs]
      field_simp [hm.ne']
      nlinarith [sq_nonneg (a + b)]

-- With the original sample fixed, take the score level t up to the supremum.
private theorem cost_limit {μ : Measure Z} [IsProbabilityMeasure μ]
    (f : Z → ℝ) (hf : MemLp f 2 μ) (a : ℝ) :
    Tendsto (fun t => ∫ z, (max (t - f z) 0)^2 ∂μ) (𝓝[<] a)
      (𝓝 (∫ z, (max (a - f z) 0)^2 ∂μ)) := by
  have hi (t : ℝ) : Integrable (fun z => (max (t - f z) 0)^2) μ :=
    (((memLp_const t).sub hf).sup (memLp_const (0 : ℝ))).integrable_sq
  apply tendsto_integral_filter_of_dominated_convergence (fun z => (max (a - f z) 0)^2)
    (.of_forall fun t => (hi t).aestronglyMeasurable) _ (hi a)
  · refine .of_forall fun z => ?_
    exact (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds).max
      tendsto_const_nhds).pow 2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub (le_of_lt (show t < a from ht)) le_rfl) le_rfl) 2

variable (P : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (P i)]
local notation "𝔓" => Measure.pi P

/-- Maximal Efron–Stein for independent observations. H bounds the sample
second moments simultaneously and U bounds the mean second moment for each
candidate. Take the respective suprema for the sharpest such bounds.
No countability or attainment assumption is needed once the almost sure
supremum Y and the envelope H have the indicated moments. -/
theorem variance_le (hn : 0 < n) (u : ι → Fin n → Z → ℝ) (d : ι → ℝ)
    (hu : ∀ j i, MemLp (u j i) 2 (P i))
    (Y : (Fin n → Z) → ℝ) (hY : MemLp Y 2 𝔓)
    (hsup : ∀ᵐ s ∂𝔓, IsLUB (range fun j => d j - (∑ i, u j i (s i)) / n) (Y s))
    (H : (Fin n → Z) → ℝ) (hH : Integrable H 𝔓)
    (henv : ∀ᵐ s ∂𝔓, ∀ j, (∑ i, (u j i (s i))^2) / n ≤ H s)
    (U : ℝ) (hU : ∀ j, (∑ i, ∫ z, (u j i z)^2 ∂P i) / n ≤ U) :
    Var[Y; 𝔓] ≤ 2 * (𝔓[H] + U) / n := by
  let fresh (i : Fin n) (s : Fin n → Z) (z : Z) := Y (Function.update s i z)
  let K (i : Fin n) (p : (Fin n → Z) × Z) := (max (Y p.1 - fresh i p.1 p.2) 0)^2
  let S (s : Fin n → Z) (j : ι) := d j - (∑ i, u j i (s i)) / n
  have repl := PositiveReplacement.replacement_preserves_rows P
  have hK (i) : Integrable (K i) ((𝔓).prod (P i)) :=
    (((hY.comp_fst (P i)).sub (hY.comp_measurePreserving (repl i))).sup
      (memLp_const (0 : ℝ))).integrable_sq
  have slices : ∀ᵐ s ∂𝔓, ∀ i, MemLp (fresh i s) 2 (P i) ∧
      ∀ᵐ z ∂P i, IsLUB (range (S (Function.update s i z))) (fresh i s z) := by
    refine ae_all_iff.mpr fun i => ?_
    have hf := hY.comp_measurePreserving (repl i)
    filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.integrable_sq.prod_right_ae,
      Measure.ae_ae_of_ae_prod ((repl i).quasiMeasurePreserving.ae hsup)] with s hm hs hr
    exact ⟨(memLp_two_iff_integrable_sq hm).2 hs, hr⟩
  let upper := fun s => (2 / (n : ℝ)) * (U + H s)
  have hi : Integrable upper 𝔓 := ((integrable_const _).add hH).const_mul _
  calc
    _ ≤ ∑ i, ∫ p, K i p ∂((𝔓).prod (P i)) := PositiveReplacement.variance_le P Y hY
    _ = ∑ i, ∫ s, ∫ z, K i (s, z) ∂P i ∂𝔓 :=
      Finset.sum_congr rfl fun i _ => integral_prod _ (hK i)
    _ = ∫ s, ∑ i, ∫ z, K i (s, z) ∂P i ∂𝔓 :=
      (integral_finsetSum _ fun i _ => (hK i).integral_prod_left).symm
    _ ≤ ∫ s, upper s ∂𝔓 := by
      apply integral_mono_of_nonneg (.of_forall fun _ =>
        Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _) hi
      filter_upwards [hsup, henv, slices] with s hs he hf
      -- A single candidate with score above t controls all n replacements.
      let cost (t : ℝ) (i : Fin n) := ∫ z, (max (t - fresh i s z) 0)^2 ∂P i
      have lim : Tendsto (fun t => ∑ i, cost t i) (𝓝[<] (Y s)) (𝓝 (∑ i, cost (Y s) i)) :=
        tendsto_finsetSum _ fun i _ => cost_limit _ (hf i).1 _
      apply le_of_tendsto lim
      filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨_, ⟨j, rfl⟩, hj, _⟩ := hs.exists_between (show t < Y s from ht)
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      let C := 2 / (n : ℝ)^2
      have each (i : Fin n) :
          cost t i ≤ C * ((∫ z, (u j i z)^2 ∂P i) + (u j i (s i))^2) := by
        let bound := fun z => C * ((u j i z)^2 + (u j i (s i))^2)
        have hb : Integrable bound (P i) :=
          ((hu j i).integrable_sq.add (integrable_const _)).const_mul C
        calc
          _ ≤ ∫ z, bound z ∂P i := by
            apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hb
            filter_upwards [(hf i).2] with z hz
            apply pos_increment_sq hn'
            rw [← score_diff (u j) s i z (d j)]
            exact sub_le_sub hj.le (hz.1 (mem_range_self j))
          _ = _ := by
            dsimp only [bound]
            rw [integral_const_mul, integral_add (hu j i).integrable_sq (integrable_const _)]
            simp
      apply (Finset.sum_le_sum fun i _ => each i).trans
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have h := add_le_add (hU j) (he j)
      rw [← add_div] at h
      apply le_trans _ (mul_le_mul_of_nonneg_left h (show 0 ≤ 2 / (n : ℝ) by positivity))
      apply le_of_eq
      dsimp [C]
      ring
    _ = _ := by
      dsimp only [upper]
      rw [integral_const_mul, integral_add (integrable_const U) hH]
      simp
      ring

end MaximalEfronStein
