module

public import Mathlib.MeasureTheory.Integral.IntervalAverage

/-! # Products of block averages on partitions of a compact interval -/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology Interval

namespace BlockAverageKernel

/-- A partition of `[0,T]` with endpoints `point 0, …, point blocks`. -/
structure Partition (T : ℝ) where
  blocks : ℕ
  nonempty : 0 < blocks
  point : ℕ → ℝ
  first : point 0 = 0
  last : point blocks = T
  increasing : StrictMonoOn point (Iic blocks)

variable {T : ℝ}

/-- Maximum length of the partition's blocks. -/
noncomputable def Partition.mesh (p : Partition T) : ℝ :=
  (Finset.range p.blocks).sup' (Finset.nonempty_range_iff.mpr p.nonempty.ne')
    (fun k => p.point (k + 1) - p.point k)

/-- Length-weighted mean of the products of the two interval averages. -/
noncomputable def Partition.kernelEntry (p : Partition T) (f g : ℝ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range p.blocks,
    let a := p.point k
    let b := p.point (k + 1)
    (b - a) * ((∫ s in a..b, f s) / (b - a)) * ((∫ s in a..b, g s) / (b - a))) / T

private theorem block_geometry (p : Partition T) {k : ℕ} (hk : k < p.blocks) :
    p.point k < p.point (k + 1) ∧ Icc (p.point k) (p.point (k + 1)) ⊆ Icc 0 T := by
  have hsucc : k + 1 ≤ p.blocks := hk
  refine ⟨p.increasing hk.le hsucc (Nat.lt_succ_self _), Icc_subset_Icc ?_ ?_⟩
  · rw [← p.first]
    exact p.increasing.monotoneOn (Nat.zero_le _) hk.le (Nat.zero_le _)
  · exact (p.increasing.monotoneOn hsucc (mem_Iic.mpr (le_refl p.blocks)) hsucc).trans_eq p.last

/-- On one block, replacing `g` by its mean costs at most the length times
a bound on `|f|` times a bound on the oscillation of `g`. -/
private theorem block_error {a b B η : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hB : ∀ x ∈ Icc a b, |f x| ≤ B)
    (hosc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ η) :
    |(b - a) * ((∫ s in a..b, f s) / (b - a)) * ((∫ s in a..b, g s) / (b - a)) -
      (∫ s in a..b, f s * g s)| ≤ (B * η) * (b - a) := by
  obtain ⟨c, hc, hmean⟩ := exists_eq_interval_average hab.ne (by
    simpa [uIcc_of_le hab.le] using hg)
  have hc' : c ∈ Icc a b := Ioo_subset_Icc_self (by simpa [uIoo_of_lt hab] using hc)
  rw [interval_average_eq_div] at hmean
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne'), ← hmean,
    ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub (μ := volume)
      (f := fun x => f x * g c) (g := fun x => f x * g x)
      ((hf.mul continuousOn_const).intervalIntegrable_of_Icc hab.le)
      ((hf.mul hg).intervalIntegrable_of_Icc hab.le)]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := B * η) (f := fun x => f x * g c - f x * g x) (by
      intro x hx
      have hx' : x ∈ Icc a b := Ioc_subset_Icc_self (by simpa [uIoc_of_le hab.le] using hx)
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB x hx') (hosc c hc' x hx') (abs_nonneg _) ((abs_nonneg _).trans (hB x hx')))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab.le)] using hbound

/-- As the maximum block length tends to zero, the normalized sum of products
of block averages converges to the normalized integral of the pointwise product. -/
theorem tendsto_kernelEntry {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (P : ℕ → Partition T) (hmesh : Tendsto (fun m => (P m).mesh) atTop (𝓝 0)) :
    Tendsto (fun m => (P m).kernelEntry f g) atTop (𝓝 ((∫ s in (0 : ℝ)..T, f s * g s) / T)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hT.le⟩)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (B + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) η hη
  filter_upwards [hmesh.eventually_lt_const hδ] with m hm
  let p := P m
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := p.point) (n := p.blocks) (μ := volume) (f := fun s => f s * g s) (by
      intro k hk
      obtain ⟨hab, hsub⟩ := block_geometry p hk
      exact ((hf.mul hg).mono hsub).intervalIntegrable_of_Icc hab.le)
  rw [p.first, p.last] at hsum
  rw [Real.dist_eq, Partition.kernelEntry, ← sub_div, abs_div, abs_of_pos hT, ← hsum,
    ← Finset.sum_sub_distrib, div_lt_iff₀ hT]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range p.blocks, (B * η) * (p.point (k + 1) - p.point k) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hab, hsub⟩ := block_geometry p (Finset.mem_range.mp hk)
      apply block_error hab (hf.mono hsub) (hg.mono hsub)
      · exact fun x hx => hB x (hsub hx)
      · intro x hx y hy
        have hlen : p.point (k + 1) - p.point k ≤ p.mesh :=
          Finset.le_sup' (fun j => p.point (j + 1) - p.point j) hk
        exact hosc x (hsub hx) y (hsub hy) ((Real.dist_le_of_mem_Icc hx hy).trans (hlen.trans hm.le))
    _ = (B * η) * T := by rw [← Finset.mul_sum, Finset.sum_range_sub, p.first, p.last, sub_zero]
    _ < ε * T := by
      apply mul_lt_mul_of_pos_right _ hT
      have he : η * (B + 1) = ε := div_mul_cancel₀ _ (by linarith : B + 1 ≠ 0)
      nlinarith

end BlockAverageKernel
