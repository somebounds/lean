import SomeBounds.Chaining.GenericChaining.Tail
import SomeBounds.Chaining.GenericChaining.MajorizingMeasures

/-!
# Comparison with Gaussian width

Collapse coincident images only on a finite set of indices, where the
zero-scale hypothesis identifies all such observations simultaneously.
Then exhaust a dense sequence. Only the sample paths need be continuous.
-/

noncomputable section
open MeasureTheory Finset TopologicalSpace
open Real (exp)
open scoped Classical RealInnerProductSpace
namespace GenericChaining

def C_gc : ℝ := 7 + 8 * majorizingConstant

theorem one_le_C_gc : 1 ≤ C_gc := by
  unfold C_gc
  linarith [majorizingConstant_pos]

variable {d : ℕ} {T : Set (V d)} {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L D u : ℝ}

/-- A finite comparison inside a bounded ambient set T. Distinct
indices may have the same image and the anchor only needs to be in F. -/
theorem genericChaining_finite (F : Finset ι) (Z : ι → Ω → ℝ) (y : ι → V d)
    (t0 : ι) (ha : t0 ∈ F) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hT : Bornology.IsBounded T) (hy : ∀ t ∈ F, y t ∈ T)
    (h0 : ∀ ω, Z t0 ω = 0)
    (hZ : ∀ s ∈ F, ∀ t ∈ F, HasPsi2Bound P (fun ω => Z t ω - Z s ω) (L * ‖y t - y s‖))
    (hd : ∀ t ∈ F, ‖y t - y t0‖ ≤ D) (hu : 0 ≤ u) :
    P.real {ω | ∃ t ∈ F, C_gc * L * (gaussWidth T + u*D) < |Z t ω|} ≤
      2 * exp (-u^2) := by
  let S := F.image y
  have hn : y t0 ∈ S := mem_image_of_mem _ ha
  have hs : (S : Set (V d)) ⊆ T := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact hy t ht
  have hpre (x : V d) : ∃ t ∈ F, x ∈ S → y t = x := by
    by_cases hx : x ∈ S
    · obtain ⟨t, ht, he⟩ := mem_image.mp hx
      exact ⟨t, ht, fun _ => he⟩
    · exact ⟨t0, ha, fun h => (hx h).elim⟩
  choose r hr he using hpre
  let X (x : V d) := Z (r x)
  have hagree : ∀ᵐ ω ∂P, ∀ t ∈ F, X (y t) ω = Z t ω := by
    apply (ae_ball_iff F.finite_toSet.countable).2
    intro t ht
    have h := hZ t ht (r (y t)) (hr _)
    rw [he _ (mem_image_of_mem y ht), sub_self, norm_zero, mul_zero] at h
    exact (h.2.1 rfl).mono fun _ hw => sub_eq_zero.mp hw
  have hX (x) (hx : x ∈ S) (z) (hz : z ∈ S) :
      HasPsi2Bound P (fun ω => X x ω - X z ω) (L * dist x z) := by
    have h := hZ (r z) (hr _) (r x) (hr _)
    rw [he _ hx, he _ hz, ← dist_eq_norm] at h
    exact h
  have hdist (x) (hx : x ∈ S) : dist x (y t0) ≤ D := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    rw [dist_eq_norm]
    exact hd t ht
  obtain ⟨π, hπ, hc⟩ := majorizingChain (T := S) ⟨_, hn⟩
  have hW := gaussWidth_mono (show (S : Set (V d)).Nonempty from ⟨_, hn⟩) hs hT
  have hw := gaussWidth_nonneg ⟨_, hy _ ha⟩ hT
  have hB : 7*u*(L*D) + 8*L*(majorizingConstant * gaussWidth (S : Set (V d))) ≤
      C_gc * L * (gaussWidth T + u*D) := by
    have hM := majorizingConstant_pos
    unfold C_gc
    linarith [mul_le_mul_of_nonneg_left hW (show 0 ≤ L * majorizingConstant by positivity),
      mul_nonneg hL hw, show 0 ≤ L * majorizingConstant * u * D by positivity]
  refine le_trans ?_ (chaining_tail hπ hc hn hL hdist X hX hu)
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [hagree] with ω hω
  rintro ⟨t, ht, hex⟩
  refine ⟨y t, mem_image_of_mem _ ht, ?_⟩
  rw [hω t ht, hω t0 ha, h0, sub_zero]
  exact hB.trans_lt hex

/-- A dense sequence detects strict exceedances of continuous paths.
Continuity from below for the outer measure requires no measurability
of the coordinate maps. -/
theorem genericChaining_separable [Nonempty ι] [TopologicalSpace ι] [SeparableSpace ι]
    (Z : ι → Ω → ℝ) (y : ι → V d) (t0 : ι) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hT : Bornology.IsBounded T) (hy : ∀ t, y t ∈ T)
    (hcont : ∀ ω, Continuous (fun t => Z t ω)) (h0 : ∀ ω, Z t0 ω = 0)
    (hZ : ∀ s t, HasPsi2Bound P (fun ω => Z t ω - Z s ω) (L * ‖y t - y s‖))
    (hd : ∀ t, ‖y t - y t0‖ ≤ D) (hu : 0 ≤ u) :
    P.real {ω | ∃ t, C_gc * L * (gaussWidth T + u*D) < |Z t ω|} ≤
      2 * exp (-u^2) := by
  let F (n : ℕ) := insert t0 ((range n).image (denseSeq ι))
  let b := C_gc * L * (gaussWidth T + u*D)
  let A (n : ℕ) := {ω | ∃ t ∈ F n, b < |Z t ω|}
  have hm : Monotone A := by
    intro n m hnm ω hω
    obtain ⟨x, hx, he⟩ := hω
    exact ⟨x, insert_subset_insert t0 (image_mono (denseSeq ι) (range_mono hnm)) hx, he⟩
  have hsub : {ω | ∃ t, b < |Z t ω|} ⊆ ⋃ n, A n := by
    rintro ω ⟨t, ht⟩
    have ho : IsOpen {s | b < |Z s ω|} := isOpen_lt continuous_const (hcont ω).abs
    obtain ⟨i, hi⟩ := (denseRange_denseSeq ι).exists_mem_open ho ⟨t, ht⟩
    exact Set.mem_iUnion.mpr ⟨i+1, denseSeq ι i, mem_insert_of_mem
      (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_self i))), hi⟩
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans ?_)
  rw [hm.measure_iUnion]
  refine iSup_le fun n => ?_
  have h := genericChaining_finite (F n) Z y t0 (mem_insert_self _ _) hL hD hT
    (fun t _ => hy t) h0 (fun s _ t _ => hZ s t) (fun t _ => hd t) hu
  exact (ofReal_measureReal (measure_ne_top P (A n))).symm.le.trans (ENNReal.ofReal_le_ofReal h)

end GenericChaining
