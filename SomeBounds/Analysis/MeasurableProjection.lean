/-
The first two sections adapt Dhruv Gupta's ChoquetCapacity and AnalyticMeasurability
from https://github.com/Zetetic-Dhruv/formal-learning-theory-kernel/tree/cdc4fc3df3d4f9487c7f91872487a8eff120d188/FLT_Proofs/PureMath
under Apache 2.0. See licenses/Apache-2.0.txt. Imports are collected here,
names and syntax are updated to the pinned Mathlib, and the final almost-everywhere
equality uses ae_eq_set directly. This port extracts the projection proof from
bregman-duality and specializes it to the Shapiro rules.
-/
import SomeBounds.Analysis.Shapiro
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
/-
Copyright (c) 2026 Dhruv Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dhruv Gupta
-/
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Metrizable.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Real

/-!
# Choquet Capacity Theory

Pure measure-theoretic infrastructure for proving analytic sets are universally measurable.

## Main definitions and results

- `IsChoquetCapacity`: abstract Choquet capacity axioms
- `measure_isChoquetCapacity`: finite Borel measures on Polish spaces are Choquet capacities
- `compactCap`: compact capacity (sup of measure over compact subsets)
- `MeasurableSet.compactCap_eq`: on measurable sets, compact capacity = measure
- `AnalyticSet.cap_eq_iSup_isCompact`: Choquet capacitability theorem
- `AnalyticSet.compactCap_eq`: for analytic sets, compact capacity = measure

## References

- Choquet, "Theory of capacities", Annales de l'Institut Fourier, 1954
- Kechris, "Classical Descriptive Set Theory", Theorem 30.13
-/

universe u

open MeasureTheory Set Filter Topology

/-! ## Compact capacity -/

/-- Compact capacity of a set `s` relative to a measure `μ`: the supremum of `μ K` over
compact subsets `K ⊆ s`. The inner-regularity functional whose equality with `μ s`
characterises measurability for analytic sets. -/
noncomputable def MeasureTheory.compactCap
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (s : Set α) : ENNReal :=
  sSup {r : ENNReal | ∃ K : Set α, IsCompact K ∧ K ⊆ s ∧ r = μ K}

/-- Compact capacity is monotone in its set argument: enlarging `s` enlarges the family
of compact subsets and so the supremum. -/
theorem MeasureTheory.compactCap_mono
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {s t : Set α} (hst : s ⊆ t) :
    MeasureTheory.compactCap μ s ≤ MeasureTheory.compactCap μ t := by
  apply sSup_le_sSup
  rintro r ⟨K, hKc, hKs, rfl⟩
  exact ⟨K, hKc, hKs.trans hst, rfl⟩

/-! ## Choquet capacity structure -/

/-- Bundled record of the three Choquet capacity axioms for a functional
`cap : Set α → ℝ≥0∞`: monotonicity, sequential continuity from below along increasing
unions, and sequential continuity from above along decreasing intersections of *closed*
sets. The third axiom is what distinguishes a capacity from a general outer measure; it
is the asymmetry that makes the capacitability theorem possible. Every finite Borel
measure on a Polish space is a Choquet capacity (`measure_isChoquetCapacity`). -/
structure MeasureTheory.IsChoquetCapacity
    {α : Type*} [TopologicalSpace α]
    (cap : Set α → ENNReal) : Prop where
  mono : ∀ {s t : Set α}, s ⊆ t → cap s ≤ cap t
  iUnion_nat : ∀ (f : ℕ → Set α), Monotone f →
    cap (⋃ n, f n) = ⨆ n, cap (f n)
  iInter_closed : ∀ (f : ℕ → Set α), Antitone f →
    (∀ n, IsClosed (f n)) →
    cap (⋂ n, f n) = ⨅ n, cap (f n)

/-! ## Finite Borel measures on Polish spaces are Choquet capacities -/

/-- Every finite Borel measure on a Polish space is a Choquet capacity. Monotonicity
and the increasing-union axiom are immediate from `measure_mono` and `measure_iUnion`;
the decreasing-closed-intersection axiom uses Mathlib's `Antitone.measure_iInter` for
finite measures on closed sets. The instance that lets the abstract capacitability
machinery be applied to ordinary probability measures. -/
theorem MeasureTheory.measure_isChoquetCapacity
    {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [PolishSpace α]
    (μ : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ] :
    MeasureTheory.IsChoquetCapacity (fun s : Set α => μ s) := by
  constructor
  · intro s t hst; exact measure_mono hst
  · intro f hf; exact hf.measure_iUnion
  · intro f hf hclosed
    exact hf.measure_iInter
      (fun n => (hclosed n).measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top μ (f 0)⟩

/-! ## Measurable sets: compact capacity = measure -/

/-- For Borel-measurable sets, `compactCap μ s = μ s`. Two-sided bound: monotonicity
gives `≤`, and the existing inner regularity of finite Borel measures on Polish spaces
(`MeasurableSet.exists_isCompact_lt_add`) gives `≥`. The easy half of the
capacitability statement; the analytic-set half requires the cylinder construction in
the rest of the file. -/
theorem MeasureTheory.MeasurableSet.compactCap_eq
    {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [PolishSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ]
    {s : Set α} (hs : MeasurableSet s) :
    MeasureTheory.compactCap μ s = μ s := by
  apply le_antisymm
  · apply sSup_le
    rintro r ⟨K, _, hKs, rfl⟩
    exact measure_mono hKs
  · show μ s ≤ MeasureTheory.compactCap μ s
    unfold MeasureTheory.compactCap
    have hbdd : BddAbove {r : ENNReal | ∃ K : Set α, IsCompact K ∧ K ⊆ s ∧ r = μ K} :=
      ⟨μ Set.univ, fun _ ⟨_, _, hLs, hr⟩ => hr ▸ measure_mono (hLs.trans (Set.subset_univ _))⟩
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hε_ne : (ε : ENNReal) ≠ 0 := ENNReal.coe_ne_zero.mpr hε.ne'
    obtain ⟨K, hKs, hKc, hlt⟩ := hs.exists_isCompact_lt_add (measure_ne_top μ s) hε_ne
    calc μ s ≤ μ K + ε := le_of_lt hlt
      _ ≤ sSup {r | ∃ K, IsCompact K ∧ K ⊆ s ∧ r = μ K} + ε := by
        gcongr
        exact le_csSup hbdd ⟨K, hKc, hKs, rfl⟩

/-! ## iSup rewrite of compactCap -/

private lemma compactCap_eq_iSup_isCompact
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (s : Set α) :
    MeasureTheory.compactCap μ s =
      ⨆ (K : Set α), ⨆ (_ : IsCompact K), ⨆ (_ : K ⊆ s), μ K := by
  unfold MeasureTheory.compactCap
  apply le_antisymm
  · apply sSup_le
    rintro r ⟨K, hKc, hKs, rfl⟩
    exact le_iSup_of_le K (le_iSup_of_le hKc (le_iSup_of_le hKs le_rfl))
  · apply iSup_le; intro K
    apply iSup_le; intro hKc
    apply iSup_le; intro hKs
    apply le_csSup
    · exact ⟨μ Set.univ, fun _ ⟨_, _, _, hr⟩ => hr ▸ measure_mono (Set.subset_univ _)⟩
    · exact ⟨K, hKc, hKs, rfl⟩

/-! ## Choquet capacitability - infrastructure -/

/-- Cylinder set: `{g : ℕ → ℕ | ∀ i ≤ n, g i ≤ N i}`. -/
private abbrev Cyl (N : ℕ → ℕ) (n : ℕ) : Set (ℕ → ℕ) :=
  {g | ∀ i, i ≤ n → g i ≤ N i}

/-- Bounded functions set: `{g : ℕ → ℕ | ∀ i, g i ≤ N i}`. -/
private abbrev Bnd (N : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {g | ∀ i, g i ≤ N i}

private lemma isCompact_bnd (N : ℕ → ℕ) : IsCompact (Bnd N) := by
  have : Bnd N = Set.pi Set.univ (fun i => Set.Iic (N i)) := by
    ext g
    simp only [Bnd, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Iic]
  rw [this]
  exact isCompact_univ_pi fun i => (Set.finite_Iic (N i)).isCompact

private lemma bnd_subset_cyl (N : ℕ → ℕ) (n : ℕ) : Bnd N ⊆ Cyl N n :=
  fun _ hg i _ => hg i

private lemma cyl_succ_eq (N : ℕ → ℕ) (n : ℕ) :
    Cyl N n = ⋃ k : ℕ, (Cyl N n ∩ {g | g (n + 1) ≤ k}) := by
  ext g; simp only [Cyl, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  exact ⟨fun h => ⟨g (n + 1), h, le_refl _⟩, fun ⟨_, h, _⟩ => h⟩

private lemma monotone_cyl_split (N : ℕ → ℕ) (n : ℕ) :
    Monotone (fun k => Cyl N n ∩ {g : ℕ → ℕ | g (n + 1) ≤ k}) := by
  intro a b hab x ⟨hx1, hx2⟩
  exact ⟨hx1, le_trans hx2 hab⟩

private lemma cyl_inter_eq_cyl_update (N : ℕ → ℕ) (n k : ℕ) :
    Cyl N n ∩ {g : ℕ → ℕ | g (n + 1) ≤ k} = Cyl (Function.update N (n + 1) k) (n + 1) := by
  ext g
  simp only [Cyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.update]
  constructor
  · rintro ⟨hg, hgk⟩ i hi
    by_cases heq : i = n + 1
    · subst heq; simp [hgk]
    · have : i ≤ n := by omega
      simp [heq, hg i this]
  · intro hg; constructor
    · intro i hi; specialize hg i (by omega); simp [show i ≠ n + 1 by omega] at hg; exact hg
    · specialize hg (n + 1) (le_refl _); simp at hg; exact hg

private lemma cyl_ext (N N' : ℕ → ℕ) (n : ℕ) (h : ∀ i, i ≤ n → N i = N' i) :
    Cyl N n = Cyl N' n := by
  ext g; simp only [Cyl, Set.mem_ofPred_eq]
  exact ⟨fun hg i hi => h i hi ▸ hg i hi, fun hg i hi => (h i hi).symm ▸ hg i hi⟩

/-- Truncation: replace g(i) by min(g(i), N(i)) to bring any g into bounded set. -/
private noncomputable def truncate (N : ℕ → ℕ) (g : ℕ → ℕ) : ℕ → ℕ :=
  fun i => min (g i) (N i)

private lemma truncate_mem_bnd (N : ℕ → ℕ) (g : ℕ → ℕ) : truncate N g ∈ Bnd N :=
  fun _ => min_le_right _ _

private lemma truncate_agree_on_cyl (N : ℕ → ℕ) (n : ℕ) (g : ℕ → ℕ) (hg : g ∈ Cyl N n) :
    ∀ i, i ≤ n → truncate N g i = g i := by
  intro i hi
  simp only [truncate, min_eq_left (hg i hi)]

/-- Key lemma: the intersection of closures of cylinder images equals the compact image.
    This uses truncation + sequential compactness. -/
private lemma iInter_closure_image_cyl_eq
    {α : Type*} [TopologicalSpace α] [PolishSpace α]
    {f : (ℕ → ℕ) → α} (hf : Continuous f) (N : ℕ → ℕ) :
    ⋂ n, closure (f '' Cyl N n) = f '' Bnd N := by
  have : T2Space α := inferInstance
  apply Set.Subset.antisymm
  · -- Hard direction: ⋂ closure(f '' Cyl N n) ⊆ f '' Bnd N
    -- Use metrizable structure for sequential arguments
    let := TopologicalSpace.upgradeIsCompletelyMetrizable α
    intro y hy
    simp only [Set.mem_iInter] at hy
    -- For each n, y ∈ closure(f '' Cyl N n), so pick z_n ∈ f '' Cyl N n close to y
    have : ∀ n, ∃ g ∈ Cyl N n, dist (f g) y < 1 / (↑n + 1) := by
      intro n
      have : y ∈ closure (f '' Cyl N n) := hy n
      rw [Metric.mem_closure_iff] at this
      obtain ⟨z, hz, hd⟩ := this (1 / (↑n + 1)) (by positivity)
      obtain ⟨g, hg, hfg⟩ := hz
      exact ⟨g, hg, by rw [hfg, dist_comm]; exact hd⟩
    choose g hg_cyl hg_dist using this
    -- Truncate: g'_n = truncate N (g n) ∈ Bnd N
    let g' : ℕ → (ℕ → ℕ) := fun n => truncate N (g n)
    have hg'_bnd : ∀ n, g' n ∈ Bnd N := fun n => truncate_mem_bnd N (g n)
    -- g' n agrees with g n on coordinates ≤ n
    have hg'_agree : ∀ n i, i ≤ n → g' n i = g n i :=
      fun n => truncate_agree_on_cyl N n (g n) (hg_cyl n)
    -- By compactness of Bnd N, g' has a convergent subsequence
    have hBnd_compact := isCompact_bnd N
    have hBnd_seq := hBnd_compact.isSeqCompact
    obtain ⟨g_star, hg_star_bnd, φ, hφ_strict, hg'_conv⟩ :=
      hBnd_seq (fun n => hg'_bnd n)
    -- g(φ n) also converges to g_star in ℕ → ℕ
    -- Because g' (φ n) and g (φ n) agree on coordinates ≤ φ n, and φ n → ∞
    have hg_conv : Tendsto (fun n => g (φ n)) atTop (𝓝 g_star) := by
      rw [tendsto_pi_nhds]
      intro i
      -- In discrete ℕ, convergence means eventually equal
      simp only [nhds_discrete, Filter.tendsto_pure]
      -- Eventually g'(φ n) i = g_star i (from hg'_conv)
      have hg'_ev : ∀ᶠ n in atTop, g' (φ n) i = g_star i := by
        rw [tendsto_pi_nhds] at hg'_conv
        have := hg'_conv i
        simp only [nhds_discrete, Filter.tendsto_pure] at this
        exact this
      -- Eventually φ n ≥ i (since φ is strictly monotone)
      have hφ_ev : ∀ᶠ n in atTop, i ≤ φ n :=
        (hφ_strict.tendsto_atTop).eventually (Filter.eventually_ge_atTop i)
      -- When both hold, g(φ n) i = g'(φ n) i = g_star i
      filter_upwards [hg'_ev, hφ_ev] with n h1 h2
      rw [← h1, hg'_agree (φ n) i h2]
    -- f(g(φ n)) → f(g_star) by continuity
    have hf_conv : Tendsto (fun n => f (g (φ n))) atTop (𝓝 (f g_star)) :=
      hf.continuousAt.tendsto.comp hg_conv
    -- f(g(φ n)) → y by the distance bound
    have hfy : Tendsto (fun n => f (g (φ n))) atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      -- 1/(n+1) → 0, so eventually 1/(φ n + 1) < ε
      have h1div : Tendsto (fun n : ℕ => (1 : ℝ) / (↑n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      -- φ n → ∞
      have hφ_top := hφ_strict.tendsto_atTop
      -- So 1/(φ n + 1) → 0
      have h_comp : Tendsto (fun n => (1 : ℝ) / (↑(φ n) + 1)) atTop (𝓝 0) :=
        h1div.comp hφ_top
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp h_comp) ε hε
      use M
      intro n hn
      have hdist_bound := hg_dist (φ n)
      have hsmall : (1 : ℝ) / (↑(φ n) + 1) < ε := by
        have h := hM n hn
        rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at h
        exact h
      exact lt_trans hdist_bound hsmall
    -- By uniqueness of limits in T2: f(g_star) = y
    have : f g_star = y := tendsto_nhds_unique hf_conv hfy
    exact ⟨g_star, hg_star_bnd, this⟩
  · -- Easy direction: f '' Bnd N ⊆ ⋂ closure(f '' Cyl N n)
    intro y hy
    simp only [Set.mem_iInter]
    intro n
    apply subset_closure
    obtain ⟨g, hg, hfg⟩ := hy
    exact ⟨g, bnd_subset_cyl N n hg, hfg⟩

/-! ## Choquet capacitability theorem -/

/-- **Choquet capacitability**: for analytic sets, capacity = supremum over compact subsets.
    Reference: Kechris, Classical Descriptive Set Theory, Theorem 30.13.

    The proof parametrizes the analytic set as `f(ℕ^ℕ)` for continuous `f`, builds
    `N : ℕ → ℕ` by induction using `iUnion_nat` at each coordinate, then uses
    `iInter_closed` on the closures of cylinder images and a truncation/compactness
    argument to show `⋂ closure(f '' Cyl N n) = f '' Bnd N` (compact). -/
theorem MeasureTheory.AnalyticSet.cap_eq_iSup_isCompact
    {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [PolishSpace α]
    {cap : Set α → ENNReal}
    (hcap : MeasureTheory.IsChoquetCapacity cap)
    {s : Set α} (hs : MeasureTheory.AnalyticSet s) :
    cap s = ⨆ (K : Set α), ⨆ (_ : IsCompact K), ⨆ (_ : K ⊆ s), cap K := by
  apply le_antisymm
  · -- Hard direction: cap s ≤ ⨆ K compact K⊆s, cap K
    rw [AnalyticSet] at hs
    rcases hs with rfl | ⟨f, hf_cont, hf_range⟩
    · exact le_iSup_of_le ∅ (le_iSup_of_le isCompact_empty
        (le_iSup_of_le (Set.empty_subset _) le_rfl))
    · subst hf_range
      apply le_of_forall_lt_imp_le_of_dense
      intro t ht
      -- Write range f = ⋃ k, f '' {g | g 0 ≤ k} (monotone in k)
      have hrange_union : range f = ⋃ k, f '' {g : ℕ → ℕ | g 0 ≤ k} := by
        rw [← Set.image_univ,
          show (Set.univ : Set (ℕ → ℕ)) = ⋃ k, {g : ℕ → ℕ | g 0 ≤ k} from by
            ext g; simp [Set.mem_iUnion]; exact ⟨g 0, le_refl _⟩,
          Set.image_iUnion]
      have hmono_base : Monotone (fun k => f '' {g : ℕ → ℕ | g 0 ≤ k}) := by
        intro a b hab; apply Set.image_mono; intro x (hx : x 0 ≤ a); exact le_trans hx hab
      rw [hrange_union, hcap.iUnion_nat _ hmono_base] at ht
      obtain ⟨k₀, hk₀⟩ := lt_iSup_iff.mp ht

      -- Rewrite the base set as a cylinder
      have hcyl0 : f '' {g : ℕ → ℕ | g 0 ≤ k₀} = f '' Cyl (fun _ => k₀) 0 := by
        congr 1; ext g; simp [Cyl]

      -- Recursive step: from cylinder at level n, find bound for level n+1
      have rec_step : ∀ (M : ℕ → ℕ) (n : ℕ), t < cap (f '' Cyl M n) →
          ∃ k, t < cap (f '' Cyl (Function.update M (n + 1) k) (n + 1)) := by
        intro M n hlt_M
        have hsplit : cap (f '' Cyl M n) =
            ⨆ k, cap (f '' (Cyl M n ∩ {g | g (n + 1) ≤ k})) := by
          conv_lhs => rw [cyl_succ_eq M n, Set.image_iUnion]
          exact hcap.iUnion_nat _
            (fun a b h => Set.image_mono (monotone_cyl_split M n h))
        rw [hsplit] at hlt_M
        obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt_M
        exact ⟨k, by rwa [cyl_inter_eq_cyl_update] at hk⟩

      -- Build N_seq : ℕ → (ℕ → ℕ) by Nat.rec
      let build : (n : ℕ) → { M : ℕ → ℕ // t < cap (f '' Cyl M n) } :=
        fun n => Nat.rec
          ⟨fun _ => k₀, hcyl0 ▸ hk₀⟩
          (fun m ⟨M_prev, hM_prev⟩ =>
            ⟨Function.update M_prev (m + 1)
              (Classical.choose (rec_step M_prev m hM_prev)),
             Classical.choose_spec (rec_step M_prev m hM_prev)⟩)
          n

      let N_seq : ℕ → (ℕ → ℕ) := fun n => (build n).val
      have hN_seq_prop : ∀ n, t < cap (f '' Cyl (N_seq n) n) :=
        fun n => (build n).property

      -- Consistency: N_seq (n+1) agrees with N_seq n on coordinates ≤ n
      have hN_seq_consistent : ∀ n i, i ≤ n → N_seq (n + 1) i = N_seq n i := by
        intro n i hi
        show (Function.update (N_seq n) (n + 1) _) i = N_seq n i
        exact Function.update_of_ne (by omega) ..

      -- Define N as the diagonal: N i = N_seq i i
      let N : ℕ → ℕ := fun i => N_seq i i

      -- N agrees with N_seq n on coordinates ≤ n
      have hN_agree : ∀ n i, i ≤ n → N i = N_seq n i := by
        intro n
        induction n with
        | zero => intro i hi; simp only [Nat.le_zero] at hi; subst hi; rfl
        | succ m ih =>
          intro i hi
          by_cases heq : i = m + 1
          · subst heq; rfl
          · have him : i ≤ m := by omega
            show N_seq i i = N_seq (m + 1) i
            rw [hN_seq_consistent m i him]
            exact ih i him

      -- Cyl N n = Cyl (N_seq n) n
      have hcyl_eq : ∀ n, Cyl N n = Cyl (N_seq n) n :=
        fun n => cyl_ext N (N_seq n) n (hN_agree n)

      -- t < cap(f '' Cyl N n) for all n
      have hcap_bound : ∀ n, t < cap (f '' Cyl N n) :=
        fun n => hcyl_eq n ▸ hN_seq_prop n

      -- Closures: E n = closure(f '' Cyl N n) are antitone closed sets with cap ≥ t
      set E := fun n => closure (f '' Cyl N n) with hE_def
      have hE_closed : ∀ n, IsClosed (E n) := fun _ => isClosed_closure
      have hE_anti : Antitone E := by
        intro m n hmn
        apply closure_mono
        apply Set.image_mono
        intro x (hx : ∀ i, i ≤ n → x i ≤ N i) i hi
        exact hx i (le_trans hi hmn)
      have hE_cap : ∀ n, t < cap (E n) := by
        intro n
        exact lt_of_lt_of_le (hcap_bound n) (hcap.mono subset_closure)

      -- By iInter_closed: cap(⋂ E n) = ⨅ cap(E n) ≥ t
      have hE_inter_cap : cap (⋂ n, E n) = ⨅ n, cap (E n) :=
        hcap.iInter_closed E hE_anti hE_closed
      have ht_le : t ≤ cap (⋂ n, E n) := by
        rw [hE_inter_cap]; exact le_iInf fun n => le_of_lt (hE_cap n)

      -- Key: ⋂ E n = f '' Bnd N (by iInter_closure_image_cyl_eq)
      have hkey : ⋂ n, E n = f '' Bnd N :=
        iInter_closure_image_cyl_eq hf_cont N

      -- f '' Bnd N is compact and ⊆ range f
      have hK_compact : IsCompact (f '' Bnd N) := (isCompact_bnd N).image hf_cont
      have hK_sub : f '' Bnd N ⊆ range f := Set.image_subset_range f _

      -- Conclude
      calc t ≤ cap (⋂ n, E n) := ht_le
        _ = cap (f '' Bnd N) := by rw [hkey]
        _ ≤ ⨆ (K : Set α), ⨆ (_ : IsCompact K), ⨆ (_ : K ⊆ range f), cap K :=
            le_iSup_of_le _ (le_iSup_of_le hK_compact (le_iSup_of_le hK_sub le_rfl))
  · -- Easy direction
    exact iSup_le fun K => iSup_le fun _ => iSup_le fun hKs => hcap.mono hKs

/-! ## Analytic sets: compact capacity = measure -/

/-- For analytic sets, compact capacity = measure. -/
theorem MeasureTheory.AnalyticSet.compactCap_eq
    {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [PolishSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ]
    {s : Set α} (hs : MeasureTheory.AnalyticSet s) :
    MeasureTheory.compactCap μ s = μ s := by
  rw [compactCap_eq_iSup_isCompact]
  exact (hs.cap_eq_iSup_isCompact (measure_isChoquetCapacity μ)).symm
/-
Copyright (c) 2026 Dhruv Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dhruv Gupta
-/

/-!
# Analytic Sets are NullMeasurableSet

Bridge from analytic sets to null-measurability via Choquet capacity theory.

## Main results

- `AnalyticSet.exists_isCompact_measureReal_gt`: inner approximation for analytic sets
- `analyticSet_nullMeasurableSet`: analytic sets are null-measurable for finite Borel measures
-/

open MeasureTheory Set

/-- Inner regularity for analytic sets: every analytic subset of a Polish space can be
approximated from inside by a compact subset, in measure. For any finite Borel measure
`μ`, any analytic `s`, and any `r < μ.real s`, there is a compact `K ⊆ s` with
`μ.real K > r`. The Choquet capacitability theorem (Kechris 30.13), specialised to the
measure-as-capacity instance. -/
theorem MeasureTheory.AnalyticSet.exists_isCompact_measureReal_gt
    {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [PolishSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ]
    {s : Set α} (hs : MeasureTheory.AnalyticSet s) :
    ∀ ε > 0, ∃ K : Set α, IsCompact K ∧ K ⊆ s ∧ μ.real s < μ.real K + ε := by
  intro ε hε
  have hcap := hs.compactCap_eq (μ := μ)
  have hfin : μ s ≠ ⊤ := measure_ne_top μ s
  have hε_ennreal : (0 : ENNReal) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hε_ne_top : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  -- Get K with μ s < μ K + ε in ENNReal
  -- By contradiction: if all r ∈ S satisfy r + ε ≤ μ s, then sSup S + ε ≤ μ s,
  -- but sSup S = μ s, contradiction.
  have hmem : ∃ r ∈ {r : ENNReal | ∃ K : Set α, IsCompact K ∧ K ⊆ s ∧ r = μ K},
      μ s < r + ENNReal.ofReal ε := by
    by_contra h
    push Not at h
    -- Every r in S satisfies r + ε ≤ μ s, hence r ≤ μ s - ε
    have hbound : sSup {r | ∃ K, IsCompact K ∧ K ⊆ s ∧ r = μ K} ≤ μ s - ENNReal.ofReal ε := by
      apply sSup_le
      intro r hr
      exact ENNReal.le_sub_of_add_le_right hε_ne_top (h r hr)
    -- But sSup S = compactCap μ s = μ s, so μ s ≤ μ s - ε
    have : MeasureTheory.compactCap μ s = sSup {r | ∃ K, IsCompact K ∧ K ⊆ s ∧ r = μ K} := rfl
    rw [← this, hcap] at hbound
    -- μ s - ε < μ s when μ s ≠ 0 and ε ≠ 0 and μ s ≠ ⊤
    by_cases hμs : μ s = 0
    · -- When μ s = 0, use K = ∅: μ ∅ = 0 = μ s, so μ s < μ ∅ + ε iff 0 < ε, which is true.
      -- So the by_contra path is impossible when μ s = 0: h says ∀ r ∈ S, r + ε ≤ 0 = μ s,
      -- but 0 ∈ S (via K = ∅) and 0 + ε = ε > 0 = μ s, contradiction.
      have hmem : (0 : ENNReal) ∈ {r : ENNReal | ∃ K : Set α, IsCompact K ∧ K ⊆ s ∧ r = μ K} :=
        ⟨∅, isCompact_empty, Set.empty_subset _, by simp⟩
      have hle := h 0 hmem
      rw [hμs, zero_add] at hle
      exact absurd hle (not_le.mpr hε_ennreal)
    · exact absurd hbound (not_le.mpr (ENNReal.sub_lt_self hfin hμs hε_ennreal.ne'))
  obtain ⟨r, ⟨K, hKc, hKs, rfl⟩, hlt⟩ := hmem
  refine ⟨K, hKc, hKs, ?_⟩
  have hKfin : μ K ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hKs)
  -- Convert: μ s < μ K + ofReal ε  →  (μ s).toReal < (μ K).toReal + ε
  have hadd_ne_top : μ K + ENNReal.ofReal ε ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨hKfin, hε_ne_top⟩
  rw [Measure.real, Measure.real]
  calc (μ s).toReal < (μ K + ENNReal.ofReal ε).toReal :=
        (ENNReal.toReal_lt_toReal hfin hadd_ne_top).mpr hlt
    _ = (μ K).toReal + ε := by
        rw [ENNReal.toReal_add hKfin hε_ne_top, ENNReal.toReal_ofReal hε.le]

/-! ## Main theorem: analytic → NullMeasurableSet -/

/-- **Analytic sets are null-measurable.** For any finite Borel measure on a Polish
space, every analytic set is `NullMeasurableSet`. The proof inner-approximates the
analytic set by compacts via the previous lemma, takes the union of approximators (a
Borel set), and shows the difference is contained in a Borel null set. -/
theorem analyticSet_nullMeasurableSet
    {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [PolishSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ]
    {s : Set α} (hs : MeasureTheory.AnalyticSet s) :
    MeasureTheory.NullMeasurableSet s μ := by
  classical
  obtain ⟨t, hst, ht_meas, ht_eq⟩ := MeasureTheory.exists_measurable_superset μ s
  have hzero : μ (t \ s) = 0 := by
    by_contra hne
    have hfin_diff : μ (t \ s) ≠ ⊤ := measure_ne_top μ _
    have hpos : 0 < μ.real (t \ s) := ENNReal.toReal_pos hne hfin_diff
    obtain ⟨K, hKc, hKs, hKapprox⟩ :=
      hs.exists_isCompact_measureReal_gt (μ := μ) (μ.real (t \ s) / 2) (by positivity)
    have hKt : K ⊆ t := fun x hx => hst (hKs hx)
    have hKmeas : MeasurableSet K := hKc.isClosed.measurableSet
    -- μ.real(t \ K) = μ.real t - μ.real K (since K ⊆ t, K measurable)
    have hdiff_eq : μ.real (t \ K) = μ.real t - μ.real K :=
      measureReal_sdiff hKt hKmeas
    -- μ.real t = μ.real s (from ht_eq)
    have ht_real : μ.real t = μ.real s := by
      simp only [Measure.real]; rw [ht_eq]
    -- t \ s ⊆ t \ K when K ⊆ s
    have hsub : t \ s ⊆ t \ K := Set.sdiff_subset_sdiff_right hKs
    have hle : μ.real (t \ s) ≤ μ.real (t \ K) :=
      measureReal_mono hsub
    -- Combine: μ.real(t \ s) ≤ μ.real t - μ.real K = μ.real s - μ.real K
    -- But hKapprox: μ.real s < μ.real K + μ.real(t \ s)/2
    -- So μ.real s - μ.real K < μ.real(t \ s)/2
    -- And μ.real(t \ s) ≤ μ.real s - μ.real K < μ.real(t \ s)/2
    -- Contradiction: μ.real(t \ s) < μ.real(t \ s)/2
    linarith
  have h_ae : s =ᵐ[μ] t := by
    exact ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hst], hzero⟩
  exact ht_meas.nullMeasurableSet.congr h_ae.symm

/-! ## Measurable projections and infima

Encode the countably many events used to construct a product-measurable set in
Baire space. Project there and pull the resulting null-measurable set back to Ω. -/

namespace MeasurableProjection
variable {Ω : Type*} [MeasurableSpace Ω]
private abbrev Code := ℕ → ℕ

private theorem codeSet {D : Type} [MeasurableSpace D] {s : Set (Ω × D)} (hs : MeasurableSet s) :
    ∃ u : Ω → Code, Measurable u ∧ ∃ B : Set (Code × D), MeasurableSet B ∧
      ∀ ω t, (ω,t) ∈ s ↔ (u ω,t) ∈ B := by
  classical
  rw [← generateFrom_prod] at hs
  induction s, hs using MeasurableSpace.generateFrom_induction with
  | hC s h _ =>
    rcases h with ⟨a,ha,b,hb,rfl⟩
    change MeasurableSet a at ha
    change MeasurableSet b at hb
    refine ⟨fun ω _ => if ω ∈ a then 1 else 0, ?_, {x : Code | x 0 = 1} ×ˢ b, ?_, ?_⟩
    · exact Measurable.of_eval fun _ => Measurable.ite ha measurable_const measurable_const
    · exact (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).prod hb
    · intro ω t
      by_cases hω : ω ∈ a <;> simp [hω]
  | empty => exact ⟨fun _ _ => 0, measurable_const, ∅, MeasurableSet.empty, fun _ _ => Iff.rfl⟩
  | compl s _ ih =>
    obtain ⟨u,hu,B,hB,he⟩ := ih
    exact ⟨u,hu,Bᶜ,hB.compl,fun ω t => not_congr (he ω t)⟩
  | iUnion s _ ih =>
    choose u hu B hB he using ih
    let v : Ω → Code := fun ω k => u (Nat.unpair k).1 ω (Nat.unpair k).2
    let g : ℕ → Code × D → Code × D := fun n p => (fun k => p.1 (Nat.pair n k),p.2)
    have hg (n : ℕ) : Measurable (g n) := by
      exact (Measurable.of_eval fun k => (measurable_pi_apply (Nat.pair n k)).comp
        measurable_fst).prodMk measurable_snd
    refine ⟨v, Measurable.of_eval fun k => (measurable_pi_apply _).comp (hu _),
      ⋃ n, g n ⁻¹' B n, MeasurableSet.iUnion fun n => (hB n).preimage (hg n), ?_⟩
    intro ω t
    simp only [mem_iUnion,mem_preimage,he]
    simp [g,v,Nat.unpair_pair]

/-- The projection onto the complete finite measure space is measurable. -/
theorem project (μ : Measure Ω) [IsFiniteMeasure μ] [μ.IsComplete]
    {D : Type} [TopologicalSpace D] [PolishSpace D] [MeasurableSpace D] [BorelSpace D]
    {s : Set (Ω × D)} (hs : MeasurableSet s) :
    MeasurableSet {ω | ∃ t, (ω,t) ∈ s} := by
  obtain ⟨u,hu,B,hB,he⟩ := codeSet hs
  have ha : AnalyticSet (Prod.fst '' B) := hB.analyticSet_image measurable_fst
  have hn := analyticSet_nullMeasurableSet (μ := μ.map u) ha
  have h := (hn.preimage (hu.quasiMeasurePreserving μ)).measurable_of_complete
  suffices {ω | ∃ t, (ω,t) ∈ s} = u ⁻¹' (Prod.fst '' B) from this.symm ▸ h
  ext ω
  simp only [mem_ofPred_eq, he, mem_preimage, mem_image]
  exact ⟨fun ⟨t,ht⟩ => ⟨(u ω,t),ht,rfl⟩,fun ⟨(x,t),ht,hx⟩ => ⟨t, by simpa [← show x = u ω from hx] using ht⟩⟩

/-- Strict sublevels of the infimum are projections of strict sublevels of the integrand. -/
theorem minimumRule (μ : Measure Ω) : Shapiro.MeasurableInfimum μ := by
  intro _ _ D _ _ _ _ f hf _
  refine measurable_of_Iio fun c => ?_
  have h := project μ (hf (measurableSet_Iio (a := c)))
  simpa only [preimage,mem_Iio,mem_ofPred_eq,Function.uncurry,iInf_lt_iff] using h
end MeasurableProjection

namespace Shapiro

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of the infimum over a Polish decision space. -/
theorem measurableInfimum (μ : Measure Ω) : MeasurableInfimum μ :=
  MeasurableProjection.minimumRule μ

variable (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
include μ

theorem scalar' (f : Ω → ℝ → EReal)
    (hm : Measurable (Function.uncurry f)) (hl : ∀ ω, LowerSemicontinuous (f ω)) :
    Measurable (fun ω ↦ ⨅ t, f ω t) :=
  scalar (μ := μ) (measurableInfimum μ) f hm hl

theorem pair' (f : Ω → ℝ × ℝ → EReal)
    (hm : Measurable (Function.uncurry f)) (hl : ∀ ω, LowerSemicontinuous (f ω)) :
    Measurable (fun ω ↦ ⨅ t, f ω t) :=
  pair (μ := μ) (measurableInfimum μ) f hm hl

theorem nonnegativePair' (f : Ω → ℝ × ℝ → ℝ≥0∞)
    (hm : Measurable (Function.uncurry f)) (hl : ∀ ω, LowerSemicontinuous (f ω)) :
    Measurable (fun ω ↦ ⨅ t, f ω t) :=
  nonnegativePair (μ := μ) (measurableInfimum μ) f hm hl

end Shapiro
